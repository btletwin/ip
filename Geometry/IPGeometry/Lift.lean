import IPGeometry.Moments
import IPGeometry.PiBounds
import Mathlib.Tactic.FieldSimp

/-!
# Polynomial lift of the Gaussian fiber density

For §7.2 in the Gaussian fiber draft. Integrating the added slack variables
over their cube gives a truncated power. A pointwise estimate and the
directional fourth moments control its integral in every fixed convex fiber.
-/

open MeasureTheory Real Set
open scoped Real InnerProductSpace
noncomputable section

namespace IPGeometry.Lift

/-- The marginal after integrating N nonnegative slack variables with the
common upper bound 1 − r/N. -/
def mass (N : ℕ) (r : ℝ) : ℝ := (max (1 - r / N) 0)^N

theorem slack_volume (N : ℕ) (r : ℝ) :
    (volume (Icc (0 : Fin N → ℝ) (fun _ => 1 - r / N))).toReal = mass N r := by
  simp only [Real.volume_Icc_pi, ENNReal.toReal_pow, ENNReal.toReal_ofReal',
    Pi.zero_apply, sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mass]

theorem mass_nonneg (N : ℕ) (r : ℝ) : 0 ≤ mass N r :=
  pow_nonneg (le_max_right _ _) _

private theorem exp_scale {N : ℕ} (hN : 0 < N) (r : ℝ) :
    exp (r / N) ^ N = exp r := by
  rw [← exp_nat_mul, mul_div_cancel₀ _ (by positivity)]

/-- A value above the slack cutoff represents an infeasible witness system. -/
theorem mass_upper {N : ℕ} (hN : 0 < N) {Q r ε : ℝ}
    (hl : Q - ε ≤ r ∨ (N : ℝ) ≤ r) :
    mass N r ≤ exp ε * exp (-Q) := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  rcases hl with hl | hl
  · calc
      _ ≤ exp (-r / N) ^ N := by
        apply pow_le_pow_left₀ (le_max_right _ _)
        apply max_le _ (exp_pos _).le
        rw [neg_div]
        linarith only [add_one_le_exp (-(r / N))]
      _ = exp (-r) := exp_scale hN _
      _ ≤ _ := by rw [← exp_add, exp_le_exp]; linarith only [hl]
  · have hz : 1 - r/N ≤ 0 := sub_nonpos.mpr ((one_le_div hp).mpr hl)
    rw [mass, max_eq_right hz, zero_pow hN.ne']
    positivity

/-- The factor in front of Q²/N can be one. Use the exponential tangent
bound before raising the result to the N-th power. -/
theorem mass_lower {N : ℕ} (hN : 0 < N) {Q r : ℝ}
    (hu : Q ≤ (N : ℝ) → r ≤ Q) :
    exp (-Q) * (1 - Q^2 / N) ≤ mass N r := by
  have hp : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  let c := max (1 - r / N) 0
  have hc : 0 ≤ c := le_max_right _ _
  have hstep : 1 - (Q/N)^2 ≤ exp (Q/N) * c := by
    rcases le_total Q (N : ℝ) with h | h
    · have hle : 1 - Q/N ≤ c :=
        le_trans (sub_le_sub_left (div_le_div_of_nonneg_right (hu h) hp.le) _)
          (le_max_left _ _)
      have hpos : 0 ≤ 1 - Q/N := sub_nonneg.mpr ((div_le_one hp).mpr h)
      calc
        _ = (Q/N + 1)*(1-Q/N) := by ring
        _ ≤ _ := mul_le_mul (add_one_le_exp _) hle hpos (exp_pos _).le
    · have hle := (one_le_div hp).mpr h
      exact le_trans (by nlinarith only [hle]) (mul_nonneg (exp_pos _).le hc)
  have hb := one_add_mul_sub_le_pow
    (show -1 ≤ exp (Q/N)*c from le_trans (by norm_num) (mul_nonneg (exp_pos _).le hc)) N
  have hlin : 1 - Q^2/N ≤ exp Q * mass N r := by
    rw [mul_pow, exp_scale hN] at hb
    have hm := mul_le_mul_of_nonneg_left hstep hp.le
    have he : (N : ℝ)*(Q/N)^2 = Q^2/N := by field_simp
    change 1 - Q^2/N ≤ exp Q * c ^ N
    linarith only [hb, hm, he]
  have hmul := mul_le_mul_of_nonneg_left hlin (exp_pos (-Q)).le
  rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul] at hmul
  exact hmul

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cost in the metric coordinates of a fixed fiber. -/
def cost (D : Body E) (x : E) := π * Metric.infDist x D.carrier ^ 2

theorem cost_kernel (D : Body E) (x : E) : exp (-cost D x) = kernel D.carrier x := by
  rw [kernel, cost, neg_mul]

section MomentEstimates
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def momentConstant (n : ℕ) : ℝ := 2 * π^2 * exp π * (n : ℝ)^2

/-- Summing the directional fourth moments costs a factor of n. Squaring
the sum of the squared coordinates costs the other factor of n. -/
theorem cost_second_moment (D : Body E) :
    Integrable (fun x => cost D x ^ 2 * kernel D.carrier x) ∧
    (∫ x, cost D x ^ 2 * kernel D.carrier x) ≤
      momentConstant (Module.finrank ℝ E) * wills D.carrier := by
  let n := Module.finrank ℝ E
  let v : OrthonormalBasis (Fin n) ℝ E := stdOrthonormalBasis ℝ E
  let F := fun (i : Fin n) (x : E) => D.residual (v i) x ^ 4 * kernel D.carrier x
  have hi (i : Fin n) (_ : i ∈ Finset.univ) : Integrable (F i) :=
    D.int_moment (v.norm_eq_one i) (.inr rfl)
  have hsum := (integrable_finset_sum Finset.univ hi).const_mul (π^2 * (n : ℝ))
  have hpoint (x : E) : cost D x ^ 2 * kernel D.carrier x ≤
      (π^2 * (n : ℝ)) * ∑ i, F i x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin n => (1 : ℝ))
      (fun i => D.residual (v i) x ^ 2)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, ← pow_mul] at h
    have he : (∑ i, D.residual (v i) x ^ 2) = Metric.infDist x D.carrier ^ 2 := by
      rw [D.dist_eq]
      exact v.sum_sq_inner_right _
    rw [he, show 2 * 2 = 4 by decide] at h
    have hp : 0 ≤ kernel D.carrier x := (exp_pos _).le
    unfold F cost
    rw [← Finset.sum_mul, mul_pow]
    linarith only [mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left h (sq_nonneg π)) hp]
  have hc : Continuous (cost D) :=
    continuous_const.mul ((Metric.continuous_infDist_pt _).pow 2)
  have hk : Continuous (kernel D.carrier) :=
    (continuous_const.mul ((Metric.continuous_infDist_pt _).pow 2)).rexp
  have hint : Integrable (fun x => cost D x ^ 2 * kernel D.carrier x) := by
    apply hsum.mono' ((hc.pow 2).mul hk).aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (show 0 ≤ kernel D.carrier x from
      (exp_pos _).le))]
    exact hpoint x
  refine ⟨hint, (integral_mono hint hsum hpoint).trans ?_⟩
  rw [integral_const_mul, integral_finset_sum _ hi]
  have htotal := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin n) _ =>
    D.moment_four (v.norm_eq_one i)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at htotal
  change (π^2 * (n : ℝ)) * (∑ i, D.moment (v i) 4) ≤ momentConstant n * wills D.carrier
  unfold momentConstant
  linarith only [mul_le_mul_of_nonneg_left htotal (by positivity : 0 ≤ π^2 * (n : ℝ))]

/-- A relaxed cost may use any value at or above N to record infeasible
auxiliary inequalities. The upper approximation only matters where the
true cost is at most N. -/
def Approximates (D : Body E) (N : ℕ) (ε : ℝ) (R : E → ℝ) : Prop :=
  ∀ x, (cost D x - ε ≤ R x ∨ (N : ℝ) ≤ R x) ∧ (cost D x ≤ N → R x ≤ cost D x)

/-- Integrated bound, uniform over all nonempty compact convex fibers.
No dimension-dependent constant is hidden in the relative error. -/
theorem fiber_mass (D : Body E) {N : ℕ} (hN : 0 < N) {ε : ℝ}
    {R : E → ℝ} (hm : Measurable R) (hr : Approximates D N ε R) :
    Integrable (fun x => mass N (R x)) ∧
    (1 - momentConstant (Module.finrank ℝ E)/N) * wills D.carrier ≤
      (∫ x, mass N (R x)) ∧
    (∫ x, mass N (R x)) ≤ exp ε * wills D.carrier := by
  have hup (x : E) : mass N (R x) ≤ exp ε * kernel D.carrier x := by
    rw [← cost_kernel]
    exact mass_upper hN (hr x).1
  have hdom := D.int_kernel.const_mul (exp ε)
  have hmass : Integrable (fun x => mass N (R x)) := by
    have hme : Measurable (fun x => mass N (R x)) :=
      ((measurable_const.sub (hm.div_const _)).max measurable_const).pow_const _
    apply hdom.mono' hme.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_of_nonneg (mass_nonneg _ _)]
    exact hup x
  refine ⟨hmass, ?_, ?_⟩
  · obtain ⟨hi, hq⟩ := cost_second_moment D
    have hp (x : E) : kernel D.carrier x - cost D x ^ 2 * kernel D.carrier x / N ≤
        mass N (R x) := by
      have h := mass_lower hN (hu := (hr x).2)
      rw [cost_kernel] at h
      convert h using 1
      ring
    have h := integral_mono (D.int_kernel.sub (hi.div_const (N : ℝ))) hmass hp
    simp only [Pi.sub_apply] at h
    rw [integral_sub D.int_kernel (hi.div_const _), integral_div] at h
    change wills D.carrier - _ / (N : ℝ) ≤ _ at h
    apply le_trans _ h
    rw [sub_mul, one_mul, div_mul_eq_mul_div]
    exact sub_le_sub_left (div_le_div_of_nonneg_right hq (Nat.cast_nonneg _)) _
  · have h := integral_mono hmass hdom hup
    rw [integral_const_mul] at h
    exact h

/-- In particular the pure truncated-power approximation converges from below. -/
theorem exact_cost (D : Body E) {N : ℕ} (hN : 0 < N) :
    0 ≤ 1 - (∫ x, mass N (cost D x)) / wills D.carrier ∧
      1 - (∫ x, mass N (cost D x)) / wills D.carrier ≤
        momentConstant (Module.finrank ℝ E) / N := by
  have hc : Continuous (cost D) :=
    continuous_const.mul ((Metric.continuous_infDist_pt _).pow 2)
  have h : Approximates D N 0 (cost D) := fun x => ⟨Or.inl (by simp), fun _ => le_rfl⟩
  obtain ⟨_, hlo, hhi⟩ := fiber_mass D hN hc.measurable h
  rw [exp_zero, one_mul] at hhi
  have := (le_div_iff₀ D.pos).mpr hlo
  exact ⟨sub_nonneg.mpr ((div_le_one D.pos).mpr hhi), by linarith⟩

/-- With the prescribed number of slack variables the relative error
is at most twice the permitted error in the lifted cost. -/
theorem relative_error (D : Body E) {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (he : 0 ≤ ε) (he' : ε ≤ 1/2)
    (hsize : momentConstant (Module.finrank ℝ E) ≤ ε * N)
    {R : E → ℝ} (hm : Measurable R) (hr : Approximates D N ε R) :
    |(∫ x, mass N (R x)) / wills D.carrier - 1| ≤ 2 * ε := by
  obtain ⟨_, hlo, hhi⟩ := fiber_mass D hN hm hr
  have hc := (div_le_iff₀ (Nat.cast_pos.mpr hN : 0 < (N : ℝ))).mpr hsize
  have hex : exp ε ≤ 1 + 2 * ε := by
    apply le_of_mul_le_mul_right _ (show 0 < 1 - ε by linarith)
    calc
      _ ≤ exp ε * exp (-ε) := mul_le_mul_of_nonneg_left
        (by linarith only [add_one_le_exp (-ε)]) (exp_pos _).le
      _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
      _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_right he' he]
  rw [abs_le]
  constructor
  · linarith only [(le_div_iff₀ D.pos).mpr hlo, hc, he]
  · linarith only [(div_le_iff₀ D.pos).mpr hhi, hex]

end MomentEstimates

/-! ## A rational grid for the perspective of a square -/

/-- The integer labels of the grid of mesh 1/M. -/
def grid (N M : ℕ) : Finset ℤ := Finset.Icc (-(4 * (N : ℤ) * M)) (4 * (N : ℤ) * M)

theorem grid_card (N M : ℕ) : (grid N M).card = 8 * N * M + 1 := by
  rw [grid, Int.card_Icc, show 4 * (N : ℤ) * M + 1 - -(4 * (N : ℤ) * M) =
      ((8 * N * M + 1 : ℕ) : ℤ) by push_cast; ring, Int.toNat_natCast]

theorem grid_zero (N M : ℕ) : 0 ∈ grid N M := by
  have h : (0 : ℤ) ≤ 4 * N * M := by positivity
  rw [grid, Finset.mem_Icc]
  exact ⟨neg_nonpos.mpr h, h⟩

/-- Each plane is affine jointly in the coordinate and the metric parameter. -/
def tangent (N M : ℕ) (a w : ℝ) : ℝ :=
  (grid N M).sup' ⟨0, grid_zero N M⟩
    (fun k => 2 * ((k : ℝ) / M) * w - a * ((k : ℝ) / M)^2)

variable {N M : ℕ} {a w : ℝ}

theorem tangent_le_iff {z : ℝ} : tangent N M a w ≤ z ↔
    ∀ k ∈ grid N M, 2 * ((k : ℝ) / M) * w - a * ((k : ℝ) / M)^2 ≤ z :=
  Finset.sup'_le_iff _ _

theorem tangent_nonneg (N M : ℕ) (a w : ℝ) : 0 ≤ tangent N M a w := by
  simpa using (tangent_le_iff.mp (le_refl (tangent N M a w))) 0 (grid_zero N M)

theorem continuous_tangent (N M : ℕ) (a : ℝ) : Continuous (tangent N M a) := by
  exact Continuous.finset_sup'_apply
    (f := fun (k : ℤ) (w : ℝ) => 2 * ((k : ℝ) / M) * w - a * ((k : ℝ) / M)^2)
    ⟨0, grid_zero N M⟩ (fun _ _ => (continuous_const.mul continuous_id).sub continuous_const)

private theorem gap_identity (ha : 0 < a) (w u : ℝ) :
    w^2/a - (2*u*w - a*u^2) = a * (w/a - u)^2 := by field_simp; ring

theorem tangent_upper (N M : ℕ) (ha : 0 < a) (w : ℝ) :
    tangent N M a w ≤ w^2/a := by
  rw [tangent_le_iff]
  intro k _
  rw [← sub_nonneg, gap_identity ha]
  positivity

private theorem mesh_floor (hM : 0 < M) (u : ℝ) :
    0 ≤ u - (⌊u*M⌋ : ℝ) / M ∧ u - (⌊u*M⌋ : ℝ) / M ≤ 1 / M := by
  have hp : (0 : ℝ) < M := by exact_mod_cast hM
  constructor
  · exact sub_nonneg.mpr ((div_le_iff₀ hp).mpr (Int.floor_le _))
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hp]
    linarith only [Int.lt_floor_add_one (u*M)]

theorem tangent_lower (hM : 0 < M) (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    (hw : |w| ≤ 2 * N) :
    w^2/a ≤ tangent N M a w + (1/(M : ℝ))^2 := by
  have ha0 : 0 < a := by linarith
  have hu : |w/a| ≤ 4 * N := by
    rw [abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    linarith only [hw, mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg (α := ℝ) N)]
  let k := ⌊w/a*M⌋
  have hk : k ∈ grid N M := by
    rw [grid, Finset.mem_Icc]
    have h := mul_le_mul_of_nonneg_right (abs_le.mp hu).2 (Nat.cast_nonneg (α := ℝ) M)
    constructor
    · apply Int.le_floor.mpr
      push_cast
      rw [← neg_mul]
      exact mul_le_mul_of_nonneg_right (abs_le.mp hu).1 (Nat.cast_nonneg _)
    · exact_mod_cast (Int.floor_le _).trans h
  obtain ⟨hl, hu'⟩ := mesh_floor hM (w/a)
  have hb := mul_le_mul ha' (pow_le_pow_left₀ hl hu' 2) (sq_nonneg _) zero_le_one
  rw [one_mul, ← gap_identity ha0] at hb
  linarith only [hb, (tangent_le_iff.mp (le_refl (tangent N M a w))) k hk]

/-- Outside the grid's intended coordinate box, the two slopes ±2 already
force all slack volumes to vanish. Thus no extended-real cutoff is needed. -/
theorem tangent_far (hN : 0 < N) (hM : 0 < M) (ha' : a ≤ 1)
    (hw : 2 * N < |w|) : (N : ℝ) ≤ tangent N M a w := by
  have hn : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hb : (M : ℤ) ≤ 4 * N * M :=
    le_mul_of_one_le_left (by positivity) (by omega)
  have h := tangent_le_iff.mp (le_refl (tangent N M a w))
  rcases lt_abs.mp hw with hw | hw
  · have hh := h M (by rw [grid, Finset.mem_Icc]; constructor <;> omega)
    simp only [Int.cast_natCast, div_self (by positivity : (M : ℝ) ≠ 0)] at hh
    linarith
  · have hh := h (-M) (by rw [grid, Finset.mem_Icc]; constructor <;> omega)
    simp only [Int.cast_neg, Int.cast_natCast, neg_div,
      div_self (by positivity : (M : ℝ) ≠ 0)] at hh
    linarith

/-- The two finite integer sums used for π respect the mesh error budget. -/
theorem roundPi_spec (hN : 0 < N) (hM : 0 < M) :
    1 ≤ (roundPi N M : ℝ) ∧ (roundPi N M : ℝ) ≤ π ∧
    (π - roundPi N M) * (N : ℝ)^2 ≤ 1 / M := by
  obtain ⟨hl,hu,he⟩ := PiBounds.estimate_spec (t := M*N^2) (by positivity)
  refine ⟨hl,hu,?_⟩
  calc
    _ ≤ 1 / ((M * N^2 : ℕ) : ℝ) * (N : ℝ)^2 :=
      mul_le_mul_of_nonneg_right he (sq_nonneg _)
    _ = _ := by push_cast; field_simp

/-- Error budget for each coordinate, allowing squared basis length d in [1,4]. -/
theorem coordinate_lower (hN : 0 < N) (hM : 0 < M) (ha : 1/2 ≤ a) (ha' : a ≤ 1)
    {d : ℝ} (hd : 1 ≤ d) (hd' : d ≤ 4) (hw : |w| ≤ 2 * N) :
    π * (d * (w^2/a)) ≤ (roundPi N M : ℝ) * d * tangent N M a w + 48 / M := by
  obtain ⟨hp, hq, he⟩ := roundPi_spec hN hM
  have hM' : 1 ≤ (M : ℝ) := by exact_mod_cast hM
  have hu : (1/(M : ℝ))^2 ≤ 1/M := by
    have hx := one_div_le_one_div_of_le zero_lt_one hM'
    rw [div_one] at hx
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) hx
  have hd0 : 0 ≤ d := by linarith
  have ha0 : 0 < a := by linarith
  have hc : d * (w^2/a) ≤ 32 * (N : ℝ)^2 := by
    have hw2 := pow_le_pow_left₀ (abs_nonneg _) hw 2
    rw [sq_abs] at hw2
    rw [← mul_div_assoc, div_le_iff₀ ha0]
    linarith only [mul_le_mul_of_nonneg_right hd' (sq_nonneg w), hw2,
      mul_le_mul_of_nonneg_right ha (sq_nonneg (N : ℝ))]
  have herr : (π - roundPi N M) * (d * (w^2/a)) ≤ 32 / M := by
    linarith only [mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hq), he,
      show 32 / (M : ℝ) = 32 * (1/M) by ring]
  have hlo : (roundPi N M : ℝ) * d * (w^2/a) ≤
      (roundPi N M : ℝ) * d * tangent N M a w + 16 / M := by
    have hr := mul_nonneg (zero_le_one.trans hp) hd0
    have hb : (roundPi N M : ℝ) * d ≤ 16 := by
      exact (mul_le_mul (hq.trans pi_le_four) hd' hd0 (by norm_num)).trans (by norm_num)
    have ht := mul_le_mul_of_nonneg_left (tangent_lower hM ha ha' hw) hr
    linarith only [ht, mul_le_mul hb hu (sq_nonneg _) (by norm_num),
      show 16 / (M : ℝ) = 16 * (1/M) by ring]
  linarith only [herr, hlo, show 48 / (M : ℝ) = 32/M + 16/M by ring]

/-! ## Linear lift in a fixed transformed fiber -/

/-- In the transformed space v is orthonormal. Before transformation the
orthogonal basis has squared lengths d and the perspective coefficients are
a. The latter may vary with the tomography parameter. -/
structure Frame (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (n : ℕ) where
  v : OrthonormalBasis (Fin n) ℝ E
  d : Fin n → ℚ
  a : Fin n → ℝ
  loD : ∀ i, 1 ≤ (d i : ℝ)
  hiD : ∀ i, (d i : ℝ) ≤ 4
  loA : ∀ i, 1/2 ≤ a i
  hiA : ∀ i, a i ≤ 1

namespace Frame
variable {n : ℕ} (F : Frame E n)

def unitFrame (v : OrthonormalBasis (Fin n) ℝ E) : Frame E n where
  v := v
  d := fun _ => 1
  a := fun _ => 1
  loD := by norm_num
  hiD := by norm_num
  loA := by norm_num
  hiA := by norm_num

def coord (i : Fin n) (p : E) : ℝ :=
  √(F.a i / (F.d i : ℝ)) * ⟪F.v i, p⟫_ℝ

theorem coord_sq (i : Fin n) (p : E) :
    (F.d i : ℝ) * (F.coord i p ^ 2 / F.a i) = ⟪F.v i, p⟫_ℝ ^ 2 := by
  have ha : 0 < F.a i := by linarith only [F.loA i]
  have hd : 0 < (F.d i : ℝ) := by linarith only [F.loD i]
  rw [coord, mul_pow, Real.sq_sqrt (by positivity)]
  field_simp

def weight (N M : ℕ) (i : Fin n) : ℝ := (roundPi N M : ℝ) * (F.d i : ℝ)

def poly (N M : ℕ) (x y : E) : ℝ :=
  ∑ i, F.weight N M i * tangent N M (F.a i) (F.coord i (x-y))

def polyCost (D : Body E) (N M : ℕ) (x : E) : ℝ :=
  sInf (F.poly N M x '' D.carrier)

theorem weight_ge (hN : 0 < N) (hM : 0 < M) (i : Fin n) : 1 ≤ F.weight N M i :=
  one_le_mul_of_one_le_of_one_le (roundPi_spec hN hM).1 (F.loD i)

theorem poly_continuous (N M : ℕ) : Continuous ↿(F.poly N M) := by
  change Continuous (fun p : E × E => F.poly N M p.1 p.2)
  unfold poly
  apply continuous_finset_sum
  intro i _
  apply continuous_const.mul
  exact (continuous_tangent _ _ _).comp
    (continuous_const.mul (continuous_const.inner (continuous_fst.sub continuous_snd)))

theorem polyCost_continuous (D : Body E) (N M : ℕ) : Continuous (F.polyCost D N M) :=
  D.compact.continuous_sInf (F.poly_continuous N M)

theorem poly_min (D : Body E) (N M : ℕ) (x : E) :
    ∃ y ∈ D.carrier, F.polyCost D N M x = F.poly N M x y ∧
      ∀ z ∈ D.carrier, F.poly N M x y ≤ F.poly N M x z :=
  D.compact.exists_sInf_image_eq_and_le D.inhabited
    ((F.poly_continuous N M).comp (continuous_const.prodMk continuous_id)).continuousOn

/-- A finite system of linear inequalities on the original coordinates,
the metric parameters, and one epigraph variable per coordinate. -/
theorem epigraph (D : Body E) (hN : 0 < N) (hM : 0 < M) (x : E) (r : ℝ) :
    F.polyCost D N M x ≤ r ↔ ∃ y ∈ D.carrier, ∃ t : Fin n → ℝ,
      (∀ i, ∀ k ∈ grid N M, 2 * ((k : ℝ) / M) * F.coord i (x-y) -
        F.a i * ((k : ℝ) / M)^2 ≤ t i) ∧
        ∑ i, F.weight N M i * t i ≤ r := by
  obtain ⟨z, hz, he, hl⟩ := F.poly_min D N M x
  rw [he]
  constructor
  · exact fun h => ⟨z, hz, fun i => tangent N M (F.a i) (F.coord i (x-z)),
      fun _ => tangent_le_iff.mp le_rfl, h⟩
  · rintro ⟨y, hy, t, ht, hr⟩
    refine (hl y hy).trans (le_trans ?_ hr)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (tangent_le_iff.mpr (ht i)) (zero_le_one.trans (F.weight_ge hN hM i))

/-- The relaxed cost underestimates the squared distance, even on the tails. -/
theorem polyCost_upper (D : Body E) (hN : 0 < N) (hM : 0 < M) (x : E) :
    F.polyCost D N M x ≤ cost D x := by
  obtain ⟨y, _, he, hl⟩ := F.poly_min D N M x
  rw [he, cost, D.dist_eq, ← F.v.sum_sq_inner_right, Finset.mul_sum]
  refine (hl _ (D.proj_mem x)).trans (Finset.sum_le_sum ?_)
  intro i _
  rw [← F.coord_sq]
  have ha : 0 < F.a i := by linarith only [F.loA i]
  have hd := zero_le_one.trans (F.loD i)
  have hp := (roundPi_spec hN hM).2.1
  rw [← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right hp hd) (tangent_upper _ _ ha _)
    (tangent_nonneg _ _ _ _) (mul_nonneg pi_pos.le hd)

/-- A linear bound on cost error until the slack cube is empty. -/
theorem polyCost_lower (D : Body E) (hN : 0 < N) (hM : 0 < M) (x : E) :
    cost D x - n * (48 / (M : ℝ)) ≤ F.polyCost D N M x ∨
    (N : ℝ) ≤ F.polyCost D N M x := by
  obtain ⟨y, hy, he, _⟩ := F.poly_min D N M x
  rw [he]
  by_cases hw : ∀ i, |F.coord i (x-y)| ≤ 2 * N
  · left
    have h := Finset.sum_le_sum (s := Finset.univ) (fun i _ =>
      coordinate_lower hN hM (F.loA i) (F.hiA i) (F.loD i) (F.hiD i) (hw i))
    simp only [F.coord_sq, ← Finset.mul_sum, F.v.sum_sq_inner_right, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    have hm : Metric.infDist x D.carrier ≤ ‖x - y‖ := by
      rw [← dist_eq_norm]
      exact Metric.infDist_le_dist_of_mem hy
    rw [sub_le_iff_le_add]
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ Metric.infDist_nonneg hm 2) pi_pos.le) h
  · right
    obtain ⟨i, hi⟩ := not_forall.mp hw
    have hf := tangent_far hN hM (F.hiA i) (lt_of_not_ge hi)
    refine le_trans (le_trans hf (le_mul_of_one_le_left
      (tangent_nonneg _ _ _ _) (F.weight_ge hN hM i))) ?_
    exact Finset.single_le_sum
      (fun j _ => mul_nonneg (zero_le_one.trans (F.weight_ge hN hM j))
        (tangent_nonneg N M (F.a j) (F.coord j (x-y)))) (Finset.mem_univ i)

theorem poly_approximates (D : Body E) (hN : 0 < N) (hM : 0 < M)
    {ε : ℝ} (hmesh : n * (48 / (M : ℝ)) ≤ ε) :
    Approximates D N ε (F.polyCost D N M) := fun x =>
  ⟨(F.polyCost_lower D hN hM x).imp_left ((sub_le_sub_left hmesh _).trans ·),
    fun _ => F.polyCost_upper D hN hM x⟩

/-- Project out both sets of witnesses and the common epigraph value. -/
def projectedSlice (D : Body E) (N M : ℕ) (x : E) : Set (Fin N → ℝ) :=
  {s | ∃ y ∈ D.carrier, ∃ t : Fin n → ℝ, ∃ r : ℝ,
    (∀ i, ∀ k ∈ grid N M, 2 * ((k : ℝ) / M) * F.coord i (x-y) -
      F.a i * ((k : ℝ) / M)^2 ≤ t i) ∧
    ∑ i, F.weight N M i * t i ≤ r ∧ 0 ≤ s ∧ ∀ j, s j ≤ 1 - r / N}

theorem projectedSlice_eq (D : Body E) (hN : 0 < N) (hM : 0 < M) (x : E) :
    F.projectedSlice D N M x =
      Icc (0 : Fin N → ℝ) (fun _ => 1 - F.polyCost D N M x / N) := by
  ext s
  constructor
  · rintro ⟨y, hy, t, r, ht, hr, hs, hu⟩
    have hx := (F.epigraph D hN hM x r).mpr ⟨y, hy, t, ht, hr⟩
    exact ⟨hs, fun j => (hu j).trans
      (sub_le_sub_left (div_le_div_of_nonneg_right hx (Nat.cast_nonneg _)) _)⟩
  · rintro ⟨hs, hu⟩
    obtain ⟨y, hy, t, ht, hr⟩ := (F.epigraph D hN hM x _).mp le_rfl
    exact ⟨y, hy, t, _, ht, hr, hs, hu⟩

theorem slice_volume (D : Body E) (hN : 0 < N) (hM : 0 < M) (x : E) :
    (volume (F.projectedSlice D N M x)).toReal = mass N (F.polyCost D N M x) := by
  rw [F.projectedSlice_eq D hN hM, slack_volume]

/-- Explicit polynomial choices as a function of dimension n and reciprocal
accuracy L. The additive one includes zero-dimensional fibers. -/
def slackCount (n L : ℕ) := 8192 * n^2 * L + 1
def meshCount (n L : ℕ) := 48 * n * L + 1

theorem constant_bound (n : ℕ) : momentConstant n ≤ 8192 * (n : ℝ)^2 := by
  have hhalf : exp (1/2) ≤ 2 := by
    have hx := mul_le_mul_of_nonneg_left (add_one_le_exp (-(1/2)))
        (exp_pos (1/2)).le
    rw [← exp_add, add_neg_cancel, exp_zero] at hx
    linarith
  have hpi : exp π ≤ 256 := by
    calc
      _ ≤ exp (↑(8 : ℕ) * (1/2)) := exp_le_exp.mpr (by norm_num; linarith only [pi_le_four])
      _ = exp (1/2) ^ 8 := exp_nat_mul _ _
      _ ≤ 2 ^ 8 := pow_le_pow_left₀ (exp_pos _).le hhalf _
      _ = _ := by norm_num
  unfold momentConstant
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have hs := pow_le_pow_left₀ pi_pos.le pi_le_four 2
  exact (mul_le_mul (mul_le_mul_of_nonneg_left hs (by norm_num : (0 : ℝ) ≤ 2))
    hpi (exp_pos _).le (by norm_num)).trans (by norm_num)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- Uniform relative error for the actual finite linear lift of any convex
fiber in metric coordinates. The mesh size and slack count are explicit. -/
theorem poly_relative_error (D : Body E) (hN : 0 < N) (hM : 0 < M)
    {ε : ℝ} (hmesh : n * (48 / (M : ℝ)) ≤ ε) (he : ε ≤ 1/2)
    (hsize : momentConstant (Module.finrank ℝ E) ≤ ε * N) :
    |(∫ x, mass N (F.polyCost D N M x)) / wills D.carrier - 1| ≤ 2 * ε :=
  relative_error D hN (le_trans (by positivity) hmesh) he hsize
    (F.polyCost_continuous D N M).measurable (F.poly_approximates D hN hM hmesh)

/-- The relative error of the integrated projected volume is at most 2/L
for the displayed polynomial number of variables and supporting planes. -/
theorem projected_relative_error (D : Body E) {L : ℕ} (hL : 2 ≤ L) :
    |(∫ x, (volume (F.projectedSlice D (slackCount n L) (meshCount n L) x)).toReal) /
      wills D.carrier - 1| ≤ 2 / L := by
  have hN : 0 < slackCount n L := Nat.succ_pos _
  have hM : 0 < meshCount n L := Nat.succ_pos _
  have hp : 0 < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn : Module.finrank ℝ E = n := by
    rw [Module.finrank_eq_card_basis F.v.toBasis, Fintype.card_fin]
  simp only [F.slice_volume D hN hM]
  rw [show 2 / (L : ℝ) = 2 * (1/L) by ring]
  apply F.poly_relative_error D hN hM
  · rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) hp]
    unfold meshCount
    push_cast
    linarith
  · exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hL)
  · rw [hn]
    refine (constant_bound n).trans ?_
    rw [div_mul_eq_mul_div, le_div_iff₀ hp]
    unfold slackCount
    push_cast
    linarith

/-- The region obtained by projecting away the auxiliary witnesses before
computing volume. -/
def projected (D : Body E) (N M : ℕ) : Set (E × (Fin N → ℝ)) :=
  {p | p.2 ∈ F.projectedSlice D N M p.1}

theorem projected_volume (D : Body E) (hN : 0 < N) (hM : 0 < M) :
    (volume (F.projected D N M)).toReal =
      ∫ x, (volume (F.projectedSlice D N M x)).toReal := by
  have hms : MeasurableSet (F.projected D N M) := by
    simp only [projected, F.projectedSlice_eq D hN hM, mem_Icc, Pi.le_def,
      Set.setOf_and, Set.setOf_forall]
    refine MeasurableSet.inter (MeasurableSet.iInter fun i => ?_)
      (MeasurableSet.iInter fun i => ?_)
    · exact measurableSet_le measurable_const ((measurable_pi_apply i).comp measurable_snd)
    · exact measurableSet_le ((measurable_pi_apply i).comp measurable_snd)
        (measurable_const.sub (((F.polyCost_continuous D N M).measurable.comp
          measurable_fst).div_const _))
  have hm : Measurable (fun x => volume (F.projectedSlice D N M x)) :=
    measurable_measure_prodMk_left (ν := volume) hms
  have hf (x : E) : volume (F.projectedSlice D N M x) ≠ ⊤ := by
    rw [F.projectedSlice_eq D hN hM]
    exact measure_Icc_lt_top.ne
  rw [integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall fun _ =>
    ENNReal.toReal_nonneg) hm.ennreal_toReal.aestronglyMeasurable]
  simp_rw [ENNReal.ofReal_toReal (hf _)]
  exact congrArg ENNReal.toReal (Measure.prod_apply hms)

/-- §7.2, the relative error for the volume of the projected body itself. -/
theorem volume_relative_error (D : Body E) {L : ℕ} (hL : 2 ≤ L) :
    |(volume (F.projected D (slackCount n L) (meshCount n L))).toReal /
      wills D.carrier - 1| ≤ 2 / L := by
  rw [F.projected_volume D (show 0 < slackCount n L from Nat.succ_pos _)
    (show 0 < meshCount n L from Nat.succ_pos _)]
  exact F.projected_relative_error D hL

end Frame

end IPGeometry.Lift
