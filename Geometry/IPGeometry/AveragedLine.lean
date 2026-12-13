import IPGeometry.CoveringProblems
import IPGeometry.Energy
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-!
# The averaged covering conjecture in dimension one

A dual vector reciprocal to the primal generator forces lattice spacing
at most one. An isometric coordinate preserves both the normalization and
the directional energy of each test. The interval width estimate then
supplies enough room to choose a translate in the given lattice.
-/

open MeasureTheory Set
open scoped Pointwise InnerProductSpace
noncomputable section

namespace IPGeometry.CoveringProblems

variable {L : Set (Space 1)} {m : ℕ}

/-- Compact nonempty convex subsets of the line in isometric coordinates. -/
theorem body_line (e : ℝ ≃ₗᵢ[ℝ] Space 1) {D : Set (Space 1)} (h : Body D) :
    ∃ a b : ℝ, a ≤ b ∧ ∀ x : ℝ, e x ∈ D ↔ x ∈ Icc a b := by
  have hn : D.Nonempty := h.2.2.mono interior_subset
  have hc := (h.2.1.isConnected hn).image e.symm e.symm.continuous.continuousOn
  have he := eq_Icc_of_connected_compact hc (h.1.image e.symm.continuous)
  have hi := hc.nonempty
  rw [he] at hi
  refine ⟨_, _, nonempty_Icc.mp hi, fun x => ?_⟩
  rw [← he]
  constructor
  · exact fun hx => ⟨e x, hx, e.symm_apply_apply x⟩
  · rintro ⟨y, hy, rfl⟩
    rwa [e.apply_symm_apply]

/-- Coordinates of a lattice with a single basis vector. -/
private theorem generator (e : ℝ ≃ₗᵢ[ℝ] Space 1)
    {f : Module.Basis (Fin 1) ℝ (Space 1)} (h : Generated L f) :
    L = Set.range fun k : ℤ => e ((k : ℝ) * e.symm (f 0)) := by
  rw [h]
  ext z
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c 0, ?_⟩
    dsimp only
    rw [Fin.sum_univ_one, ← smul_eq_mul, map_smul, e.apply_symm_apply]
  · rintro ⟨k, rfl⟩
    refine ⟨fun _ => k, ?_⟩
    dsimp only
    rw [Fin.sum_univ_one, ← smul_eq_mul, map_smul, e.apply_symm_apply]

theorem spacing (e : ℝ ≃ₗᵢ[ℝ] Space 1) (hL : Admissible L) :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ k : ℤ, e ((k : ℝ)*s) ∈ L := by
  obtain ⟨⟨f, hf⟩, hd⟩ := hL
  let a := e.symm (f 0)
  have ha : a ≠ 0 := by
    intro h
    apply f.ne_zero 0
    rw [← e.apply_symm_apply (f 0), show e.symm (f 0) = 0 from h, map_zero]
  have he : L = Set.range (fun k : ℤ => e ((k : ℝ) * a)) := generator e hf
  have hdual : e a⁻¹ ∈ dual L := by
    intro x hx
    rw [he] at hx
    obtain ⟨k, rfl⟩ := hx
    refine ⟨k, ?_⟩
    rw [e.inner_map_map, RCLike.inner_apply]
    change (k : ℝ)*a*a⁻¹ = k
    rw [mul_assoc, mul_inv_cancel₀ ha, mul_one]
  have hli : LinearIndependent ℝ (fun _ : Fin 1 => e a⁻¹) := by
    rw [linearIndependent_unique_iff]
    exact fun h => (inv_ne_zero ha) (e.injective (h.trans (map_zero e).symm))
  have hb := hd 1 (by decide) _ hli (fun _ => hdual)
  rw [gramDet, Matrix.det_fin_one, Matrix.of_apply, real_inner_self_eq_norm_sq,
    e.norm_map, Real.norm_eq_abs, sq_abs] at hb
  have hs := mul_le_mul_of_nonneg_right hb (sq_nonneg a)
  rw [one_mul, ← mul_pow, inv_mul_cancel₀ ha, one_pow] at hs
  refine ⟨|a|, abs_pos.mpr ha, (sq_le_one_iff_abs_le_one _).mp hs, ?_⟩
  intro k
  rw [he]
  rcases le_total 0 a with h | h
  · exact ⟨k, by rw [abs_of_nonneg h]⟩
  · exact ⟨-k, by dsimp only; rw [abs_of_nonpos h, Int.cast_neg, neg_mul, mul_neg]⟩

private theorem deriv_line (e : ℝ ≃ₗᵢ[ℝ] Space 1) (f : Space 1 → ℝ) (x : ℝ) :
    deriv (f ∘ e) x = fderiv ℝ f (e x) (e 1) := by
  change fderiv ℝ (f ∘ e.toContinuousLinearEquiv) x 1 = _
  rw [e.toContinuousLinearEquiv.comp_right_fderiv]
  rfl

private theorem integral_line (e : ℝ ≃ₗᵢ[ℝ] Space 1) (f : Space 1 → ℝ) :
    (∫ x, f (e x)) = ∫ y, f y :=
  e.measurePreserving.integral_comp e.toHomeomorph.measurableEmbedding f


/-- Every point can be moved into a dilated average of intervals by a
multiple of the given spacing. One common interpolation parameter works
for the entire family. -/
private theorem interval_cover {q : ℕ} (hq : 0 < q) (a b : Fin q → ℝ)
    (hab : ∀ i, a i ≤ b i) (hw : (q : ℝ) ≤ ∑ i, (b i - a i))
    {s r : ℝ} (hs : 0 < s) (hs' : s ≤ r) (x : ℝ) :
    ∃ k : ℤ, ∃ y : Fin q → ℝ, (∀ i, y i ∈ Icc (a i) (b i)) ∧
      x = (k : ℝ)*s + (r/(q:ℝ)) * ∑ i, y i := by
  let A := ∑ i, a i
  let W := ∑ i, (b i - a i)
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw' : (q : ℝ) ≤ W := hw
  have hw₀ : 0 < W := hp.trans_le hw'
  have hr : 0 < r := hs.trans_le hs'
  let z := x - (r/(q:ℝ))*A
  let k := ⌊z/s⌋
  let d := z - (k : ℝ)*s
  have hd : 0 ≤ d := sub_nonneg.mpr ((le_div_iff₀ hs).mp (Int.floor_le _))
  have hd' : d ≤ s := by
    have hl : z < ((k:ℝ)+1)*s := (div_lt_iff₀ hs).mp (Int.lt_floor_add_one _)
    unfold d
    linarith only [hl]
  let t := d * (q : ℝ) / (r*W)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hd hp.le) (by positivity)
  have ht' : t ≤ 1 :=
    (div_le_one (by positivity : 0 < r*W)).mpr (mul_le_mul (hd'.trans hs') hw' hp.le hr.le)
  refine ⟨k, fun i => a i + t * (b i - a i), ?_, ?_⟩
  · intro i
    have hh := sub_nonneg.mpr (hab i)
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht hh),
      by linarith [mul_le_mul_of_nonneg_right ht' hh]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change x = (k : ℝ)*s + (r/(q:ℝ)) * (A + t*W)
    have he : (r/(q:ℝ))*(t*W) = d := by
      unfold t
      field_simp
    rw [mul_add, he]
    unfold d z
    ring

private theorem width_line (e : ℝ ≃ₗᵢ[ℝ] Space 1)
    {D : Fin (m+1) → Set (Space 1)} (hD : Tests D)
    (a b : Fin (m+1) → ℝ) (hab : ∀ i, a i ≤ b i)
    (hmem : ∀ i x, e x ∈ D i ↔ x ∈ Icc (a i) (b i)) :
    ((m+1 : ℕ) : ℝ) ≤ ∑ i, (b i - a i) := by
  obtain ⟨_, g, hg, he⟩ := hD
  have hi (i : Fin (m+1)) :
      3 - (∫ x, (fderiv ℝ (g i) x (e 1))^2) ≤ 2 * (b i - a i) := by
    obtain ⟨⟨C,hC⟩, _, hs, hn⟩ := hg i
    have hs' : Function.support (g i ∘ e) ⊆ Icc (a i) (b i) :=
      fun x hx => (hmem i x).mp (hs hx)
    have hn' : (∫ x, ((g i ∘ e) x)^2) = 1 :=
      (integral_line e (fun x => g i x ^ 2)).trans hn
    have h := energy_width (hab i) (hC.comp e.isometry.lipschitz) hs' hn'
    simp_rw [deriv_line, integral_line e (fun x => (fderiv ℝ (g i) x (e 1))^2)] at h
    exact h
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => hi i
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  have hen := he (e 1)
  rw [e.norm_map, norm_one, one_pow, mul_one] at hen
  push_cast at h ⊢
  linarith only [h, hen]

/-- In one dimension the test bound already suffices at dilation one. -/
theorem averaged_one_dilation {L : Set (Space 1)} (hL : Admissible L)
    {D : Fin (m+1) → Set (Space 1)} (hD : Tests D) {r : ℝ} (hr : 1 ≤ r) :
    L + r • MeanFiber.minkowski D = Set.univ := by
  let e : ℝ ≃ₗᵢ[ℝ] Space 1 := (OrthonormalBasis.singleton (Fin 1) ℝ).repr
  obtain ⟨s, hs, hs', hl⟩ := spacing e hL
  choose a b hab hmem using fun i => body_line e (hD.1 i)
  have hw := width_line e hD a b hab hmem
  apply eq_univ_of_forall
  intro z
  obtain ⟨k, y, hy, hz⟩ := interval_cover (Nat.succ_pos _) a b hab hw hs
    (hs'.trans hr) (e.symm z)
  have hm : MeanFiber.avg (fun i => e (y i)) ∈ MeanFiber.minkowski D :=
    ⟨_, fun i => (hmem i _).mpr (hy i), rfl⟩
  refine mem_add.mpr ⟨_, hl k, _, mem_smul_set.mpr ⟨_, hm, rfl⟩, ?_⟩
  have hx := congrArg e hz
  rw [e.apply_symm_apply, map_add, ← smul_eq_mul (r / ((m+1:ℕ):ℝ)), map_smul, map_sum] at hx
  rw [MeanFiber.avg, ← Finset.smul_sum, smul_smul]
  simpa only [Nat.cast_add, Nat.cast_one, div_eq_mul_inv] using hx.symm

/-- Gaussian Conjecture 2.1 in dimension one for every admissible lattice. -/
theorem averaged_one {L : Set (Space 1)} (hL : Admissible L)
    {m : ℕ} {D : Fin (m+1) → Set (Space 1)} (hD : Tests D) :
    L + (2:ℝ) • MeanFiber.minkowski D = Set.univ :=
  averaged_one_dilation hL hD (by norm_num)

end IPGeometry.CoveringProblems
