import IPGeometry.ResidualCost

/-!
# Empirical distance optimization in Appendix A.2

These estimates hold on every fixed sample. A list of minimizing lattice
points supplies a supporting inequality, including at ties. The isotropic
test gives a finite interval for the supremum and calibrates the additive
error after contraction toward a high-value form.
-/

open Finset
noncomputable section

namespace IPGeometry.Forms

variable {m d N : ℕ} {Q R : Mat m}

private theorem pair_inequality (h : Traced Q) (x : Vec m) (i j : Fin m) :
    2 * (Q i j * x i * x j) ≤ Q i i * x j ^ 2 + x i ^ 2 * Q j j := by
  have he := h.positive (Pi.single i (x j) - Pi.single j (x i))
  simp only [eval, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib] at he
  simp [Pi.single_apply, mul_ite, ite_mul] at he
  rw [h.symmetric j i] at he
  linarith only [he]

/-- Sum the inequalities for all two-coordinate test vectors. -/
theorem Traced.eval_le_energy (h : Traced Q) (x : Vec m) : eval Q x ≤ energy x := by
  have he := sum_le_sum (s := univ) fun i _ =>
    sum_le_sum (s := univ) fun j _ => pair_inequality h x i j
  simp only [sum_add_distrib, ← mul_sum, ← sum_mul, h.trace, one_mul, mul_one] at he
  unfold eval energy
  linarith only [he]

theorem Traced.mix_traced (hq : Traced Q) (hr : Traced R) {b : ℝ}
    (hb : 0 ≤ b) (hu : b ≤ 1) : Traced (mix Q R b) := by
  constructor
  · intro i j
    rw [mix, mix, hq.symmetric i j, hr.symmetric i j]
  · simp only [mix, sum_add_distrib, ← mul_sum, hq.trace, hr.trace]
    ring
  · intro x
    rw [eval_mix]
    exact add_nonneg (mul_nonneg (sub_nonneg.mpr hu) (hq.positive x))
      (mul_nonneg hb (hr.positive x))

theorem Regular.mix_regular (hq : Regular d Q) (hr : Regular d R) {b : ℝ}
    (hb : 0 ≤ b) (hu : b ≤ 1) : Regular d (mix Q R b) := by
  refine ⟨hq.toTraced.mix_traced hr.toTraced hb hu,fun x => ?_⟩
  rw [eval_mix]
  exact le_trans (le_of_eq (by ring)) (add_le_add
    (mul_le_mul_of_nonneg_left (hq.lower x) (sub_nonneg.mpr hu))
    (mul_le_mul_of_nonneg_left (hr.lower x) hb))

theorem uniform_regular (hm : 0 < m) (hd : 0 < d) : Regular d (uniform m) := by
  refine ⟨trace_uniform hm,fun x => ?_⟩
  rw [eval_uniform]
  exact div_le_div_of_nonneg_left (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)
    (le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd))

variable (M : AddSubgroup (Vec m)) (ω : Fin N → Vec m)

def empirical (Q : Mat m) : ℝ := Sampling.sample (distanceSq M Q) ω

theorem empirical_nonneg (hq : Traced Q) : 0 ≤ empirical M ω Q :=
  div_nonneg (sum_nonneg fun _ _ => distanceSq_nonneg hq _ _) (by positivity)

theorem empirical_concave (hq : Traced Q) (hr : Traced R) {b : ℝ}
    (hb : 0 ≤ b) (hu : b ≤ 1) :
    (1-b)*empirical M ω Q + b*empirical M ω R ≤ empirical M ω (mix Q R b) := by
  simp only [empirical, Sampling.sample, ← mul_div_assoc, ← add_div, mul_sum, ← sum_add_distrib]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => distanceSq_concave M (ω i) hq hr hb hu) (by positivity)

theorem empirical_upper (hm : 0 < m) (hq : Traced Q) :
    empirical M ω Q ≤ m * empirical M ω (uniform m) := by
  have hp : 0 < (m:ℝ) := by positivity
  simp only [empirical, Sampling.sample, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro j _
  apply distanceSq_compare M _ hq (trace_uniform hm) hp
  intro x
  rw [eval_uniform, mul_div_cancel₀ _ hp.ne']
  exact hq.eval_le_energy x

def optimum (S : Set (Mat m)) := ⨆ Q : S, empirical M ω Q.val

/-- Applies to all trace-one forms or to any regularization containing
the uniform one. The supremum need not be attained. -/
theorem empirical_interval (hm : 0 < m) {S : Set (Mat m)} (hu : uniform m ∈ S)
    (hs : ∀ Q ∈ S, Traced Q) :
    let v := empirical M ω (uniform m)
    v ≤ optimum M ω S ∧ optimum M ω S ≤ m*v := by
  letI : Nonempty S := ⟨⟨_,hu⟩⟩
  have h (q : S) : empirical M ω q.val ≤ m * empirical M ω (uniform m) :=
    empirical_upper M ω hm (hs _ q.property)
  have hb : BddAbove (Set.range fun q : S => empirical M ω q.val) :=
    ⟨m * empirical M ω (uniform m),by rintro _ ⟨q,rfl⟩; exact h q⟩
  exact ⟨le_ciSup hb (⟨_,hu⟩ : S), ciSup_le h⟩

theorem regular_interval (hm : 0 < m) (hd : 0 < d) :
    let v := empirical M ω (uniform m)
    v ≤ optimum M ω {Q | Regular d Q} ∧ optimum M ω {Q | Regular d Q} ≤ m*v :=
  empirical_interval M ω hm (S := {Q | Regular d Q}) (uniform_regular hm hd)
    (fun _ h => h.toTraced)

/-- A positive reference value and relative accuracy strictly below one
exclude the zero branch of the empirical procedure. -/
theorem empirical_pos {f b : ℝ} (hf : 0 < f) (hb : b < 1)
    (ha : |empirical M ω (uniform m) - f| ≤ b*f) :
    0 < empirical M ω (uniform m) := by
  linarith only [(abs_le.mp ha).1, mul_lt_mul_of_pos_right hb hf]

def gradient (y : Fin N → M) : Mat m :=
  fun i j => (∑ k, (ω k - (y k).val) i * (ω k - (y k).val) j) / N

/-- Trace of the matrix product. -/
def pairing (G Q : Mat m) := ∑ i, ∑ j, G i j * Q j i

private theorem pairing_gradient (y : Fin N → M) (Q : Mat m) :
    pairing (gradient M ω y) Q = (∑ k, eval Q (ω k - (y k).val)) / N := by
  simp only [pairing, gradient, div_mul_eq_mul_div, sum_mul, ← sum_div, eval]
  congr 1
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem gradient_linear_bound (hr : Traced R) (y : Fin N → M) :
    empirical M ω R ≤ pairing (gradient M ω y) R := by
  rw [pairing_gradient]
  exact div_le_div_of_nonneg_right
    (sum_le_sum fun i _ => distanceSq_le hr M (ω i) (y i)) (by positivity)

/-- The supporting inequality uses any minimizing residual at each sample. -/
theorem empirical_supergradient (hr : Traced R) {y : Fin N → M}
    (hy : ∀ k, distanceSq M Q (ω k) = eval Q (ω k - (y k).val)) :
    empirical M ω R ≤ empirical M ω Q + pairing (gradient M ω y) (R-Q) := by
  have he : pairing (gradient M ω y) Q = empirical M ω Q := by
    rw [pairing_gradient, empirical, Sampling.sample]
    simp_rw [hy]
  have hd : pairing (gradient M ω y) (R-Q) =
      pairing (gradient M ω y) R - pairing (gradient M ω y) Q := by
    simp only [pairing, Pi.sub_apply, mul_sub, sum_sub_distrib]
  rw [hd, he, add_sub_cancel]
  exact gradient_linear_bound M ω hr y

/-- Regularization controls each supergradient entry directly in terms
of the value of the proposed form. -/
theorem gradient_bound (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) {y : Fin N → M}
    (hy : ∀ k, distanceSq M Q (ω k) = eval Q (ω k - (y k).val)) (i j : Fin m) :
    |gradient M ω y i j| ≤ (d:ℝ)*m * empirical M ω Q := by
  have hp : 0 < (d:ℝ)*m := by positivity
  have point (x : Vec m) : |x i * x j| ≤ energy x := by
    have sq (l : Fin m) : x l^2 ≤ energy x :=
      single_le_sum (f := fun k => x k^2) (fun k _ => sq_nonneg _) (mem_univ l)
    rw [abs_le]
    constructor <;> linarith only [sq i, sq j, sq_nonneg (x i - x j), sq_nonneg (x i + x j)]
  rw [gradient, abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0:ℝ) ≤ N),
    empirical, Sampling.sample, ← mul_div_assoc, mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  rw [hy]
  exact (point _).trans ((div_le_iff₀' hp).mp (hq.lower _))

/-- The residual attaining the infimum exists. The zero lattice point
supplies an initial bound, and coercivity confines the sublevel set to
a compact coordinate box. -/
theorem nearest_exists (hm : 0 < m) (hd : 0 < d) (hM : IsClosed (M : Set (Vec m)))
    (hq : Regular d Q) (x : Vec m) :
    ∃ y : M, distanceSq M Q x = eval Q (x-y.val) := by
  let f (z : Vec m) := eval Q (x-z)
  let S := (M : Set (Vec m)) ∩ {z | f z ≤ f 0}
  have hf : Continuous f := by
    have hc (i : Fin m) : Continuous (fun z : Vec m => (x-z) i) :=
      continuous_const.sub (continuous_apply i)
    exact continuous_finset_sum _ fun i _ =>
      continuous_finset_sum _ fun j _ => (continuous_const.mul (hc i)).mul (hc j)
  have hs : IsClosed S := hM.inter (isClosed_le hf continuous_const)
  let r := Real.sqrt ((d:ℝ)*m * f 0)
  have hc : IsCompact S := by
    refine (isCompact_Icc (a := fun i => x i - r) (b := fun i => x i + r)).of_isClosed_subset
      hs ?_
    intro z hz
    have hl := (div_le_iff₀' (by positivity : 0 < (d:ℝ)*m)).mp
      ((hq.lower (x-z)).trans hz.2)
    have coord (i : Fin m) : |x i - z i| ≤ r :=
      Real.abs_le_sqrt ((single_le_sum (f := fun j => (x-z) j ^ 2)
        (fun _ _ => sq_nonneg _) (mem_univ i)).trans hl)
    exact ⟨fun i => by linarith only [(abs_le.mp (coord i)).2],
      fun i => by linarith only [(abs_le.mp (coord i)).1]⟩
  have hz : S.Nonempty := ⟨0,M.zero_mem,show f 0 ≤ f 0 from le_rfl⟩
  obtain ⟨y,hy,hmin⟩ := hc.exists_isMinOn hz hf.continuousOn
  refine ⟨⟨y,hy.1⟩, le_antisymm (distanceSq_le hq.toTraced M x _) (le_ciInf ?_)⟩
  intro z
  rcases le_total (f z.val) (f 0) with hz | hz
  · exact (isMinOn_iff.mp hmin) z.val ⟨z.property,hz⟩
  · exact hy.2.trans hz

/-- Existence of a supporting matrix, simultaneously for all comparison
forms, with an explicit entrywise size estimate. -/
theorem supporting_matrix (hm : 0 < m) (hd : 0 < d) (hM : IsClosed (M : Set (Vec m)))
    (hq : Regular d Q) :
    ∃ y : Fin N → M,
      (∀ i j, |gradient M ω y i j| ≤ (d:ℝ)*m * empirical M ω Q) ∧
      ∀ R, Traced R → empirical M ω R ≤ empirical M ω Q + pairing (gradient M ω y) (R-Q) := by
  choose y hy using fun k => nearest_exists M hm hd hM hq (ω k)
  exact ⟨y,gradient_bound M ω hm hd hq hy, fun _ hr => empirical_supergradient M ω hr hy⟩

/-- For a closed lattice the reference is positive precisely when at
least one observation is outside the zero coset. -/
theorem empirical_pos_iff (hm : 0 < m) (hM : IsClosed (M : Set (Vec m))) :
    0 < empirical M ω (uniform m) ↔ ∃ k, ω k ∉ M := by
  have ht := trace_uniform hm
  constructor
  · intro hpos
    by_contra! h
    have hz (i : Fin N) : distanceSq M (uniform m) (ω i) = 0 := by
      have hle := distanceSq_le ht M (ω i) ⟨_,h i⟩
      refine le_antisymm ?_ (distanceSq_nonneg ht M (ω i))
      simpa [eval_uniform, energy] using hle
    simp [empirical, Sampling.sample, hz] at hpos
  · rintro ⟨k,hk⟩
    have hn : 0 < N := Nat.zero_lt_of_lt k.isLt
    obtain ⟨y,hy⟩ := nearest_exists M hm (by decide : 0 < 1) hM
      (uniform_regular hm (by decide : 0 < 1)) (ω k)
    have he : 0 < energy (ω k - y.val) := by
      by_contra! h
      have hx : ω k = y.val := by
        apply sub_eq_zero.mp
        funext i
        have hi := single_le_sum (f := fun j => (ω k - y.val) j ^ 2)
          (fun _ _ => sq_nonneg _) (mem_univ i)
        exact sq_eq_zero_iff.mp (le_antisymm (hi.trans h) (sq_nonneg _))
      exact hk (hx ▸ y.property)
    have hpos : 0 < distanceSq M (uniform m) (ω k) := by
      rw [hy, eval_uniform]
      exact div_pos he (by positivity)
    exact div_pos (hpos.trans_le (single_le_sum (f := fun j => distanceSq M (uniform m) (ω j))
      (fun _ _ => distanceSq_nonneg ht M _) (mem_univ k))) (by positivity)

private theorem coefficient (hm : 0 < m) {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    0 ≤ b/(2*m) ∧ b/(2*m) ≤ 1 := by
  have hp : (1:ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (by linarith)⟩

/-- The contraction fraction b/(2m) spends at most half the budget b·v. -/
theorem empirical_contract (hm : 0 < m) (hq : Traced Q) (hr : Traced R)
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1) :
    empirical M ω Q - b * empirical M ω (uniform m) / 2 ≤
      empirical M ω (mix Q R (b/(2*m))) := by
  obtain ⟨hc,hd⟩ := coefficient hm hb hu
  refine le_trans ?_ (empirical_concave M ω hq hr hc hd)
  have he : b/(2*m) * (m * empirical M ω (uniform m)) =
      b * empirical M ω (uniform m) / 2 := by field_simp
  linarith only [he, mul_le_mul_of_nonneg_left (empirical_upper M ω hm hq) hc,
    mul_nonneg hc (empirical_nonneg M ω hr)]

/-- Contracting the regularized region toward a half-budget approximate
optimizer retains the full additive guarantee. -/
theorem contracted_region (hm : 0 < m) (hq : Regular d Q) (hr : Regular d R)
    {b : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1)
    (hopt : optimum M ω {A | Regular d A} ≤
      empirical M ω Q + b * empirical M ω (uniform m) / 2) :
    let A := mix Q R (b/(2*m))
    Regular d A ∧ optimum M ω {A | Regular d A} ≤
      empirical M ω A + b * empirical M ω (uniform m) := by
  obtain ⟨hc,hd⟩ := coefficient hm hb hu
  refine ⟨hq.mix_regular hr hc hd,?_⟩
  linarith only [hopt,empirical_contract M ω hm hq.toTraced hr.toTraced hb hu]

/-- Additive error b·v gives relative error at most b. -/
theorem additive_relative (hm : 0 < m) (hd : 0 < d) {b : ℝ} (hb : 0 ≤ b)
    (hopt : optimum M ω {A | Regular d A} ≤
      empirical M ω Q + b * empirical M ω (uniform m)) :
    (1-b) * optimum M ω {A | Regular d A} ≤ empirical M ω Q := by
  linarith only [hopt, mul_le_mul_of_nonneg_left (regular_interval M ω hm hd).1 hb]

/-! ## An explicit ball of additive approximate maximizers -/

def frobSq (E : Mat m) : ℝ := ∑ i, ∑ j, E i j ^ 2

theorem eval_sq_bound (E : Mat m) (x : Vec m) :
    (eval E x)^2 ≤ frobSq E * (energy x)^2 := by
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin m × Fin m))
    (fun p => E p.1 p.2) (fun p => x p.1 * x p.2)
  simp only [Fintype.sum_prod_type, mul_pow, ← mul_assoc] at h
  have he : (energy x)^2 = ∑ i, ∑ j, x i ^ 2 * x j ^ 2 := by
    rw [energy, sq, sum_mul]
    exact sum_congr rfl fun _ _ => mul_sum _ _ _
  rw [he]
  exact h

theorem regular_ball (hm : 0 < m) (hd : 2 ≤ d) {E : Mat m}
    (hs : ∀ i j, E i j = E j i) (ht : (∑ i, E i i) = 0)
    (he : frobSq E ≤ (1/(2*m:ℝ))^2) : Regular d (uniform m + E) := by
  have hp : 0 < (m:ℝ) := by positivity
  have hlow (x : Vec m) : energy x / ((d:ℝ)*m) ≤ eval (uniform m + E) x := by
    have hx : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _
    have hsq := (eval_sq_bound E x).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    rw [← mul_pow] at hsq
    have h := le_of_sq_le_sq (a := -eval E x) (by rw [neg_sq]; exact hsq)
      (by positivity : 0 ≤ 1/(2*m:ℝ) * energy x)
    have ha : eval (uniform m + E) x = energy x / m + eval E x := by
      rw [← eval_uniform]
      simp only [eval, Pi.add_apply, add_mul, sum_add_distrib]
    have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
    refine (div_le_div_of_nonneg_left hx (by positivity)
      (mul_le_mul_of_nonneg_right hd' hp.le)).trans ?_
    linarith only [h,ha, show energy x / m = 2 * (1/(2*m:ℝ) * energy x) by field_simp,
      show energy x / (2*m) = 1/(2*m:ℝ) * energy x by ring]
  refine ⟨⟨?_,?_,?_⟩,hlow⟩
  · intro i j
    simp only [Pi.add_apply, hs i j, (trace_uniform hm).symmetric i j]
  · simp only [Pi.add_apply, sum_add_distrib, ht, (trace_uniform hm).trace, add_zero]
  · intro x
    exact le_trans (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (hlow x)

/-- A ball of radius b/(4m²) within the symmetric trace-one hyperplane
achieves the requested b·v additive precision. No maximizer or optimizer
is part of the input. -/
theorem contracted_ball (hm : 0 < m) (hd : 2 ≤ d) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    (hv : 0 < empirical M ω (uniform m)) :
    ∃ A : Mat m, ∀ E : Mat m, (∀ i j, E i j = E j i) → (∑ i, E i i) = 0 →
      frobSq E ≤ (b/(4*(m:ℝ)^2))^2 →
      Regular d (A+E) ∧ optimum M ω {P | Regular d P} ≤
        empirical M ω (A+E) + b * empirical M ω (uniform m) := by
  let S := {P : Mat m | Regular d P}
  letI : Nonempty S := ⟨⟨uniform m,uniform_regular hm (by omega)⟩⟩
  have hlt : optimum M ω S - b * empirical M ω (uniform m) / 2 < optimum M ω S :=
    sub_lt_self _ (by positivity)
  unfold optimum at hlt
  obtain ⟨Q,hq⟩ := exists_lt_of_lt_ciSup hlt
  let c : ℝ := b/(2*m)
  have hc : 0 < c := by unfold c; positivity
  refine ⟨mix Q.val (uniform m) c,?_⟩
  intro E hs ht he
  let W : Mat m := fun i j => E i j / c
  have hw : Regular d (uniform m + W) := by
    apply regular_ball hm hd
    · intro i j
      unfold W
      rw [hs i j]
    · simp only [W, ← sum_div, ht, zero_div]
    · have heq : frobSq W = frobSq E / c^2 := by
        simp only [frobSq, W, div_pow, ← sum_div]
      rw [heq, div_le_iff₀ (by positivity)]
      refine he.trans (le_of_eq ?_)
      unfold c
      field_simp
      ring
  have heq : mix Q.val (uniform m) c + E = mix Q.val (uniform m + W) c := by
    funext i j
    simp only [mix, Pi.add_apply, W, mul_add, mul_div_cancel₀ _ hc.ne', add_assoc]
  rw [heq]
  apply contracted_region M ω hm (show Regular d Q.val from Q.property) hw hb.le hu
  exact (sub_le_iff_le_add.mp hq.le)

end IPGeometry.Forms
