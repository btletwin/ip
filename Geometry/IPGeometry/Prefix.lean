import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/-!
# The LLL prefix in Appendix A.3

The basis generates its integer span in a real inner product space.
We derive the rank drop and the length and preservation bounds from
the two defining local conditions for a size-reduced 3/4-LLL basis.
This module analyzes the truncation step after basis reduction.
-/

open InnerProductSpace Module
open scoped Real InnerProductSpace Matrix
noncomputable section

namespace IPGeometry.Prefix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m : ℕ} (b : Basis (Fin n) ℝ E) {T : ℝ}

def g : Fin n → E := gramSchmidt ℝ b

/-- Coefficient of the earlier Gram-Schmidt vector i in basis vector j. -/
def mu (j i : Fin n) : ℝ := ⟪g b i, b j⟫_ℝ / ‖g b i‖^2

structure Reduced : Prop where
  size : ∀ i j : Fin n, i < j → |mu b j i| ≤ 1/2
  lovasz : ∀ i j : Fin n, i.val+1 = j.val →
    (3/4 : ℝ)*‖g b i‖^2 ≤ ‖g b j‖^2 + (mu b j i)^2 * ‖g b i‖^2

def gram : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => ⟪b i, b j⟫_ℝ

def determinant : ℝ := Real.sqrt (gram b).det

def lattice : Submodule ℤ E := Submodule.span ℤ (Set.range b)

/-- Downward closure of all indices with Gram-Schmidt length at most T.
This gives the empty set when there is no such index. -/
def retained (T : ℝ) : Set (Fin n) := {i | ∃ j, i ≤ j ∧ ‖g b j‖ ≤ T}

def subspace (T : ℝ) : Submodule ℝ E := Submodule.span ℝ (b '' retained b T)

theorem decompose (i : Fin n) :
    b i = g b i + ∑ j ∈ Finset.Iio i, mu b i j • g b j := by
  simpa [mu, g] using gramSchmidt_def'' ℝ b i

theorem g_pos (i : Fin n) : 0 < ‖g b i‖ :=
  norm_pos_iff.mpr (gramSchmidt_ne_zero i b.linearIndependent)

theorem diagonal (i : Fin n) : ⟪g b i, b i⟫_ℝ = ‖g b i‖^2 := by
  rw [decompose b i, inner_add_right, inner_sum, real_inner_self_eq_norm_sq]
  refine add_eq_left.mpr (Finset.sum_eq_zero ?_)
  intro j hj
  have he : ⟪g b i, g b j⟫_ℝ = 0 :=
    gramSchmidt_orthogonal ℝ b (Finset.mem_Iio.mp hj).ne'
  rw [inner_smul_right, he, mul_zero]

theorem gram_coordinates (e : OrthonormalBasis (Fin n) ℝ E) :
    gram b = (e.toBasis.toMatrix b)ᵀ * e.toBasis.toMatrix b := by
  ext i j
  rw [gram, Matrix.of_apply, Matrix.mul_apply, ← e.sum_inner_mul_inner (b i) (b j)]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.transpose_apply, Basis.toMatrix_apply, e.coe_toBasis_repr_apply,
    e.repr_apply_apply]
  rw [real_inner_comm (b i) (e k)]

/-- The product formula uses the determinant of the actual Gram matrix. -/
theorem determinant_eq_prod : determinant b = ∏ i, ‖g b i‖ := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  let e := gramSchmidtOrthonormalBasis (finrank_eq_card_basis b) (b : Fin n → E)
  have hdiag (i) : ⟪e i, b i⟫_ℝ = ‖g b i‖ := by
    have hne : gramSchmidtNormed ℝ b i ≠ 0 :=
      norm_ne_zero_iff.mp ((gramSchmidtNormed_unit_length i b.linearIndependent).trans_ne
        one_ne_zero)
    rw [show e i = gramSchmidtNormed ℝ b i from
      gramSchmidtOrthonormalBasis_apply (finrank_eq_card_basis b) hne]
    change ⟪(‖g b i‖⁻¹ : ℝ) • g b i, b i⟫_ℝ = _
    rw [real_inner_smul_left, diagonal, sq, ← mul_assoc,
      inv_mul_cancel₀ (g_pos b i).ne', one_mul]
  have he : e.toBasis.det b = ∏ i, ‖g b i‖ := by
    refine (gramSchmidtOrthonormalBasis_det (finrank_eq_card_basis b) b).trans ?_
    exact Finset.prod_congr rfl fun i _ => hdiag i
  rw [determinant, gram_coordinates b e, Matrix.det_mul, Matrix.det_transpose,
    ← Basis.det_apply, he, ← sq, Real.sqrt_sq]
  exact Finset.prod_nonneg (fun _ _ => norm_nonneg _)

/-- The last nonzero integer coefficient has absolute value at least
one. Projection onto its Gram-Schmidt line kills every earlier term. -/
theorem last_nonzero (z : Fin n → ℤ) (j : Fin n) (hj : z j ≠ 0)
    (after : ∀ i > j, z i = 0) :
    ‖g b j‖ ≤ ‖∑ i, (z i : ℝ) • b i‖ := by
  let x := ∑ i, (z i : ℝ) • b i
  have hx : ⟪g b j, x⟫_ℝ = (z j : ℝ) * ‖g b j‖^2 := by
    unfold x
    rw [inner_sum, Fintype.sum_eq_single j, inner_smul_right, diagonal]
    intro i hi
    rw [inner_smul_right]
    rcases hi.lt_or_gt with he|he
    · rw [show ⟪g b j, b i⟫_ℝ = 0 from gramSchmidt_inv_triangular ℝ b he, mul_zero]
    · rw [after i he, Int.cast_zero, zero_mul]
  have hc : (1 : ℝ) ≤ |(z j : ℝ)| := by exact_mod_cast Int.one_le_abs hj
  have h := abs_real_inner_le_norm (g b j) x
  rw [hx, abs_mul, abs_of_nonneg (sq_nonneg ‖g b j‖)] at h
  have ht := (le_mul_of_one_le_left (sq_nonneg ‖g b j‖) hc).trans h
  rw [sq] at ht
  exact le_of_mul_le_mul_left ht (g_pos b j)

theorem support_retained (z : Fin n → ℤ) (hlen : ‖∑ i, (z i : ℝ) • b i‖ ≤ T)
    {i : Fin n} (hi : z i ≠ 0) : i ∈ retained b T := by
  let s := Finset.univ.filter fun k => z k ≠ 0
  have hmem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
  let j := s.max' ⟨i, hmem⟩
  have hj : z j ≠ 0 := (Finset.mem_filter.mp (s.max'_mem ⟨i, hmem⟩)).2
  refine ⟨j, s.le_max' i hmem, (last_nonzero b z j hj ?_).trans hlen⟩
  intro k hk
  by_contra h
  exact (not_le_of_gt hk) (s.le_max' k (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩))

/-- The short vectors even lie in the integer span of the prefix. -/
theorem preserve_integer {x : E} (hx : x ∈ lattice b) (hlen : ‖x‖ ≤ T) :
    x ∈ Submodule.span ℤ (b '' retained b T) := by
  obtain ⟨z, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
  simp_rw [← Int.cast_smul_eq_zsmul ℝ] at hlen
  refine Submodule.sum_mem _ fun i _ => ?_
  rcases eq_or_ne (z i) 0 with hi|hi
  · simp [hi]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, support_retained b z hlen hi, rfl⟩)

theorem preserve {x : E} (hx : x ∈ lattice b) (hlen : ‖x‖ ≤ T) :
    x ∈ subspace b T := by
  have hs : Submodule.span ℤ (b '' retained b T) ≤ (subspace b T).restrictScalars ℤ :=
    Submodule.span_le.mpr fun _ hm => Submodule.subset_span hm
  exact hs (preserve_integer b hx hlen)

/-- The saturation in the starting lattice at the end of the phase. -/
def saturation (D₀ : Submodule ℤ E) (T : ℝ) : Submodule ℤ E :=
  D₀ ⊓ (subspace b T).restrictScalars ℤ

/-- Real saturation preserves the rank of the prefix, even when the
current lattice is a proper subgroup of the starting lattice. -/
theorem saturation_span {D₀ : Submodule ℤ E} (hD : lattice b ≤ D₀) :
    Submodule.span ℝ (saturation b D₀ T : Set E) = subspace b T := by
  apply le_antisymm
  · exact Submodule.span_le.mpr fun _ hx => hx.2
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, hi, rfl⟩
    have hm : b i ∈ lattice b := Submodule.subset_span (Set.mem_range_self i)
    exact Submodule.subset_span (show b i ∈ saturation b D₀ T from
      ⟨hD hm, Submodule.subset_span ⟨i, hi, rfl⟩⟩)

/-- Any subspace spanned by short vectors of the current lattice survives
in the next saturation. -/
theorem preserve_saturation {D₀ : Submodule ℤ E} (hD : lattice b ≤ D₀)
    {S : Set E} (hS : ∀ x ∈ S, x ∈ lattice b ∧ ‖x‖ ≤ T) :
    Submodule.span ℝ S ≤ Submodule.span ℝ (saturation b D₀ T : Set E) := by
  rw [saturation_span b hD]
  exact Submodule.span_le.mpr fun x hx => preserve b (hS x hx).1 (hS x hx).2

variable {b}

/-- Squared adjacent lengths obey the sharp factor two implied by the
Lovász test with parameter 3/4 and size reduction by 1/2. -/
theorem Reduced.adjacent_sq (h : Reduced b) {i j : Fin n} (hij : i.val+1 = j.val) :
    ‖g b i‖^2 ≤ 2 * ‖g b j‖^2 := by
  have hi : i < j := by omega
  have hm := pow_le_pow_left₀ (abs_nonneg _) (h.size i j hi) 2
  rw [sq_abs] at hm
  have hp := mul_le_mul_of_nonneg_right hm (sq_nonneg ‖g b i‖)
  linarith only [h.lovasz i j hij, hp]

/-- Propagate the bound from index j backwards. -/
theorem Reduced.backwards (h : Reduced b) {i j : Fin n} (hij : i ≤ j) :
    ‖g b i‖ ≤ 2^(j.val-i.val) * ‖g b j‖ := by
  generalize he : j.val-i.val = d
  induction d generalizing j with
  | zero =>
    have : i = j := by omega
    rw [this, pow_zero, one_mul]
  | succ d ih =>
    let k : Fin n := ⟨j.val - 1, by omega⟩
    have hk : k.val = j.val - 1 := rfl
    have hkj : k.val+1 = j.val := by omega
    have hstep : ‖g b k‖ ≤ 2*‖g b j‖ := by
      refine le_of_pow_le_pow_left₀ (n := 2) (by decide) (by positivity) ?_
      nlinarith only [h.adjacent_sq hkj, sq_nonneg ‖g b j‖]
    refine (ih (j := k) (by omega) (by omega)).trans ?_
    rw [pow_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left hstep (by positivity)

theorem Reduced.retained_g (h : Reduced b) {i : Fin n} (hi : i ∈ retained b T) :
    ‖g b i‖ ≤ 2^n * T := by
  obtain ⟨j, hij, hj⟩ := hi
  exact (h.backwards hij).trans
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hj (norm_nonneg _) (by positivity))

/-- Every retained original basis vector has length at most 4^n times
the threshold. The estimate uses the actual coefficients in the
Gram-Schmidt decomposition. -/
theorem Reduced.retained_length (h : Reduced b) {i : Fin n} (hi : i ∈ retained b T) :
    ‖b i‖ ≤ 2^(2*n) * T := by
  let M := (2 : ℝ)^n * T
  have hM : ‖g b i‖ ≤ M := h.retained_g hi
  have h0 := (norm_nonneg _).trans hM
  have hsum : ‖∑ j ∈ Finset.Iio i, mu b i j • g b j‖ ≤ n * M := by
    have hcard : (Finset.Iio i).card ≤ n := by simp
    have hs := Finset.sum_le_card_nsmul (Finset.Iio i) (fun j => ‖mu b i j • g b j‖) M
    refine (norm_sum_le _ _).trans ((hs ?_).trans ?_)
    · intro j hj
      have hji := Finset.mem_Iio.mp hj
      have hjr : j ∈ retained b T := by
        obtain ⟨k, hik, hk⟩ := hi
        exact ⟨k, hji.le.trans hik, hk⟩
      rw [norm_smul, Real.norm_eq_abs]
      exact (mul_le_of_le_one_left (norm_nonneg _) ((h.size j i hji).trans
        (by norm_num))).trans (h.retained_g hjr)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) h0
  rw [decompose b i]
  refine (norm_add_le _ _).trans ((add_le_add hM hsum).trans ?_)
  have hn : (n : ℝ) + 1 ≤ (2 : ℝ)^n := by
    exact_mod_cast (show n+1 ≤ 2^n from Nat.lt_two_pow_self)
  calc
    M + n*M = ((n : ℝ)+1)*M := by ring
    _ ≤ 2^n * M := mul_le_mul_of_nonneg_right hn h0
    _ = 2^(2*n) * T := by rw [two_mul, pow_add, mul_assoc]

/-- Above this threshold, the last Gram-Schmidt vector must be too long.
We first produce an omitted index, which also handles rank zero. -/
theorem Reduced.omitted (h : Reduced b) (hm : n ≤ m) (hT : 1 ≤ T)
    (hd : ((2 : ℝ)^(m+2)*T)^m < determinant b) :
    ∃ i, i ∉ retained b T := by
  by_contra! ha
  apply hd.not_ge
  have htn : 0 ≤ T := zero_le_one.trans hT
  have hp : (1 : ℝ) ≤ 2^(m+2)*T :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) hT
  have hg (i : Fin n) : ‖g b i‖ ≤ 2^(m+2)*T :=
    (h.retained_g (ha i)).trans
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) htn)
  rw [determinant_eq_prod]
  refine le_trans (Finset.prod_le_prod (fun i _ => norm_nonneg (g b i))
    (fun i _ => hg i)) ?_
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  exact pow_le_pow_right₀ hp hm

theorem Reduced.last_long (h : Reduced b) (hm : n ≤ m) (hT : 1 ≤ T)
    (hd : ((2 : ℝ)^(m+2)*T)^m < determinant b)
    (j : Fin n) (hj : j.val+1 = n) : T < ‖g b j‖ := by
  obtain ⟨i, hi⟩ := h.omitted hm hT hd
  exact lt_of_not_ge fun hle => hi ⟨j, by omega, hle⟩

theorem Reduced.rank_drop (h : Reduced b) (hm : n ≤ m) (hT : 1 ≤ T)
    (hd : ((2 : ℝ)^(m+2)*T)^m < determinant b) :
    finrank ℝ (subspace b T) < n := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  obtain ⟨i, hi⟩ := h.omitted hm hT hd
  have hne : subspace b T ≠ ⊤ := by
    intro he
    have hmem : b i ∈ subspace b T := by rw [he]; exact Submodule.mem_top
    exact b.linearIndependent.notMem_span_image hi hmem
  simpa [finrank_eq_card_basis b] using Submodule.finrank_lt hne

/-- The rank reduction in Appendix A.3. Here m denotes the starting rank
and n the rank at the end of the current index-two phase. -/
theorem prefix_bound (h : Reduced b) (hm : n ≤ m) (hT : 1 ≤ T)
    (hd : ((2 : ℝ)^(m+2)*T)^m < determinant b) :
    finrank ℝ (subspace b T) < n ∧
    (∀ x ∈ lattice b, ‖x‖ ≤ T → x ∈ subspace b T) ∧
    ∀ i ∈ retained b T, ‖b i‖ ≤ 2^(2*m)*T := by
  refine ⟨h.rank_drop hm hT hd, fun _ hx ht => preserve b hx ht, ?_⟩
  intro i hi
  exact (h.retained_length hi).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega))
      (zero_le_one.trans hT))

end IPGeometry.Prefix
