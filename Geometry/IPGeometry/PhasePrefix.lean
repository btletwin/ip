import IPGeometry.IndexTwo
import IP.BitSize

/-!
# From a completed index-two phase to rank reduction

Changing to a different basis of the same lattice preserves its Gram
determinant. Thus the stopping test transfers to a size-reduced 3/4-LLL
basis, and the prefix theorem controls the next saturation.
-/

open Module IPGeometry.Prefix
open scoped Real InnerProductSpace Matrix

noncomputable section
namespace IPGeometry.IndexTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n m T k : ℕ} {b c d : Basis (Fin n) ℝ E}

/-- Inclusion of integer spans gives an integral change-of-basis matrix. -/
theorem integral_transition (h : lattice c ≤ lattice b) :
    ∃ A : Matrix (Fin n) (Fin n) ℤ, b.toMatrix c = A.map (fun x => (x : ℝ)) := by
  have hc (j : Fin n) : ∃ z : IP.Point n, vec b z = c j := by
    have hmem : c j ∈ lattice c := Submodule.subset_span (Set.mem_range_self j)
    exact (Submodule.mem_span_range_iff_exists_fun ℤ).mp (h hmem)
  choose z hz using hc
  refine ⟨Matrix.of fun i j => z j i, ?_⟩
  ext i j
  have he : vec b (z j) = b.equivFun.symm (fun i => (z j i : ℝ)) := by
    simp only [vec, b.equivFun_symm_apply, Int.cast_smul_eq_zsmul]
  rw [Basis.toMatrix_apply, ← hz j, he, ← Basis.equivFun_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem gram_mono (h : lattice c ≤ lattice b) : (gram b).det ≤ (gram c).det := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_eq_card_basis b) (b : Fin n → E)
  obtain ⟨A, hA⟩ := integral_transition h
  have he : b.det c = (A.det : ℝ) := by rw [Basis.det_apply, Int.cast_det, hA]
  have hne : A.det ≠ 0 := by
    intro hz
    exact (b.isUnit_det c).ne_zero (by rw [he, hz, Int.cast_zero])
  have h1 : (1 : ℝ) ≤ |b.det c| := by rw [he]; exact_mod_cast Int.one_le_abs hne
  have h2 : (1 : ℝ) ≤ (b.det c)^2 := by
    rw [← sq_abs]
    exact one_le_pow₀ h1
  have hg (u : Basis (Fin n) ℝ E) : (gram u).det = (e.toBasis.det u)^2 := by
    rw [gram_coordinates u e, Matrix.det_mul, Matrix.det_transpose, Basis.det_apply, sq]
  rw [hg b, hg c, ← Basis.det_mul_det e.toBasis b c, mul_pow]
  exact le_mul_of_one_le_right (sq_nonneg _) h2

theorem gram_eq (h : lattice c = lattice b) : (gram b).det = (gram c).det :=
  le_antisymm (gram_mono h.le) (gram_mono h.ge)

/-- Squared stopping threshold from Appendix A.3. -/
def cutoff (m T : ℕ) : ℕ := ((2^(m+2) * T)^m)^2

theorem cutoff_bound (m T : ℕ) :
    cutoff m T ≤ 4^(m*(m+2+IP.BitSize.bits T)) := by
  have ht : T ≤ 2^IP.BitSize.bits T := Nat.le_of_lt Nat.lt_log2_self
  have h : 2^(m+2)*T ≤ 2^(m+2+IP.BitSize.bits T) := by
    rw [Nat.pow_add _ (m+2)]
    exact Nat.mul_le_mul_left _ ht
  refine (Nat.pow_le_pow_left (Nat.pow_le_pow_left h m) 2).trans_eq ?_
  rw [show 4 = 2^2 by decide, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul]
  congr 1
  ring

/-- Positive rank ensures that some admissible move is available.
Every completed geometric phase has the stated length bound, irrespective
of which admissible masks are chosen. -/
theorem phase_exists (m T : ℕ) (hn : 0 < n) (hi : IntegralGram b) :
    ∃ c k, Run (cutoff m T) b c k ∧ k ≤ m*(m+2+IP.BitSize.bits T)+1 := by
  have hcnt := IP.LatticeSearch.move_count n
  have hpow : n < 2^n := Nat.lt_two_pow_self
  obtain ⟨a, ha⟩ := List.exists_mem_of_length_pos
    (show 0 < (IP.LatticeSearch.moves n).length by omega)
  obtain ⟨c, k, h⟩ := run_exists (cutoff m T) hi (fun _ => ⟨a, ha⟩)
  exact ⟨c, k, h, h.length_bound hi (cutoff_bound m T)⟩

/-- A reduced basis of the terminal lattice inherits the strict
determinant test. The short vectors of that lattice remain in the
saturation in the starting lattice of this phase. -/
theorem Run.prefix_bound (h : Run (cutoff m T) b c k)
    (hi : IntegralGram b) (hm : n ≤ m) (hT : 1 ≤ T)
    (hsame : lattice d = lattice c) (hred : Reduced d) :
    k ≤ m*(m+2+IP.BitSize.bits T)+1 ∧
    finrank ℝ (subspace d T) < n ∧
    (∀ x ∈ lattice c, ‖x‖ ≤ (T : ℝ) → x ∈ saturation d (lattice b) T) ∧
    ∀ i ∈ retained d T, ‖d i‖ ≤ 2^(2*m)*(T : ℝ) := by
  obtain ⟨hsub, habove, _⟩ := h.bounds
  rw [gram_eq hsame] at habove
  have hdet : ((2 : ℝ)^(m+2)*T)^m < determinant d := by
    apply Real.lt_sqrt_of_sq_lt
    unfold cutoff at habove
    exact_mod_cast habove
  obtain ⟨hrank, hkeep, hlen⟩ :=
    IPGeometry.Prefix.prefix_bound hred hm (by exact_mod_cast hT) hdet
  refine ⟨h.length_bound hi (cutoff_bound m T), hrank, ?_, hlen⟩
  intro x hx hshort
  exact ⟨hsub hx, hkeep x (hsame.symm ▸ hx) hshort⟩

end IPGeometry.IndexTwo
