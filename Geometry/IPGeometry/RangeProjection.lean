import IPGeometry.Deflation
import IPGeometry.QuotientValue
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# A trace-one form as a pullback from its range

Put the Euclidean inner product on the range of the symmetric action.
The projection records dot products with an orthonormal basis of that
range. Its kernel is the kernel of the action. Restricting the form to
the range gives a positive definite form of the same trace.
-/

open Finset Module
open scoped Matrix InnerProductSpace

noncomputable section
namespace IPGeometry.Forms

variable {m n : ℕ} {Q : Mat m} {S : Submodule ℝ (Vec m)}

/-- A Euclidean orthonormal basis, transported back to the original
coordinate space where the pairing is the ordinary dot product. -/
private theorem coordinate_basis (S : Submodule ℝ (Vec m)) :
    ∃ u : Basis (Fin (finrank ℝ S)) ℝ S,
      ∀ i j, (u i).val ⬝ᵥ (u j).val = (Pi.single i 1 : Vec (finrank ℝ S)) j := by
  let f : Vec m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Vec m)).symm
  let U := S.map f.toLinearMap
  let T : S ≃ₗ[ℝ] U := f.submoduleMap S
  let e := (stdOrthonormalBasis ℝ U).reindex (finCongr T.finrank_eq.symm)
  refine ⟨e.toBasis.map T.symm, ?_⟩
  intro i j
  have h : ⟪(e j).val, (e i).val⟫_ℝ = (Pi.single i 1 : Vec (finrank ℝ S)) j := by
    change ⟪e j, e i⟫_ℝ = _
    rw [← e.repr_apply_apply, e.repr_self]
    simp [EuclideanSpace.single_apply, Pi.single_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change WithLp.ofLp (e i).val ⬝ᵥ WithLp.ofLp (e j).val = _
  simpa only [star_trivial] using h

private def contract (u : Basis (Fin n) ℝ S) : Vec m →ₗ[ℝ] Vec n where
  toFun x i := (u i).val ⬝ᵥ x
  map_add' x y := by funext i; simp only [dotProduct_add, Pi.add_apply]
  map_smul' t x := by funext i; exact dotProduct_smul t (u i).val x

private def expand (u : Basis (Fin n) ℝ S) : Vec n →ₗ[ℝ] Vec m :=
  S.subtype.comp u.equivFun.symm.toLinearMap

private theorem expand_apply (u : Basis (Fin n) ℝ S) (y : Vec n) :
    expand u y = ∑ i, y i • (u i).val := by
  change S.subtype (u.equivFun.symm y) = _
  rw [u.equivFun_symm_apply, map_sum]
  exact sum_congr rfl fun i _ => S.subtype.map_smul _ _

private theorem contract_rows (u : Basis (Fin n) ℝ S)
    (hu : ∀ i j, (u i).val ⬝ᵥ (u j).val = (Pi.single i 1 : Vec n) j) :
    OrthonormalRows (contract u) := by
  intro i j
  simpa only [contract, LinearMap.coe_mk, AddHom.coe_mk, dotProduct_single_one]
    using (show (∑ k, (u i).val k * (u j).val k) = _ from hu i j)

private theorem contract_expand (u : Basis (Fin n) ℝ S)
    (hu : ∀ i j, (u i).val ⬝ᵥ (u j).val = (Pi.single i 1 : Vec n) j)
    (x : Vec n) : contract u (expand u x) = x := by
  funext i
  change (u i).val ⬝ᵥ expand u x = x i
  rw [expand_apply, dotProduct_sum, Fintype.sum_eq_single i]
  · rw [dotProduct_smul, hu i i, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro j h
    rw [dotProduct_smul, hu i j, Pi.single_eq_of_ne h, smul_zero]

private theorem contract_kernel (hq : Traced Q)
    (u : Basis (Fin n) ℝ (LinearMap.range (action Q))) :
    LinearMap.ker (contract u) = LinearMap.ker (action Q) := by
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker]
  constructor
  · intro hx
    have hz (i : Fin n) : (u i).val ⬝ᵥ x = 0 := congrFun hx i
    funext j
    let y : LinearMap.range (action Q) := ⟨action Q (Pi.single j 1), _, rfl⟩
    have hspan : expand u (u.equivFun y) = action Q (Pi.single j 1) := by
      change (u.equivFun.symm (u.equivFun y)).val = _
      rw [LinearEquiv.symm_apply_apply]
    have h : action Q (Pi.single j 1) ⬝ᵥ x = 0 := by
      rw [← hspan, expand_apply, sum_dotProduct]
      exact sum_eq_zero fun i _ => by rw [smul_dotProduct, hz i, smul_zero]
    rw [symmetric_pair hq, dotProduct_single_one] at h
    exact h
  · intro hx
    funext i
    obtain ⟨y, hy⟩ := (u i).property
    change (u i).val ⬝ᵥ x = 0
    rw [← hy, symmetric_pair hq, hx, zero_dotProduct]

private theorem projected_eval (hq : Traced Q)
    (u : Basis (Fin n) ℝ (LinearMap.range (action Q)))
    (hu : ∀ i j, (u i).val ⬝ᵥ (u j).val = (Pi.single i 1 : Vec n) j)
    (x : Vec m) : eval Q x = eval (pullForm (expand u) Q) (contract u x) := by
  have hz : expand u (contract u x) - x ∈ LinearMap.ker (contract u) := by
    rw [LinearMap.mem_ker, map_sub, contract_expand u hu, sub_self]
  rw [contract_kernel hq u, LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  rw [eval_pullForm, ← self_pair, ← self_pair, hz, symmetric_pair hq x (expand u (contract u x)), hz]

private theorem trace_projected (P : Vec m →ₗ[ℝ] Vec n) (hp : OrthonormalRows P)
    (R : Mat n) : (∑ k, pullForm P R k k) = ∑ i, R i i := by
  unfold pullForm
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp only [mul_assoc, ← mul_sum, hp i]
  simp [Pi.single_apply]

private theorem symmetric_pull (P : Vec n →ₗ[ℝ] Vec m) (hq : Traced Q) (i j : Fin n) :
    pullForm P Q i j = pullForm P Q j i := by
  unfold pullForm
  rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hq.symmetric k l]; ring

private theorem matrix_entry (Q : Mat m) (i j : Fin m) :
    action Q (Pi.single i 1) ⬝ᵥ Pi.single j 1 = Q i j := by
  rw [dotProduct_single_one]
  simp [action, Pi.single_apply]

/-- Polarization recovers every symmetric matrix entry. -/
theorem Traced.eq_of_eval_eq {R : Mat m} (hq : Traced Q) (hr : Traced R)
    (he : ∀ x, eval Q x = eval R x) : Q = R := by
  funext i j
  have h := eval_line hq (Pi.single j 1) (Pi.single i 1) 1
  have h' := eval_line hr (Pi.single j 1) (Pi.single i 1) 1
  simp only [matrix_entry, he] at h h'
  linarith only [h, h']

private theorem range_factorization (hq : Traced Q)
    (u : Basis (Fin n) ℝ (LinearMap.range (action Q)))
    (hu : ∀ i j, (u i).val ⬝ᵥ (u j).val = (Pi.single i 1 : Vec n) j) :
    0 < n ∧ ∃ (P : Vec m →ₗ[ℝ] Vec n) (R : Mat n), OrthonormalRows P ∧ Traced R ∧
      (∀ y, y ≠ 0 → 0 < eval R y) ∧ LinearMap.ker P = LinearMap.ker (action Q) ∧
      Q = pullForm P R := by
  let P := contract u
  let R := pullForm (expand u) Q
  have hp : OrthonormalRows P := contract_rows u hu
  have hk : LinearMap.ker P = LinearMap.ker (action Q) := contract_kernel hq u
  have he (x : Vec m) : eval Q x = eval (pullForm P R) x :=
    (projected_eval hq u hu x).trans (eval_pullForm P R x).symm
  have hr : Traced R := by
    refine ⟨symmetric_pull _ hq, ?_, ?_⟩
    · rw [← trace_projected P hp R, ← hq.trace]
      refine sum_congr rfl fun i _ => ?_
      simpa [eval, Pi.single_apply] using (he (Pi.single i 1)).symm
    · intro y
      rw [show R = pullForm (expand u) Q from rfl, eval_pullForm]
      exact hq.positive _
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · have := hr.trace
      simp at this
    · exact hn
  refine ⟨hn, P, R, hp, hr, ?_, hk, hq.eq_of_eval_eq (traced_pullForm P hp hr) he⟩
  intro y hy
  apply lt_of_le_of_ne (hr.positive y)
  intro hz
  have hh : eval Q (expand u y) = 0 := (eval_pullForm (expand u) Q y).symm.trans hz.symm
  have hm : expand u y ∈ LinearMap.ker (action Q) := (eval_zero_iff hq _).mp hh
  rw [← hk, LinearMap.mem_ker] at hm
  exact hy ((contract_expand u hu y).symm.trans hm)

/-- A trace-one positive semidefinite form factors through an orthogonal
projection onto its positive-dimensional range. In range coordinates the
new form is positive definite and still has trace one. -/
theorem range_projection (hq : Traced Q) :
    let n := finrank ℝ (LinearMap.range (action Q))
    0 < n ∧ ∃ (P : Vec m →ₗ[ℝ] Vec n) (R : Mat n), OrthonormalRows P ∧ Traced R ∧
      (∀ x, x ≠ 0 → 0 < eval R x) ∧ LinearMap.ker P = LinearMap.ker (action Q) ∧
      Q = pullForm P R := by
  obtain ⟨u, hu⟩ := coordinate_basis (LinearMap.range (action Q))
  exact range_factorization hq u hu

end IPGeometry.Forms
