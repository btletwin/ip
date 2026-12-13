import IPGeometry.ClosestBox
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact inverse coordinates of a rational basis

The entry table lists the basis vectors as rows. The map from
coefficients to ambient vectors therefore has the transposed table as
its matrix. The determinant and adjugate are finite computations over
the rationals. No additional input data are needed for the inverse.
-/

open IPGeometry.Forms
open scoped Matrix

namespace IPGeometry.RationalCost

variable {m d N p : ℕ} {e : Module.Basis (Fin m) ℝ (Vec m)}
    {A R : Entries m} {Q : Mat m}

private def basisMatrix (A : Entries m) : Matrix (Fin m) (Fin m) ℚ :=
  (Matrix.of A)ᵀ

private def inverseMatrix (A : Entries m) : Matrix (Fin m) (Fin m) ℚ :=
  let P := basisMatrix A
  P.det⁻¹ • P.adjugate

/-- Row i is the i-th basis coordinate functional. -/
def inverse (A : Entries m) : Entries m := inverseMatrix A

private theorem expand (he : ∀ i j, e i j = (A i j : ℝ)) (x : Vec m) :
    (Rat.castHom ℝ).mapMatrix (basisMatrix A) *ᵥ x = e.equivFun.symm x := by
  rw [e.equivFun_symm_apply]
  funext j
  change (∑ i, (A i j : ℝ) * x i) = _
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, he, mul_comm]

private theorem left_inverse (he : ∀ i j, e i j = (A i j : ℝ)) :
    inverseMatrix A * basisMatrix A = 1 := by
  let f := Rat.castHom ℝ
  have hs : Function.Surjective (f.mapMatrix (basisMatrix A)).mulVec := by
    intro x
    exact ⟨e.equivFun x, (expand he _).trans (e.equivFun.symm_apply_apply _)⟩
  obtain ⟨B,hB⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp hs
  have hd : (basisMatrix A).det ≠ 0 := by
    intro hz
    apply Matrix.det_ne_zero_of_right_inverse hB
    rw [← f.map_det, hz, map_zero]
  change ((basisMatrix A).det⁻¹ • (basisMatrix A).adjugate) * basisMatrix A = 1
  rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, inv_mul_cancel₀ hd, one_smul]

theorem inverse_spec (he : ∀ i j, e i j = (A i j : ℝ)) :
    ∀ x i, e.equivFun x i = ∑ j, (inverse A i j : ℝ)*x j := by
  intro x i
  let f := Rat.castHom ℝ
  have hi := congrArg (f.mapMatrix (m := Fin m)) (left_inverse he)
  rw [map_mul, map_one] at hi
  have hh : f.mapMatrix (inverseMatrix A) *ᵥ x = e.equivFun x := by
    calc
      _ = f.mapMatrix (inverseMatrix A) *ᵥ
          (f.mapMatrix (basisMatrix A) *ᵥ e.equivFun x) := by
        rw [show f.mapMatrix (basisMatrix A) *ᵥ e.equivFun x = x from
          (expand he _).trans (e.equivFun.symm_apply_apply _)]
      _ = _ := by rw [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec]
  exact (congrFun hh i).symm

/-- Exhaustive empirical cost from the basis and the form alone. -/
def evaluate (d : ℕ) (A R : Entries m) (ω : Fin N → Fin m → Fin p) : ℚ :=
  empiricalCost d A (inverse A) R ω

theorem evaluate_spec (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ)) (hq : ∀ i j, Q i j = (R i j : ℝ))
    (hr : Regular d Q) (ω : Fin N → Fin m → Fin p) :
    (evaluate d A R ω:ℝ) =
      empirical (TorusGrid.lattice e) (fun k => gridPoint e (ω k)) Q :=
  empiricalCost_spec hm hd he (inverse_spec he) hq hr ω

end IPGeometry.RationalCost
