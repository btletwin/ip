import Mathlib.Analysis.InnerProductSpace.LinearMap
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.Ring

/-!
# Change of variables for a rank-one metric stretch

A stretch by logarithmic amount `s` multiplies the component in the unit
direction `v` by `exp s`. We compute its squared norm and determinant. We
use the pushforward of Haar measure for the integral transformation.
-/

open MeasureTheory
open scoped InnerProductSpace
noncomputable section

namespace IPGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def stretchMap (v : E) (s : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight v).comp
    ((Real.exp s - 1) • innerₗ E v)

theorem stretchMap_apply (v : E) (s : ℝ) (x : E) :
    stretchMap v s x = x + ((Real.exp s - 1) * ⟪v, x⟫_ℝ) • v := rfl

theorem stretch_norm {v : E} (hv : ‖v‖ = 1) (s : ℝ) (x : E) :
    ‖stretchMap v s x‖^2 = ‖x‖^2 + (Real.exp (2*s)-1) * ⟪v,x⟫_ℝ^2 := by
  rw [stretchMap_apply, norm_add_sq_real, real_inner_smul_right, real_inner_comm v x,
    norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs, two_mul s, Real.exp_add]
  ring

variable [FiniteDimensional ℝ E]

/-- Reduce the determinant of an identity plus a rank-one map to a
one-dimensional determinant by interchanging the two rectangular factors. -/
private theorem det_rank_one (u : ℝ →ₗ[ℝ] E) (w : E →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + u.comp w) = 1 + w (u 1) := by
  let b := Module.finBasis ℝ E
  let r := Module.Basis.singleton Unit ℝ
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b r b, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp r b r, ← LinearMap.toMatrix_id r,
    ← map_add, LinearMap.det_toMatrix, LinearMap.det_ring]
  rfl

theorem stretch_det {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    LinearMap.det (stretchMap v s) = Real.exp s := by
  rw [stretchMap, det_rank_one]
  change 1 + (Real.exp s - 1) * ⟪v, (1 : ℝ) • v⟫_ℝ = _
  rw [one_smul, real_inner_self_eq_norm_sq, hv]
  ring

variable [MeasurableSpace E] [BorelSpace E]

theorem stretch_integral {v : E} (hv : ‖v‖ = 1) (s : ℝ) (f : E → ℝ) :
    (∫ x, f x) = Real.exp s * ∫ x, f (stretchMap v s x) := by
  have hd : LinearMap.det (stretchMap v s) ≠ 0 := by
    rw [stretch_det hv]
    exact (Real.exp_pos s).ne'
  have he : MeasurableEmbedding (stretchMap v s) :=
    ((stretchMap v s).equivOfDetNeZero hd).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  rw [← he.integral_map f, Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd,
    stretch_det hv, integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _),
    abs_of_pos (inv_pos.mpr (Real.exp_pos s)), smul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (Real.exp_pos s).ne', one_mul]

end IPGeometry
