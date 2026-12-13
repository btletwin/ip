import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Nearest point estimates for one stretch of a hidden fiber in §4.
All dimensions and lower-dimensional nonempty convex fibers are allowed.
-/

open Real Set
open scoped InnerProductSpace
noncomputable section

namespace IPGeometry

structure Body (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  carrier : Set E
  compact : IsCompact carrier
  convex : Convex ℝ carrier
  inhabited : carrier.Nonempty

namespace Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Body E)

def proj (x : E) : E := (D.compact.exists_infDist_eq_dist D.inhabited x).choose

theorem proj_mem (x : E) : D.proj x ∈ D.carrier :=
  (D.compact.exists_infDist_eq_dist D.inhabited x).choose_spec.1

theorem dist_eq (x : E) : Metric.infDist x D.carrier = ‖x - D.proj x‖ :=
  (D.compact.exists_infDist_eq_dist D.inhabited x).choose_spec.2.trans (dist_eq_norm _ _)

theorem normal (x : E) {y : E} (h : y ∈ D.carrier) : ⟪x - D.proj x, y - D.proj x⟫_ℝ ≤ 0 := by
  have e := (D.dist_eq x).symm
  simp only [Metric.infDist_eq_iInf, dist_eq_norm] at e
  exact (norm_eq_iInf_iff_real_inner_le_zero D.convex (D.proj_mem x)).mp e y h

theorem proj_lipschitz : LipschitzWith 1 D.proj := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [NNReal.coe_one, one_mul, dist_eq_norm]
  have hx := D.normal x (D.proj_mem y)
  have hy := D.normal y (D.proj_mem x)
  have aux : ‖D.proj x - D.proj y‖ ^ 2 ≤ ⟪x - y, D.proj x - D.proj y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right] at hx hy ⊢
    linarith
  have h := aux.trans ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  rcases eq_or_ne (D.proj x - D.proj y) 0 with he | he
  · simp [he]
  · exact le_of_mul_le_mul_right (by rwa [sq] at h) (norm_pos_iff.mpr he)

def residual (v x : E) : ℝ := ⟪v, x - D.proj x⟫_ℝ

theorem continuous_residual (v : E) : Continuous (D.residual v) :=
  continuous_const.inner (continuous_id.sub D.proj_lipschitz.continuous)

theorem pythagoras (x : E) {y : E} (hy : y ∈ D.carrier) :
    Metric.infDist x D.carrier ^ 2 + ‖y - D.proj x‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
  calc
    _ ≤ ‖(x - D.proj x) - (y - D.proj x)‖ ^ 2 := by
      rw [norm_sub_sq_real (x - D.proj x), D.dist_eq]
      linarith [D.normal x hy]
    _ = _ := by rw [sub_sub_sub_cancel_right]

/-- The nearest point at x is a competitor at the translated target. -/
theorem translate {v : E} (hv : ‖v‖ = 1) (x : E) (t : ℝ) :
    Metric.infDist (x - t • v) D.carrier ^ 2 ≤
      Metric.infDist x D.carrier ^ 2 - 2*t*D.residual v x + t^2 := by
  have le := Metric.infDist_le_dist_of_mem (x := x - t • v) (D.proj_mem x)
  apply (pow_le_pow_left₀ Metric.infDist_nonneg le 2).trans
  rw [dist_eq_norm, sub_right_comm, norm_sub_sq_real, real_inner_smul_right,
    real_inner_comm v _, norm_smul, hv, Real.norm_eq_abs, mul_one, sq_abs,
    D.dist_eq, residual]
  exact le_of_eq (by ring)

private theorem complete_square (a b t : ℝ) :
    (1 - Real.exp (-t)) * a^2 ≤ (a-b)^2 + (Real.exp t - 1)*b^2 := by
  rw [Real.exp_neg]
  apply le_of_mul_le_mul_left _ (Real.exp_pos t)
  field_simp
  nlinarith only [sq_nonneg (a - Real.exp t * b)]

/-- Dual lower estimate from the old residual. The right side is the
squared stretched distance to any competitor y. -/
theorem comparison {v : E} (hv : ‖v‖ = 1) (x : E) {y : E} (hy : y ∈ D.carrier) (t : ℝ) :
    Metric.infDist x D.carrier ^ 2 + (1 - Real.exp (-t)) * D.residual v x^2 ≤
      ‖x-y‖^2 + (Real.exp t - 1) * ⟪v, x-y⟫_ℝ^2 := by
  have h := complete_square (D.residual v x) ⟪v, x-y⟫_ℝ t
  have e : D.residual v x - ⟪v, x-y⟫_ℝ = ⟪v, y - D.proj x⟫_ℝ := by
    rw [residual, ← inner_sub_right, sub_sub_sub_cancel_left]
  rw [e] at h
  have m := abs_real_inner_le_norm v (y - D.proj x)
  rw [hv, one_mul] at m
  have hh := pow_le_pow_left₀ (abs_nonneg _) m 2
  rw [sq_abs] at hh
  linarith [D.pythagoras x hy]

end Body
end IPGeometry
