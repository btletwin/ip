import IPGeometry.Residual
import IPGeometry.Kernel
import IPGeometry.StretchMap
import IPGeometry.Price

/-!
# Pointwise control of the pulled-back Gaussian

For the upper bound, apply the dual distance estimate to a nearest point
in the stretched image. For the lower bound, the image of the old nearest
point is an admissible competitor. The scalar estimates isolate the same
first-order term in both bounds.
-/

open MeasureTheory Real
open scoped Real InnerProductSpace
noncomputable section

namespace IPGeometry.Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Body E)

/-- Gaussian kernel of the stretched body in the original coordinates. -/
def deformed (v : E) (s : ℝ) (x : E) : ℝ :=
  kernel ((stretchMap v s) '' D.carrier) (stretchMap v s x)

theorem deformed_lower {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s)
    (hu : s ≤ 1/10) (x : E) :
    (1 - 2*s*π*(D.residual v x)^2 - s^2*(8*π*(D.residual v x)^2)) *
      kernel D.carrier x ≤ D.deformed v s x := by
  have hm : stretchMap v s (D.proj x) ∈ stretchMap v s '' D.carrier :=
    Set.mem_image_of_mem _ (D.proj_mem x)
  have ht := pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (x := stretchMap v s x) hm) 2
  rw [dist_eq_norm, ← map_sub, stretch_norm hv, ← D.dist_eq x] at ht
  refine (mul_le_mul_of_nonneg_right (price_lower hs hu (D.residual v x))
    (show 0 ≤ kernel D.carrier x from (Real.exp_pos _).le)).trans ?_
  rw [deformed, kernel, kernel, ← Real.exp_add, Real.exp_le_exp, residual]
  linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

variable [FiniteDimensional ℝ E]

theorem deformed_upper {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (x : E) :
    D.deformed v s x ≤
      (1 - 2*s*π*(D.residual v x)^2 +
        s^2 * (4*π*(D.residual v x)^2 + 4*π^2*(D.residual v x)^4)) *
      kernel D.carrier x := by
  have hc := D.compact.image (stretchMap v s).continuous_of_finiteDimensional
  obtain ⟨z, hz, he⟩ := hc.exists_infDist_eq_dist (D.inhabited.image _) (stretchMap v s x)
  obtain ⟨y, hy, rfl⟩ := hz
  rw [dist_eq_norm, ← map_sub] at he
  have ht := D.comparison hv x hy (2*s)
  rw [← stretch_norm hv, ← neg_mul] at ht
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (price_upper hs (D.residual v x))
    (show 0 ≤ kernel D.carrier x from (Real.exp_pos _).le))
  rw [deformed, kernel, kernel, ← Real.exp_add, Real.exp_le_exp, he]
  linarith only [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

variable [MeasurableSpace E] [BorelSpace E]

theorem deformed_integrable {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    Integrable (D.deformed v s) := by
  have hc := D.compact.image (stretchMap v s).continuous_of_finiteDimensional
  have hp := wills_one_le hc (D.inhabited.image _)
  rw [wills, stretch_integral hv s] at hp
  change 1 ≤ Real.exp s * ∫ x, D.deformed v s x at hp
  apply Integrable.of_integral_ne_zero
  intro he
  rw [he, mul_zero] at hp
  exact one_pos.not_ge hp

end IPGeometry.Body
