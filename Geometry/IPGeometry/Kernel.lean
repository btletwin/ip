import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Gaussian mass of compact nonempty fibers

A translated unit Gaussian gives the lower bound. A wider Gaussian
times a constant depending on the enclosing ball dominates the kernel.
Neither bound needs convexity.
-/

open MeasureTheory Real
open scoped Real

noncomputable section

namespace IPGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def kernel (K : Set E) (z : E) : ℝ := Real.exp (-π * Metric.infDist z K ^ 2)

def wills (K : Set E) : ℝ := ∫ z, kernel K z

private theorem gaussian_integrable {a : ℝ} (ha : 0 < a) :
    Integrable (fun z : E => Real.exp (-a * ‖z‖^2)) := by
  apply Integrable.of_integral_ne_zero
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm ha]
  positivity

theorem kernel_integrable {K : Set E} (hk : IsCompact K) (hne : K.Nonempty) :
    Integrable (kernel K) := by
  obtain ⟨R, hR⟩ := hk.isBounded.exists_norm_le
  have hg := gaussian_integrable (E := E) (show 0 < π/2 by positivity)
  have hc : Continuous (kernel K) :=
    (continuous_const.mul ((Metric.continuous_infDist_pt K).pow 2)).rexp
  apply (hg.const_mul (Real.exp (π*R^2))).mono' hc.aestronglyMeasurable
  filter_upwards with z
  obtain ⟨y, hy, he⟩ := hk.exists_infDist_eq_dist hne z
  have ht : ‖z‖ ≤ ‖z-y‖ + R := by
    calc
      ‖z‖ = ‖z-y+y‖ := by rw [sub_add_cancel]
      _ ≤ ‖z-y‖ + ‖y‖ := norm_add_le _ _
      _ ≤ _ := add_le_add_left (hR y hy) _
  have hs : ‖z‖^2 ≤ 2 * ‖z-y‖^2 + 2 * R^2 := by
    nlinarith [pow_le_pow_left₀ (norm_nonneg z) ht 2, sq_nonneg (‖z-y‖ - R)]
  rw [kernel, Real.norm_of_nonneg (Real.exp_pos _).le, he, dist_eq_norm, ← Real.exp_add,
    Real.exp_le_exp]
  nlinarith [mul_le_mul_of_nonneg_left hs Real.pi_pos.le]

theorem wills_one_le {K : Set E} (hk : IsCompact K) (hne : K.Nonempty) :
    1 ≤ wills K := by
  obtain ⟨x, hx⟩ := hne
  let g (z : E) := Real.exp (-π * ‖z‖^2)
  have hg : Integrable g := gaussian_integrable Real.pi_pos
  calc
    1 = ∫ z : E, g z := by
      unfold g
      rw [GaussianFourier.integral_rexp_neg_mul_sq_norm Real.pi_pos, div_self Real.pi_ne_zero,
        Real.one_rpow]
    _ = ∫ z : E, g (z-x) := (integral_sub_right_eq_self g x).symm
    _ ≤ wills K := by
      apply integral_mono (hg.comp_sub_right x) (kernel_integrable hk ⟨x, hx⟩)
      intro z
      change Real.exp (-π * ‖z-x‖^2) ≤ kernel K z
      rw [kernel, Real.exp_le_exp, ← dist_eq_norm]
      exact mul_le_mul_of_nonpos_left
        (pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem hx) 2)
        (neg_nonpos.mpr Real.pi_pos.le)

end IPGeometry
