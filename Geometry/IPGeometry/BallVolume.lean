import IPGeometry.Forms
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Volume of the ball of squared radius 4mF

The product of one-dimensional Gaussians, multiplied by exp(m), is
at least one throughout the ball. Its integral gives an upper bound
whose base is independent of dimension.
-/

open MeasureTheory Real
open scoped Real

noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} {F : ℝ}

def ballConstant : ℝ := exp 1 * √(4 * π)

theorem ballConstant_pos : 0 < ballConstant := by unfold ballConstant; positivity

private def envelope (F : ℝ) (x : Vec m) : ℝ :=
  exp m * exp (-((4*F)⁻¹) * energy x)

private theorem envelope_integral (m : ℕ) (F : ℝ) :
    (∫ x : Vec m, envelope F x) = (ballConstant * √F)^m := by
  let g (y : ℝ) := exp (-((4*F)⁻¹) * y^2)
  have hs (x : Vec m) : exp (-((4*F)⁻¹) * energy x) = ∏ i, g (x i) := by
    rw [energy, Finset.mul_sum, Real.exp_sum]
  unfold envelope
  simp_rw [hs]
  rw [integral_const_mul, integral_fintype_prod_volume_eq_pow (ι := Fin m) g,
    Fintype.card_fin]
  unfold g
  rw [integral_gaussian, div_inv_eq_mul, show π*(4*F) = 4*π*F by ring,
    Real.sqrt_mul (by positivity), ballConstant, mul_assoc, mul_pow (exp 1), ← Real.exp_nat_mul,
    mul_one]

private theorem envelope_lower (hF : 0 < F) (x : Vec m)
    (hx : energy x ≤ 4*(m : ℝ)*F) : 1 ≤ envelope F x := by
  rw [envelope, ← Real.exp_add, Real.one_le_exp_iff, neg_mul, ← sub_eq_add_neg,
    sub_nonneg, inv_mul_le_iff₀ (by positivity)]
  exact hx.trans_eq (by ring)

/-- The volume estimate holds also in dimension zero. -/
theorem ball_volume (hF : 0 < F) :
    volume {x : Vec m | energy x ≤ 4*(m : ℝ)*F} ≤
      ENNReal.ofReal ((ballConstant * Real.sqrt F)^m) := by
  have hi : Integrable (envelope F : Vec m → ℝ) := by
    apply Integrable.of_integral_ne_zero
    rw [envelope_integral]
    exact (pow_pos (mul_pos ballConstant_pos (Real.sqrt_pos.mpr hF)) m).ne'
  rw [← envelope_integral]
  exact hi.measure_le_integral (Filter.Eventually.of_forall fun x =>
    (mul_pos (exp_pos _) (exp_pos _)).le) (envelope_lower hF)

end IPGeometry.Forms
