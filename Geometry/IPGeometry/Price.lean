import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Scalar errors in a rank-one Gaussian stretch

These are pointwise inequalities in the residual component u. They keep
the contribution linear in the log-stretch s explicit and control both
remainders by a polynomial in u times s².
-/

open Real
open scoped Real

namespace IPGeometry

/-- For a nonnegative argument, use the tangent bound in the denominator. -/
private theorem exp_neg_quadratic {w : ℝ} (hw : 0 ≤ w) :
    exp (-w) ≤ 1 - w + w^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 1 + w by linarith)
  calc
    _ ≤ exp w * exp (-w) := mul_le_mul_of_nonneg_right
      (by linarith only [add_one_le_exp w]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    _ ≤ _ := by nlinarith only [pow_nonneg hw 3]

private theorem exp_small_quadratic {w : ℝ} (h₀ : 0 ≤ w) (hw : w ≤ 1/2) :
    exp w ≤ 1 + w + 2*w^2 := by
  apply le_of_mul_le_mul_right _ (show 0 < 1 - w by linarith)
  calc
    _ ≤ exp w * exp (-w) := mul_le_mul_of_nonneg_left
      (by linarith only [add_one_le_exp (-w)]) (exp_pos _).le
    _ = 1 := by rw [← exp_add, add_neg_cancel, exp_zero]
    _ ≤ _ := by
      have := mul_nonneg (pow_nonneg h₀ 2) (show 0 ≤ 1-2*w by linarith)
      nlinarith only [this]

theorem price_upper {s : ℝ} (hs : 0 ≤ s) (u : ℝ) :
    exp (-(1-exp (-2*s))*π*u^2) ≤
      1 - 2*s*π*u^2 + s^2 * (4*π*u^2 + 4*π^2*u^4) := by
  have ha : 0 ≤ 1 - exp (-2*s) := by
    apply sub_nonneg.mpr
    exact exp_le_one_iff.mpr (by linarith)
  have hl : 2*s - (2*s)^2 ≤ 1 - exp (-2*s) := by
    have h := exp_neg_quadratic (show 0 ≤ 2*s by linarith)
    rw [← neg_mul] at h
    linarith only [h]
  have hu : 1 - exp (-2*s) ≤ 2*s := by linarith only [add_one_le_exp (-2*s)]
  have hv : 0 ≤ π*u^2 := mul_nonneg pi_pos.le (sq_nonneg _)
  have h₁ := mul_le_mul_of_nonneg_right hl hv
  have h₂ := pow_le_pow_left₀ (mul_nonneg ha hv) (mul_le_mul_of_nonneg_right hu hv) 2
  have h₃ := exp_neg_quadratic (mul_nonneg ha hv)
  rw [← neg_mul, ← mul_assoc] at h₃
  linarith only [h₁, h₂, h₃]

theorem price_lower {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10) (u : ℝ) :
    1 - 2*s*π*u^2 - s^2*(8*π*u^2) ≤ exp (-(exp (2*s)-1)*π*u^2) := by
  have h₁ : exp (2*s) - 1 ≤ 2*s + 8*s^2 := by
    linarith only [exp_small_quadratic (mul_nonneg (by norm_num) hs) (show 2*s ≤ 1/2 by linarith)]
  have h₂ := mul_le_mul_of_nonneg_right h₁ (mul_nonneg pi_pos.le (sq_nonneg u))
  linarith only [h₂, add_one_le_exp (-(exp (2*s)-1)*π*u^2)]

/-- The two opposite exponential tilts control both moments with unit constant. -/
theorem price_moment_sharp (x : ℝ) :
    x^2 + x^4 ≤ exp (2*π*x) + exp (-2*π*x) := by
  have ht : |x|^2 + |x|^4 ≤ (|x| + 1)^4 := by
    nlinarith only [abs_nonneg x, sq_nonneg |x|, pow_nonneg (abs_nonneg x) 3]
  have hx : 4 * |x| ≤ 2*π*|x| := by
    linarith only [mul_le_mul_of_nonneg_right two_le_pi (abs_nonneg x)]
  calc
    _ = |x|^2 + |x|^4 := by rw [sq_abs, show |x|^4 = x^4 by
                              rw [show (4 : ℕ) = 2*2 by decide, pow_mul, sq_abs, pow_mul]]
    _ ≤ (|x| + 1)^4 := ht
    _ ≤ exp |x| ^ 4 := pow_le_pow_left₀ (by positivity) (add_one_le_exp _) _
    _ = exp (4 * |x|) := by simpa using (exp_nat_mul |x| 4).symm
    _ ≤ exp (2*π*|x|) := exp_le_exp.mpr hx
    _ ≤ _ := by
      rcases le_total 0 x with h | h
      · rw [abs_of_nonneg h]
        exact le_add_of_nonneg_right (exp_pos _).le
      · rw [abs_of_nonpos h, show 2*π*(-x) = -2*π*x by ring]
        exact le_add_of_nonneg_left (exp_pos _).le

theorem price_moment (x : ℝ) :
    x^2 + x^4 ≤ 512 * (exp (2*π*x) + exp (-2*π*x)) := by
  linarith only [price_moment_sharp x, exp_pos (2*π*x), exp_pos (-2*π*x)]

/-- A symmetric shift controls the second moment with the exact quadratic
coefficient at zero. -/
theorem shift_coshsq (x : ℝ) : 2 + x^2 ≤ exp x + exp (-x) := by
  have h : 0 ≤ |x|/2 := by positivity
  have hs := pow_le_pow_left₀ h (self_le_sinh_iff.mpr h) 2
  rw [div_pow, sq_abs] at hs
  have hc := cosh_two_mul (|x|/2)
  rw [show 2*(|x|/2) = |x| by ring, cosh_abs, cosh_eq] at hc
  linarith only [hs, hc, cosh_sq_sub_sinh_sq (|x|/2)]

/-- Extract the infinitesimal bound by testing a single sufficiently small
positive shift determined by the putative excess. -/
theorem limit_moment {a b : ℝ} (hb : 0 < b)
    (h : ∀ t : ℝ, 2*b + (2*π*t)^2 * a ≤ 2 * exp (π*t^2) * b) :
    2 * π * a ≤ b := by
  by_contra! hex
  have hp : 0 < 2*π*a := hb.trans hex
  let v := (2*π*a - b) / (2*(2*π*a))
  have hv : 0 < v := div_pos (sub_pos.mpr hex) (by positivity)
  have hv' : v < 1 := by
    apply (div_lt_one (by positivity : 0 < 2*(2*π*a))).mpr
    linarith only [hp, hb]
  have he : v * (2*(2*π*a)) = 2*π*a - b := div_mul_cancel₀ _ (by positivity)
  have hgap : 0 < 2*π*a*(1-v) - b := by linarith only [he, hex]
  let t := √(v / π)
  have ht : π*t^2 = v := by
    unfold t
    rw [Real.sq_sqrt (div_nonneg hv.le pi_pos.le), mul_div_cancel₀ _ pi_pos.ne']
  have ht' : (2*π*t)^2 * a = 2*v*(2*π*a) := by rw [← ht]; ring
  have htst := h t
  rw [ht', ht] at htst
  have hbound : (1-v) * exp v ≤ 1 := by
    calc
      _ ≤ exp (-v) * exp v := mul_le_mul_of_nonneg_right
        (by linarith only [add_one_le_exp (-v)]) (exp_pos v).le
      _ = 1 := by rw [← exp_add, neg_add_cancel, exp_zero]
  have h₁ := mul_le_mul_of_nonneg_left htst (sub_nonneg.mpr hv'.le)
  have h₂ := mul_le_mul_of_nonneg_right hbound hb.le
  linarith only [h₁, h₂, mul_pos hv hgap]

end IPGeometry
