import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Logarithmic price of a stretch

Convert two integral bounds and the residual moment estimates to a
first-order logarithmic expansion with an explicit quadratic error.
-/

open Real
open scoped Real

namespace IPGeometry

/-- The reciprocal tangent estimate stays quadratic for this whole range
of log-stretches. Here u denotes the first-order loss, between zero and s. -/
private theorem log_lower {s u r : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10)
    (h₀ : 0 ≤ u) (h₁ : u ≤ s) (hr : 0 < r) (hl : 1-u-4*s^2 ≤ r) :
    -10*s^2 ≤ log r + u := by
  have hsmall : 10*s^2 ≤ s := by linarith only [mul_le_mul_of_nonneg_right hu hs]
  have hcross : (u + 4*s^2) * (u + 10*s^2) ≤ (2*s) * (2*s) :=
    mul_le_mul (by linarith [sq_nonneg s]) (by linarith) (by positivity) (by positivity)
  have hprod := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 1 + u + 10*s^2)
  have hrec : r⁻¹ ≤ 1 + u + 10*s^2 := by
    apply (inv_le_iff_one_le_mul₀' hr).mpr
    linarith only [hprod, hcross, sq_nonneg s]
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hr)
  rw [log_inv] at ht
  linarith only [ht, hrec]

/-- The first-order term is the normalized residual covariance in the
stretch direction. The price constant is independent of dimension. -/
theorem log_price {s W I a b : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10)
    (hW : 0 < W) (hI : 0 < I) (ha : 0 ≤ a) (ha' : 2*π*a ≤ W)
    (hb : b ≤ 2*exp π*W)
    (hl : W - 2*s*π*a - s^2*(8*π*a) ≤ I)
    (hh : I ≤ W - 2*s*π*a + s^2*(4*π*a + 4*π^2*b)) :
    |log (exp s * I / W) - s*(1 - 2*π*a/W)| ≤ (10 + 8*π^2*exp π)*s^2 := by
  have hr := div_pos hI hW
  have h₀ : 0 ≤ s*(2*π*a/W) := by positivity
  have h₁ : s*(2*π*a/W) ≤ s := by
    have := mul_le_mul_of_nonneg_left ((div_le_one hW).mpr ha') hs
    simpa using this
  have h₂ := mul_le_mul_of_nonneg_left ha' (sq_nonneg s)
  have h₃ := mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ s^2 * π^2)
  have hlo : 1-s*(2*π*a/W)-4*s^2 ≤ I/W := by
    rw [le_div_iff₀ hW, sub_mul, sub_mul, one_mul, mul_assoc s, div_mul_cancel₀ _ hW.ne']
    linarith only [hl, h₂]
  have hhi : I/W ≤ 1-s*(2*π*a/W) + (2 + 8*π^2*exp π)*s^2 := by
    rw [div_le_iff₀ hW, add_mul, sub_mul, one_mul, mul_assoc s, div_mul_cancel₀ _ hW.ne']
    linarith only [hh, h₂, h₃]
  rw [mul_div_assoc, log_mul (exp_pos _).ne' hr.ne', log_exp, abs_le]
  constructor
  · have hcost : 0 ≤ 8*π^2*exp π*s^2 := by positivity
    linarith only [log_lower hs hu h₀ h₁ hr hlo, hcost]
  · linarith only [hhi, log_le_sub_one_of_pos hr, sq_nonneg s]

/-- A uniform quadratic remainder gives the indicated right derivative at zero. -/
theorem right_log_derivative {f : ℝ → ℝ} {m C : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → s ≤ 1/10 → |f s - f 0 - s*m| ≤ C*s^2) :
    HasDerivWithinAt f m (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  have hp : 0 < max 1 C := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  filter_upwards [Icc_mem_nhdsGE (show (0 : ℝ) < 1/10 by norm_num),
    Icc_mem_nhdsGE (div_pos hε hp)] with s hs ht
  simp only [sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg hs.1]
  have hsmall : C * s ≤ ε := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (le_max_right 1 C) hs.1).trans
      ((le_div_iff₀ hp).mp ht.2)
  refine (h s hs.1 hs.2).trans ?_
  rw [sq, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hsmall hs.1

end IPGeometry
