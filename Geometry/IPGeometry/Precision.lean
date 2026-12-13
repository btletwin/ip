import IP.Specification
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Rounding a real error tolerance to a unary precision request

The same program and the same two time constants suffice in either
formulation. Only the natural exponent appears on the input tape.
-/

noncomputable section

namespace IPGeometry.Precision

open IP IP.BitMachine

def exponent (δ : ℝ) : ℕ := ⌈Real.log (1/δ) / Real.log 2⌉₊

theorem dyadic_eq (k : ℕ) : (Risk.dyadic k : ℝ) = 1 / 2^k := by
  simp [Risk.dyadic]

private theorem log_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

/-- The exponent is the least precision giving the requested error bound. -/
theorem exponent_le_iff {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    exponent δ ≤ k ↔ (Risk.dyadic k : ℝ) ≤ δ := by
  rw [exponent, Nat.ceil_le, div_le_iff₀ log_pos, ← Real.log_pow,
    Real.log_le_log_iff (by positivity) (by positivity), dyadic_eq,
    one_div_le (by positivity) hδ]

theorem dyadic_le {δ : ℝ} (hδ : 0 < δ) : (Risk.dyadic (exponent δ) : ℝ) ≤ δ :=
  (exponent_le_iff hδ _).mp le_rfl

theorem two_le_exponent {δ : ℝ} (hδ : 0 < δ) (hhalf : δ < 1/2) :
    2 ≤ exponent δ := by
  have h : ¬ exponent δ ≤ 1 := by
    rw [exponent_le_iff hδ, dyadic_eq, pow_one]
    exact not_le.mpr hhalf
  omega

@[simp] theorem exponent_dyadic (k : ℕ) : exponent (Risk.dyadic k) = k := by
  rw [dyadic_eq, exponent, one_div_one_div, Real.log_pow,
    mul_div_cancel_right₀ _ log_pos.ne', Nat.ceil_natCast]

theorem dyadic_range {k : ℕ} (hk : 2 ≤ k) :
    0 < (Risk.dyadic k : ℝ) ∧ (Risk.dyadic k : ℝ) < 1/2 := by
  rw [dyadic_eq]
  refine ⟨by positivity, one_div_lt_one_div_of_lt (by norm_num) ?_⟩
  exact lt_of_lt_of_le (by norm_num : (2 : ℝ) < 2^2) (pow_le_pow_right₀ (by norm_num) hk)

/-- Real-tolerance guarantee. Reading a real number is outside the
machine interface. Both the input and the clock use its rounded exponent. -/
def Solves (P : Program) : Prop :=
  ∃ A C : ℕ, ∀ {n : ℕ} (p : Rational.System n) (c : Rational.Coeff n) (δ : ℝ),
    0 < δ → δ < 1/2 →
      let k := exponent δ
      let input := Encoding.input p c k
      let time := Policy.price A C n (BitSize.input p c) k
      P.HaltsWithin input time ∧ (P.bad input (Runtime.GoodOutput p c) time : ℝ) ≤ δ

variable {P : Program}

theorem of_dyadic (h : IP.Runtime.Solves P) : Solves P := by
  obtain ⟨A,C,h⟩ := h
  refine ⟨A,C,?_⟩
  intro n p c δ hδ hhalf
  obtain ⟨ht,hr⟩ := h p c (exponent δ) (two_le_exponent hδ hhalf)
  exact ⟨ht, le_trans (Rat.cast_le.mpr hr) (dyadic_le hδ)⟩

theorem to_dyadic (h : Solves P) : IP.Runtime.Solves P := by
  obtain ⟨A,C,h⟩ := h
  refine ⟨A,C,?_⟩
  intro n p c k hk
  obtain ⟨hδ,hhalf⟩ := dyadic_range hk
  have hr := h p c (Risk.dyadic k) hδ hhalf
  rw [exponent_dyadic] at hr
  exact ⟨hr.1, Rat.cast_le.mp hr.2⟩

theorem solves_iff : Solves P ↔ IP.Runtime.Solves P := ⟨to_dyadic, of_dyadic⟩

theorem singleExponential_iff : IP.Runtime.SingleExponential ↔ ∃ P, Solves P :=
  exists_congr fun _ => solves_iff.symm

end IPGeometry.Precision
