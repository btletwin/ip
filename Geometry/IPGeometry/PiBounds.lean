import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Data.Rat.Lemmas

/-!
# Rational lower bounds for π

Use π/4 = arctan(1/2) + arctan(1/3). Pair successive terms of each
alternating expansion and round each nonnegative pair down to a common
integer grid. The evaluator uses only natural arithmetic and one final
rational reduction. Differentiation and the mean value theorem certify
the error of the finite polynomials.
-/

open Real Finset Set

namespace IPGeometry.PiBounds

def rounds (t : ℕ) : ℕ := t.log2 + 2

def scale (t : ℕ) : ℕ := 16 * rounds t * t

/-- The numerator of one term pair for arctan(1/d). -/
def weight (d i : ℕ) : ℕ := (4*i+3)*d^2 - (4*i+1)

def denominator (d i : ℕ) : ℕ := (4*i+1)*(4*i+3)*d^(4*i+3)

def digit (p d i : ℕ) : ℕ := (p * weight d i) / denominator d i

def total (p d k : ℕ) : ℕ := ∑ i ∈ range k, digit p d i

def numerator (t : ℕ) : ℕ :=
  4 * (total (scale t) 2 (rounds t) + total (scale t) 3 (rounds t))

/-- Request additive accuracy 1/t for positive t. -/
def estimate (t : ℕ) : ℚ := mkRat (numerator t) (scale t)

noncomputable section

private def primitive (i : ℕ) (x : ℝ) := x^(i+1) / ((i:ℝ)+1)

private def pair (i : ℕ) (x : ℝ) := primitive (4*i) x - primitive (4*i+2) x

private def error (k : ℕ) (x : ℝ) := arctan x - ∑ i ∈ range k, pair i x

private theorem primitive_deriv (i : ℕ) (x : ℝ) :
    HasDerivAt (primitive i) (x^i) x := by
  simpa only [primitive, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
    mul_div_cancel_left₀ _ (by positivity : (i:ℝ)+1 ≠ 0)] using
    (hasDerivAt_pow (i+1) x).div_const ((i:ℝ)+1)

private theorem error_deriv (k : ℕ) (x : ℝ) :
    HasDerivAt (error k) (x^(4*k) / (1+x^2)) x := by
  induction k with
  | zero =>
    rw [show error 0 = arctan by funext y; simp [error]]
    simpa using hasDerivAt_arctan x
  | succ k ih =>
    have hp : HasDerivAt (pair k) (x^(4*k) - x^(4*k+2)) x :=
      (primitive_deriv _ _).sub (primitive_deriv _ _)
    have he : error (k+1) = fun y => error k y - pair k y := by
      funext y
      rw [error, sum_range_succ, error, sub_add_eq_sub_sub]
    have hd : x^(4*(k+1)) / (1+x^2) =
        x^(4*k)/(1+x^2) - (x^(4*k) - x^(4*k+2)) := by
      rw [Nat.mul_succ, pow_add, pow_add]
      field_simp
      ring
    rw [he, hd]
    exact ih.sub hp

private theorem error_bound (k : ℕ) {x : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) :
    0 ≤ error k x ∧ error k x ≤ 1 / 2^(4*k) := by
  have hzero : error k 0 = 0 := by simp [error, pair, primitive]
  have hc : Continuous (error k) := continuous_iff_continuousAt.mpr
    fun z => (error_deriv k z).continuousAt
  obtain ⟨z,hz,he⟩ := exists_hasDerivAt_eq_slope (error k)
    (fun z => z^(4*k)/(1+z^2)) hx hc.continuousOn (fun z _ => error_deriv k z)
  rw [hzero, sub_zero, sub_zero, eq_div_iff hx.ne'] at he
  have hz0 := hz.1
  rw [← he]
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ z^(4*k)/(1+z^2) :=
      mul_le_of_le_one_right (by positivity) (by linarith)
    _ ≤ z^(4*k) := div_le_self (by positivity) (by nlinarith)
    _ ≤ (1/2:ℝ)^(4*k) := pow_le_pow_left₀ hz0.le (hz.2.le.trans hx') _
    _ = _ := by rw [div_pow, one_pow]

private theorem pair_eq {d : ℕ} (hd : 2 ≤ d) (i : ℕ) :
    pair i (d:ℝ)⁻¹ = (weight d i : ℝ) / denominator d i := by
  have hd' : 0 < d := by omega
  have hw : 4*i+1 ≤ (4*i+3)*d^2 := Nat.le_trans (by omega : 4*i+1 ≤ 4*i+3)
    (Nat.le_mul_of_pos_right _ (by positivity))
  rw [pair, primitive, primitive, weight, denominator, Nat.cast_sub hw]
  push_cast
  rw [show 4*i+3 = (4*i+1)+2 by omega, show 4*i+2+1 = (4*i+1)+2 by omega,
    inv_pow, inv_pow, pow_add]
  field_simp
  ring

private theorem digit_bound (p : ℕ) {d : ℕ} (hd : 2 ≤ d) (i : ℕ) :
    (digit p d i : ℝ) ≤ p * pair i (d:ℝ)⁻¹ ∧
      p * pair i (d:ℝ)⁻¹ ≤ (digit p d i : ℝ) + 1 := by
  have hd' : 0 < d := by omega
  have hb : 0 < denominator d i := by unfold denominator; positivity
  rw [pair_eq hd, ← mul_div_assoc, ← Nat.cast_mul]
  refine ⟨Nat.cast_div_le, ?_⟩
  rw [div_le_iff₀ (by positivity)]
  exact_mod_cast (Nat.lt_mul_div_succ (p * weight d i) hb).le.trans_eq (Nat.mul_comm _ _)

private theorem total_bound {p d : ℕ} (hp : 0 < p) (hd : 2 ≤ d) (k : ℕ) :
    0 ≤ arctan (d:ℝ)⁻¹ - (total p d k : ℝ) / p ∧
    arctan (d:ℝ)⁻¹ - (total p d k : ℝ) / p ≤ 1 / 2^(4*k) + k/(p:ℝ) := by
  have hp' : 0 < (p:ℝ) := by positivity
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hs₁ := Finset.sum_le_sum (s := range k) (fun i _ => (digit_bound p hd i).1)
  have hs₂ := Finset.sum_le_sum (s := range k) (fun i _ => (digit_bound p hd i).2)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul, mul_one, ← Nat.cast_sum] at hs₁ hs₂
  have low := (div_le_iff₀' hp').mpr hs₁
  have high := (le_div_iff₀' hp').mpr hs₂
  rw [add_div] at high
  obtain ⟨he₁,he₂⟩ := error_bound k (x := (d:ℝ)⁻¹)
    (by positivity) (by rw [← one_div]; exact one_div_le_one_div_of_le (by norm_num) hd')
  unfold error at he₁ he₂
  unfold total
  constructor <;> linarith only [he₁, he₂, low, high]

theorem rounds_pos (t : ℕ) : 0 < rounds t := Nat.succ_pos _

theorem scale_pos {t : ℕ} (ht : 0 < t) : 0 < scale t :=
  Nat.mul_pos (Nat.mul_pos (by decide) (rounds_pos t)) ht

private theorem truncation (t : ℕ) : 16*t ≤ 2^(4*rounds t) := by
  have h : 4 + (t.log2 + 1) ≤ 4*rounds t := by unfold rounds; omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left 16 (Nat.le_of_lt Nat.lt_log2_self)

private theorem cast_estimate (t : ℕ) :
    (estimate t : ℝ) = (numerator t : ℝ) / scale t := by
  rw [estimate, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_intCast,
    Int.cast_natCast, Rat.cast_natCast]

/-- Half the error budget is reserved for each source of error. -/
theorem estimate_spec {t : ℕ} (ht : 0 < t) :
    1 ≤ (estimate t : ℝ) ∧ (estimate t : ℝ) ≤ π ∧
    π - estimate t ≤ 1/(t:ℝ) := by
  have hk := rounds_pos t
  have hp := scale_pos ht
  have ha := total_bound hp (by decide : 2 ≤ 2) (rounds t)
  have hb := total_bound hp (by decide : 2 ≤ 3) (rounds t)
  norm_num only [Nat.cast_ofNat] at ha hb
  have h₁ : 1/(2:ℝ)^(4*rounds t) ≤ 1/(16*t) :=
    one_div_le_one_div_of_le (by positivity) (by exact_mod_cast truncation t)
  have h₂ : (rounds t:ℝ) / scale t = 1 / (16*t) := by
    rw [scale, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat]
    field_simp
  have he : (estimate t:ℝ) =
      4 * ((total (scale t) 2 (rounds t) : ℝ) / scale t +
        (total (scale t) 3 (rounds t) : ℝ) / scale t) := by
    rw [cast_estimate, numerator, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
      ← add_div, ← mul_div_assoc]
  have hu : π - estimate t ≤ 1/(t:ℝ) := by
    have hi : 1 / (t:ℝ) = 16 * (1 / (16*t)) := by field_simp
    linarith only [arctan_inv_2_add_arctan_inv_3, ha.2, hb.2, he, h₁, h₂, hi]
  have hsmall : 1/(t:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast ht)
  refine ⟨by linarith only [two_le_pi, hu, hsmall], ?_, hu⟩
  linarith only [arctan_inv_2_add_arctan_inv_3, ha.1, hb.1, he]

end

/-! ## Integer sizes throughout the calculation -/

theorem scale_bound (t : ℕ) : scale t ≤ 16*(t+2)*t :=
  Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log2_le_self _) _))

theorem numerator_bound {t : ℕ} (ht : 0 < t) : numerator t ≤ 4 * scale t := by
  have h := (estimate_spec ht).2.1.trans pi_le_four
  rw [cast_estimate, div_le_iff₀ (by exact_mod_cast scale_pos ht)] at h
  exact_mod_cast h

/-- Both inputs of each integer division, including all intermediate
powers, have polynomial magnitude in the requested reciprocal error. -/
theorem division_bounds {t i d : ℕ} (ht : 0 < t) (hi : i < rounds t)
    (hd : d ≤ 3) :
    scale t * weight d i ≤ 16*(t+2)*t * (4*(t+2)*9) ∧
    denominator d i ≤ (4*(t+2))^2 * (4*t)^8 := by
  have hlog := Nat.log2_le_self t
  have h₁ : 4*i+3 ≤ 4*rounds t := by omega
  have h₂ : 4*rounds t ≤ 4*(t+2) := by unfold rounds; omega
  have h₃ := h₁.trans h₂
  have hpow : d^(4*i+3) ≤ (4*t)^8 := by
    calc
      _ ≤ (2^2)^(4*rounds t) :=
        (Nat.pow_le_pow_left (by omega : d ≤ 2^2) _).trans
          (Nat.pow_le_pow_right (by decide) h₁)
      _ = (2^rounds t)^8 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
      _ ≤ (4*t)^8 := by
        apply Nat.pow_le_pow_left
        rw [rounds, Nat.pow_add]
        have := Nat.log2_self_le ht.ne'
        omega
  constructor
  · apply Nat.mul_le_mul (scale_bound t)
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul h₃ (Nat.pow_le_pow_left hd 2))
  · rw [denominator, sq]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) h₃) hpow

/-- Every prefix of either integer sum also fits in the fixed scale. -/
theorem total_le_scale {t k d : ℕ} (ht : 0 < t) (hk : k ≤ rounds t)
    (hd : d = 2 ∨ d = 3) :
    total (scale t) d k ≤ scale t := by
  have hn := numerator_bound ht
  unfold numerator at hn
  have h : total (scale t) d k ≤ total (scale t) d (rounds t) :=
    Finset.sum_le_sum_of_subset (Finset.range_mono hk)
  rcases hd with rfl | rfl <;> omega

theorem reduced_bounds {t : ℕ} (ht : 0 < t) :
    (estimate t).num.natAbs ≤ 4 * scale t ∧ (estimate t).den ≤ scale t := by
  have hs := scale_pos ht
  rw [estimate, Rat.num_mkRat, Rat.den_mkRat, if_neg hs.ne', if_neg hs.ne',
    Int.natAbs_ediv_of_nonneg (by positivity), Int.natAbs_natCast, Int.natAbs_natCast]
  exact ⟨(Nat.div_le_self _ _).trans (numerator_bound ht), Nat.div_le_self _ _⟩

end IPGeometry.PiBounds

namespace IPGeometry.Lift

/-- Rational lower approximation by two short integer sums. -/
def roundPi (N M : ℕ) : ℚ := PiBounds.estimate (M*N^2)

end IPGeometry.Lift
