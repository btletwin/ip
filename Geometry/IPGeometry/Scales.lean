import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-!
# Scalar estimates for the Gaussian fiber schedule

Sections 2.2 and 3.1 of the Gaussian fiber draft use two sums, one for
covering and the other for the lattice potential. We bound both uniformly
in the stopping index J. The final estimates convert changes in real
potential to integer progress in units of order (J+1)^(-8).
-/

noncomputable section

namespace IPGeometry.Scales

open Real Finset

/-- An integer choice of growth factor for any lattice search constant C. -/
def ratio (C : ℝ) : ℝ := 128 + 2 * (⌈C⌉₊ : ℝ)

theorem ratio_spec (C : ℝ) : 128 ≤ ratio C ∧ 2*C < ratio C := by
  have := Nat.le_ceil C
  unfold ratio
  constructor
  · have : 0 ≤ (⌈C⌉₊ : ℝ) := by positivity
    linarith
  · linarith

def b (R : ℝ) (j : ℕ) : ℝ := 4096 * R^j

def delta (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)^4

theorem delta_pos (j : ℕ) : 0 < delta j := by unfold delta; positivity

theorem delta_anti : Antitone delta := by
  intro i j h
  unfold delta
  gcongr

theorem delta_le_one (j : ℕ) : delta j ≤ 1 := by
  have := delta_anti (Nat.zero_le j)
  simpa [delta] using this

/-- Index i represents j = i+1 in the covering sum (2.3). -/
def coverTerm (R : ℝ) (i : ℕ) : ℝ :=
  14 / (b R i * delta (i+1) ^ (3/2 : ℝ))

private theorem delta_power (i : ℕ) :
    delta (i+1) ^ (3/2 : ℝ) = 1 / ((i : ℝ)+2)^6 := by
  have hx : 0 ≤ (i : ℝ) + 2 := by positivity
  have he : (((i+1 : ℕ) : ℝ) + 1) = (i : ℝ)+2 := by push_cast; ring
  rw [delta, he, one_div, Real.inv_rpow (by positivity),
    ← Real.rpow_natCast_mul hx, show (↑(4 : ℕ) : ℝ) * (3/2) = ↑(6 : ℕ) by norm_num,
    Real.rpow_natCast, one_div]

private theorem index_le_pow (i : ℕ) : (i : ℝ) + 2 ≤ 2^(i+1) := by
  induction i with
  | zero => norm_num
  | succ i ih =>
    rw [pow_succ _ (i+1), Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) i]

variable {R C c : ℝ}

private theorem coverTerm_nonneg (hR : 128 ≤ R) (i : ℕ) : 0 ≤ coverTerm R i := by
  have : 0 < R := by linarith
  rw [coverTerm, delta_power, b]
  positivity

theorem coverTerm_le (hR : 128 ≤ R) (i : ℕ) :
    coverTerm R i ≤ 7/32 * (1/2 : ℝ)^i := by
  have : 0 < R := by linarith
  rw [coverTerm, delta_power, b]
  calc
    14 / (4096*R^i * (1 / ((i : ℝ)+2)^6))
        = 14 * ((i : ℝ)+2)^6 / (4096 * R^i) := by field_simp
    _ ≤ 14 * ((2:ℝ)^(i+1))^6 / (4096 * 128^i) := by
      have := index_le_pow i
      gcongr
    _ = 7/32 * (1/2 : ℝ)^i := by
      rw [pow_succ (2:ℝ) i, mul_pow, ← pow_mul, Nat.mul_comm i 6, pow_mul, one_div_pow,
        show (128:ℝ) = 2^6*2 by norm_num, mul_pow]
      field_simp
      ring

theorem covering_series (hR : 128 ≤ R) :
    Summable (coverTerm R) ∧ (∑' i, coverTerm R i) ≤ 7/16 := by
  have hg := (hasSum_geometric_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
    (by norm_num)).mul_left (7/32)
  have hs := Summable.of_nonneg_of_le (coverTerm_nonneg hR) (coverTerm_le hR) hg.summable
  refine ⟨hs, (hs.tsum_le_tsum (coverTerm_le hR) hg.summable).trans ?_⟩
  rw [hg.tsum_eq]
  norm_num

/-- The finite sum in every covering test has slack 1/16. -/
theorem covering_sum (hR : 128 ≤ R) (J : ℕ) :
    ∑ i ∈ range J, coverTerm R i ≤ 1/2 := by
  obtain ⟨hs, ht⟩ := covering_series hR
  exact (hs.sum_le_tsum _ (fun i _ => coverTerm_nonneg hR i)).trans
    (ht.trans (by norm_num))

/-- A dimension-free coefficient for the lattice potential. -/
def coefficient (C R : ℝ) := log (8192 * C) + log R

def charge (C R : ℝ) (i : ℕ) :=
  delta (i+1) * log (2*C*b R (i+1))

private theorem log_b (hC : 1 ≤ C) (hR : 128 ≤ R) (j : ℕ) :
    log (2*C*b R j) = log (8192*C) + (j:ℝ) * log R := by
  have : 0 < C := by linarith
  have : 0 < R := by linarith
  rw [show 2*C*b R j = 8192*C*R^j by unfold b; ring, log_mul (by positivity)
    (by positivity), log_pow]

theorem coefficient_nonneg (hC : 1 ≤ C) (hR : 128 ≤ R) :
    0 ≤ coefficient C R :=
  add_nonneg (log_nonneg (by linarith)) (log_nonneg (by linarith))

private theorem charge_nonneg (hC : 1 ≤ C) (hR : 128 ≤ R) (i : ℕ) :
    0 ≤ charge C R i := by
  rw [charge, log_b hC hR]
  exact mul_nonneg (delta_pos _).le (add_nonneg (log_nonneg (by linarith))
    (mul_nonneg (by positivity) (log_nonneg (by linarith))))

private theorem telescope {a x : ℝ} (ha : 0 ≤ a) (hx : 1 ≤ x) :
    1 / (x+1)^4 * (x*a) ≤ a / x - a / (x+1) := by
  have hp : 0 < x := by linarith
  have he : x^2 ≤ (x+1)^3 := calc
    _ ≤ (x+1)^2 := by gcongr; linarith
    _ ≤ _ := pow_le_pow_right₀ (by linarith) (by decide)
  rw [show a / x - a / (x+1) = a / (x*(x+1)) by field_simp; ring]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right he ha]

theorem charge_le (hC : 1 ≤ C) (hR : 128 ≤ R) (i : ℕ) :
    charge C R i ≤ coefficient C R / ((i:ℝ)+1) - coefficient C R / ((i:ℝ)+1+1) := by
  rw [charge, log_b hC hR, delta, Nat.cast_succ]
  apply le_trans _ (telescope (coefficient_nonneg hC hR) (by simp))
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  unfold coefficient
  have h := mul_nonneg (Nat.cast_nonneg (α := ℝ) i)
    (log_nonneg (show 1 ≤ 8192*C by linarith))
  linarith

theorem charge_sum (hC : 1 ≤ C) (hR : 128 ≤ R) (J : ℕ) :
    ∑ i ∈ range J, charge C R i ≤ coefficient C R := by
  let f (i : ℕ) := coefficient C R / ((i:ℝ)+1)
  calc
    _ ≤ ∑ i ∈ range J, (f i - f (i+1)) := by
      apply Finset.sum_le_sum
      intro i _
      simpa only [f, Nat.cast_succ] using charge_le hC hR i
    _ = f 0 - f J := Finset.sum_range_sub' _ _
    _ ≤ _ := by
      have hf : 0 ≤ f J := div_nonneg (coefficient_nonneg hC hR) (by positivity)
      have h₀ : f 0 = coefficient C R := by simp [f]
      linarith

theorem charge_series (hC : 1 ≤ C) (hR : 128 ≤ R) :
    Summable (charge C R) ∧ (∑' i, charge C R i) ≤ coefficient C R := by
  have hs := summable_of_sum_range_le (charge_nonneg hC hR) (charge_sum hC hR)
  exact ⟨hs, hs.tsum_le_of_sum_range_le (charge_sum hC hR)⟩

/-- The weighted cost of a rank-d change is bounded linearly in d. -/
theorem rank_charge (hC : 1 ≤ C) (hR : 128 ≤ R) (d J : ℕ) :
    ∑ i ∈ range J, delta (i+1) * (d * log (2*C*b R (i+1))) ≤ d * coefficient C R := by
  apply le_trans _ (mul_le_mul_of_nonneg_left (charge_sum hC hR J) (Nat.cast_nonneg d))
  rw [Finset.mul_sum]
  exact le_of_eq (Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _)

/-- Logarithmic stretch for the rational factor 1+c δ_J. -/
def step (c : ℝ) (J : ℕ) := log (1 + c * delta J)

theorem step_bounds (hc : 0 < c) (hc' : c ≤ 1) (J : ℕ) :
    c/2 * delta J ≤ step c J ∧ step c J ≤ c * delta J := by
  have ht := mul_pos hc (delta_pos J)
  have ht' := mul_le_one₀ hc' (delta_pos J).le (delta_le_one J)
  have hp : 0 < 1 + c * delta J := by linarith
  unfold step
  constructor
  · apply le_trans _ (one_sub_inv_le_log_of_pos hp)
    have he := mul_nonneg ht.le (sub_nonneg.mpr ht')
    field_simp
    nlinarith
  · linarith [log_le_sub_one_of_pos hp]

/-- A quadratic remainder in log-growth can be absorbed into the
linear potential gain with a coefficient independent of J. -/
theorem quadratic_cost (hc : 0 < c) (hc' : c ≤ 1) {j J : ℕ} (hj : j ≤ J)
    {K : ℝ} (hK : 0 ≤ K) :
    2 * step c J * delta j + K * (step c J)^2 ≤
      (2 + K*c) * step c J * delta j := by
  have hs := step_bounds hc hc' J
  have hs₀ : 0 ≤ step c J :=
    (mul_nonneg (by positivity) (delta_pos J).le).trans hs.1
  have hs₁ := hs.2.trans (mul_le_mul_of_nonneg_left (delta_anti hj) hc.le)
  nlinarith [mul_le_mul_of_nonneg_left hs₁ (mul_nonneg hK hs₀)]

theorem step_gain (hc : 0 < c) (hc' : c ≤ 1) {j J : ℕ} (hj : j ≤ J) :
    c / (2 * ((J:ℝ)+1)^8) ≤ step c J * delta j := by
  have h := (step_bounds hc hc' J).1
  calc
    _ = c / 2 * delta J * delta J := by unfold delta; field_simp
    _ ≤ step c J * delta j :=
      mul_le_mul h (delta_anti hj) (delta_pos J).le
        ((mul_nonneg (by positivity) (delta_pos J).le).trans h)

/-- Number of ticks per unit of real lattice potential. -/
def rate (c : ℝ) (J : ℕ) : ℝ := 2 / c * ((J : ℝ)+1)^8

def ticks (c : ℝ) (J : ℕ) (A : ℝ) : ℕ := ⌊A * rate c J⌋₊

def tickCost (C R c : ℝ) : ℕ := ⌈coefficient C R * (2/c)⌉₊

private theorem rate_pos (hc : 0 < c) (J : ℕ) : 0 < rate c J := by
  unfold rate
  positivity

theorem ticks_gain (hc : 0 < c) (hc' : c ≤ 1) {j J : ℕ} (hj : j ≤ J)
    {A A' : ℝ} (hA : 0 ≤ A) (h : A + step c J * delta j ≤ A') :
    ticks c J A < ticks c J A' := by
  have hr := rate_pos hc J
  have he : c / (2 * ((J:ℝ)+1)^8) * rate c J = 1 := by
    unfold rate
    field_simp
  have h₁ := mul_le_mul_of_nonneg_right (step_gain hc hc' hj) hr.le
  have h₂ := mul_le_mul_of_nonneg_right h hr.le
  unfold ticks
  rw [← Nat.succ_le_iff, Nat.succ_eq_add_one, ← Nat.floor_add_one (mul_nonneg hA hr.le)]
  apply Nat.floor_mono
  linarith

/-- Exposing d dimensions can spend at most d times a fixed constant
times (J+1)^8 ticks, including the effects of rounding to integers. -/
theorem ticks_loss (hc : 0 < c) (d J : ℕ) {A A' : ℝ} (hA' : 0 ≤ A')
    (h : A ≤ A' + d * coefficient C R) :
    ticks c J A ≤ ticks c J A' + d * tickCost C R c * (J+1)^8 := by
  have hr := rate_pos hc J
  have hceil : coefficient C R * (2/c) ≤ (tickCost C R c : ℝ) :=
    Nat.le_ceil _
  unfold ticks
  rw [← Nat.floor_add_natCast (mul_nonneg hA' hr.le)]
  apply Nat.floor_mono
  apply le_trans (mul_le_mul_of_nonneg_right h hr.le)
  rw [add_mul]
  apply add_le_add_left
  push_cast
  rw [show (d:ℝ) * coefficient C R * rate c J =
      (d:ℝ) * (coefficient C R * (2/c)) * ((J:ℝ)+1)^8 by unfold rate; ring]
  gcongr

theorem ticks_bound (hc : 0 < c) (n J : ℕ) {A : ℝ} (h : A ≤ n * coefficient C R) :
    ticks c J A ≤ n * tickCost C R c * (J+1)^8 := by
  have ht := ticks_loss hc n J (A := A) (A' := 0) (C := C) (R := R)
    le_rfl (by simpa using h)
  simpa [ticks] using ht

end IPGeometry.Scales
