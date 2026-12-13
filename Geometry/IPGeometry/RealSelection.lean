import IP.LatticeSearch
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Ring.Pow
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Real objective values and rational mask estimates in Appendix A.3

The executable selector compares only rational table entries. The true
objective and each local comparison may take arbitrary real values. We
sum the actual table lengths and prove the potential invariant through
J+1 moves, allowing any number of intervening saturation steps.
-/

open IP.LatticeSearch (Move moves table pick)
noncomputable section
namespace IPGeometry.RealSelection

variable {n m J i q : ℕ} {value : Move n → ℝ} {estimate : Move n → ℚ}
    {a : Move n} {v start : ℝ}

def D (J : ℕ) : ℝ := 10*((J : ℝ)+1)
def epsilon (J : ℕ) : ℝ := 1 / D J
def factor (J : ℕ) : ℝ := (1 - epsilon J) / (1 + epsilon J)

theorem D_eq (J : ℕ) : D J = (IP.LatticeSearch.denominator J : ℝ) := by
  simp [D, IP.LatticeSearch.denominator]

theorem D_pos (J : ℕ) : 0 < D J := by unfold D; positivity

theorem epsilon_pos (J : ℕ) : 0 < epsilon J := one_div_pos.mpr (D_pos J)

theorem epsilon_le (J : ℕ) : epsilon J ≤ 1/10 := by
  rw [epsilon, div_le_iff₀ (D_pos J), D]
  linarith [Nat.cast_nonneg (α := ℝ) J]

theorem factor_pos (J : ℕ) : 0 < factor J :=
  div_pos (by linarith [epsilon_le J]) (by linarith [epsilon_pos J])

theorem factor_eq (J : ℕ) : factor J = (D J - 1) / (D J + 1) := by
  have hd := D_pos J
  rw [factor, div_eq_div_iff (by linarith [epsilon_pos J]) (by linarith)]
  unfold epsilon
  field_simp

/-- Relative error is imposed just on the masks actually evaluated. -/
def Accurate (J : ℕ) (value : Move n → ℝ) (estimate : Move n → ℚ) : Prop :=
  ∀ a ∈ moves n, (1 - epsilon J) * value a ≤ (estimate a : ℝ) ∧
    (estimate a : ℝ) ≤ (1 + epsilon J) * value a

theorem accurate_iff_abs :
    Accurate J value estimate ↔
    ∀ a ∈ moves n, |(estimate a : ℝ) - value a| ≤ epsilon J * value a := by
  unfold Accurate
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  rw [abs_le]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

theorem accurate_iff_cleared :
    Accurate J value estimate ↔
    ∀ a ∈ moves n, (D J - 1)*value a ≤ D J*(estimate a : ℝ) ∧
      D J*(estimate a : ℝ) ≤ (D J + 1)*value a := by
  unfold Accurate epsilon
  refine forall_congr' fun a => forall_congr' fun _ => ?_
  have hd := D_pos J
  have hs : D J * (1 - 1 / D J) = D J - 1 := by field_simp
  have hp : D J * (1 + 1 / D J) = D J + 1 := by field_simp
  rw [← hs, ← hp, mul_assoc (D J), mul_assoc (D J) (1 + 1 / D J),
    mul_le_mul_iff_right₀ hd, mul_le_mul_iff_right₀ hd]

/-- Compute the best rational entry and compare its true value against
the true value of every admissible mask. -/
theorem pick_best (accurate : Accurate J value estimate) (picked : pick estimate = some a) :
    a ∈ moves n ∧ ∀ b ∈ moves n, factor J * value b ≤ value a := by
  obtain ⟨ha, best⟩ := IP.LatticeSearch.pick_best picked
  refine ⟨ha, fun b hb => ?_⟩
  have hb' : (estimate b : ℝ) ≤ (estimate a : ℝ) := by exact_mod_cast best b hb
  rw [factor, div_mul_eq_mul_div, div_le_iff₀ (by linarith [epsilon_pos J]), mul_comm (value a)]
  exact (accurate b hb).1.trans (hb'.trans (accurate a ha).2)

/-- The only objective comparison needed at a move is that some candidate
can retain the current value. -/
def CanRetain (v : ℝ) (value : Move n → ℝ) : Prop :=
  ∃ b ∈ moves n, v ≤ value b

theorem selected_value (retains : CanRetain v value)
    (accurate : Accurate J value estimate) (picked : pick estimate = some a) :
    factor J * v ≤ value a := by
  obtain ⟨b, hb, h⟩ := retains
  exact (mul_le_mul_of_nonneg_left h (factor_pos J).le).trans
    ((pick_best accurate picked).2 b hb)

/-- Existence of a retaining candidate already implies positive rank.
Thus the executable selector returns an admissible move. -/
theorem selection_exists (retains : CanRetain v value) (accurate : Accurate J value estimate) :
    ∃ a ∈ moves n, pick estimate = some a ∧ factor J * v ≤ value a := by
  have ⟨b, _, _⟩ := retains
  obtain ⟨a, ha⟩ := IP.LatticeSearch.pick_exists estimate
    ((Nat.zero_le b.pivot.val).trans_lt b.pivot.isLt)
  exact ⟨a, (pick_best accurate ha).1, ha, selected_value retains accurate ha⟩

/-- Apply the executable mask coverage theorem to a proper integer
hyperplane. The remaining local premise concerns the objective on any
candidate containing this section. -/
theorem section_retains {S : IP.Point n → Prop} {w : IP.Point n}
    (hne : ∃ j, w j ≠ 0) (normal : ∀ x, S x → IP.dot w x = 0)
    (localValue : ∀ b ∈ moves n, (∀ x, S x → ∃ y, b.embed y = x) → v ≤ value b) :
    CanRetain v value := by
  obtain ⟨b, hb, hs⟩ := IP.LatticeSearch.survives S w hne normal
  exact ⟨b, hb, localValue b hb hs⟩

theorem selected_section {S : IP.Point n → Prop} {w : IP.Point n}
    (hne : ∃ j, w j ≠ 0) (normal : ∀ x, S x → IP.dot w x = 0)
    (localValue : ∀ b ∈ moves n, (∀ x, S x → ∃ y, b.embed y = x) → v ≤ value b)
    (accurate : Accurate J value estimate) (picked : pick estimate = some a) :
    (D J - 1)*v ≤ (D J + 1)*value a := by
  have h := selected_value (section_retains hne normal localValue) accurate picked
  rw [factor_eq, div_mul_eq_mul_div, div_le_iff₀ (by linarith [D_pos J]),
    mul_comm (value a)] at h
  exact h

/-- Bernoulli's inequality yields a uniform numerical reserve even
after one extra comparison beyond the scheduled number of moves. -/
theorem factor_pow (hi : i ≤ J+1) : (4/5 : ℝ) ≤ factor J ^ i := by
  have hj : (i : ℝ) ≤ (J : ℝ)+1 := by exact_mod_cast hi
  have hs : (i : ℝ)*epsilon J ≤ 1/10 := by
    rw [epsilon, ← mul_div_assoc, mul_one, div_le_iff₀ (D_pos J), D]
    linarith
  have hstep : 1 - 2*epsilon J ≤ factor J := by
    rw [factor, le_div_iff₀ (by linarith [epsilon_pos J])]
    nlinarith [sq_nonneg (epsilon J)]
  have hw := mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg (α := ℝ) i)
  apply le_trans _ (one_add_mul_sub_le_pow (a := factor J) (by linarith [factor_pos J]) i)
  linarith

theorem factor_half (J : ℕ) : (1/2 : ℝ) < factor J ^ (J+1) :=
  lt_of_lt_of_le (by norm_num) (factor_pow le_rfl)

/-- The local comparison is needed only while the current value is above
half the initial value, as in the proof by contradiction in Appendix A.3.
No lower bound on any intermediate value is supplied. -/
inductive History (m J : ℕ) (start : ℝ) : ℕ → ℕ → ℝ → Prop where
  | initial : History m J start 0 0 start
  | change {n i q : ℕ} {v : ℝ} {value : Move n → ℝ} {estimate : Move n → ℚ} {a : Move n}
      (prev : History m J start i q v) (rank : n ≤ m)
      (retains : start/2 < v → CanRetain v value)
      (accurate : Accurate J value estimate) (picked : pick estimate = some a) :
      History m J start (i+1) (q + (table estimate).length) (value a)
  | saturate {i q : ℕ} {u v : ℝ} (prev : History m J start i q v)
      (mono : start/2 < v → v ≤ u) : History m J start i q u

private theorem above_half (hv : 0 < start) (hi : i ≤ J+1)
    (hp : factor J ^ i * start ≤ v) : start/2 < v := by
  have h := (mul_le_mul_of_nonneg_right (factor_pow hi) hv.le).trans hp
  linarith

theorem History.power (h : History m J start i q v) (hv : 0 < start) (hi : i ≤ J+1) :
    q ≤ (2^m-1)*i ∧ factor J ^ i * start ≤ v := by
  induction h with
  | initial => simp
  | @change n i q v value estimate a _ rank retains accurate picked ih =>
    have hi' : i ≤ J+1 := by omega
    obtain ⟨hq, hp⟩ := ih hi'
    have hs := selected_value (retains (above_half hv hi' hp)) accurate picked
    constructor
    · have := IP.LatticeSearch.move_count n
      have := Nat.pow_le_pow_right (by decide : 0 < 2) rank
      rw [table, List.length_map, Nat.mul_succ]
      omega
    · rw [pow_succ', mul_assoc]
      exact (mul_le_mul_of_nonneg_left hp (factor_pos J).le).trans hs
  | saturate _ mono ih =>
    obtain ⟨hq, hp⟩ := ih hi
    exact ⟨hq, hp.trans (mono (above_half hv hi hp))⟩

theorem search_bound (h : History m J start i q v) (hv : 0 < start) (hi : i ≤ J+1) :
    q ≤ (2^m-1)*i ∧ (4/5 : ℝ)*start ≤ v ∧ start/2 < v := by
  obtain ⟨hq, hp⟩ := h.power hv hi
  exact ⟨hq, (mul_le_mul_of_nonneg_right (factor_pow hi) hv.le).trans hp,
    above_half hv hi hp⟩

theorem scheduled_search {threshold L : ℕ}
    (s : IP.LatticeSearch.Schedule threshold m i) (hb : threshold ≤ 4^L)
    (h : History m (m*(2+L)) start i q v) (hv : 0 < start) :
    q ≤ (2^m-1)*(m*(2+L)) ∧ (4/5 : ℝ)*start ≤ v ∧ start/2 < v := by
  have hi : i ≤ m*(2+L) := (IP.LatticeSearch.schedule_bound s hb).trans
    (Nat.mul_le_mul_left m (by omega))
  obtain ⟨hq, hp⟩ := search_bound h hv (Nat.le_succ_of_le hi)
  exact ⟨hq.trans (Nat.mul_le_mul_left _ hi), hp⟩

end IPGeometry.RealSelection
