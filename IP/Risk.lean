import IP.Basic

/-!
# First-failure accounting

Finite trees carry absolute rational probability masses. A call records
all outcomes whose first failure occurs there. Only histories with no
failure proceed to later calls. A split can have an entirely different
continuation and distribution on either side. No independence is needed.

The work model counts one unit at a deterministic step or randomized
call. Further deterministic steps can account for the cost of a call.
A split only partitions the histories. The estimates concern the finite
model and do not certify the accuracy of a geometric subroutine.
-/

namespace IP.Risk

/-- A call's first argument is the mass lost at that call. -/
inductive Tree where
  | done (mass : Rat)
  | step (next : Tree)
  | call (lost : Rat) (next : Tree)
  | split (left right : Tree)

namespace Tree

def mass : Tree → Rat
  | .done p => p
  | .step t => t.mass
  | .call f t => f + t.mass
  | .split l r => l.mass + r.mass

def firstFailure : Tree → Rat
  | .done _ => 0
  | .step t => t.firstFailure
  | .call f t => f + t.firstFailure
  | .split l r => l.firstFailure + r.firstFailure

def calls : Tree → Nat
  | .done _ => 0
  | .step t => t.calls
  | .call _ t => t.calls + 1
  | .split l r => max l.calls r.calls

def work : Tree → Nat
  | .done _ => 0
  | .step t => t.work + 1
  | .call _ t => t.work + 1
  | .split l r => max l.work r.work

/-- Reaching an unfinished step without budget loses the entire mass
still at that history. -/
def capped : Tree → Nat → Rat
  | .done _, _ => 0
  | .step t, 0 => t.mass
  | .step t, n+1 => t.capped n
  | .call f t, 0 => f + t.mass
  | .call f t, n+1 => f + t.capped n
  | .split l r, n => l.capped n + r.capped n

theorem calls_le_work (t : Tree) : t.calls ≤ t.work := by
  induction t with
  | done => exact Nat.le_refl _
  | step _ ih => exact Nat.le_succ_of_le ih
  | call _ _ ih => exact Nat.succ_le_succ ih
  | split _ _ ih₁ ih₂ =>
    exact Nat.max_le.mpr ⟨Nat.le_trans ih₁ (Nat.le_max_left _ _),
      Nat.le_trans ih₂ (Nat.le_max_right _ _)⟩

theorem cap_exact (t : Tree) {cap : Nat} (h : t.work ≤ cap) :
    t.capped cap = t.firstFailure := by
  induction t generalizing cap with
  | done => rfl
  | step t ih =>
    cases cap with
    | zero => simp [work] at h
    | succ n => exact ih (Nat.le_of_succ_le_succ h)
  | call f t ih =>
    cases cap with
    | zero => simp [work] at h
    | succ n => rw [capped, ih (Nat.le_of_succ_le_succ h), firstFailure]
  | split l r ih₁ ih₂ =>
    rw [capped, ih₁ (Nat.max_le.mp h).1, ih₂ (Nat.max_le.mp h).2, firstFailure]

end Tree

/-- The index counts completed calls. At the next call the permitted
first-failure fraction is ε(i+1), relative to that history's mass.
Cross multiplication also makes sense on zero-mass histories. -/
inductive Controlled (ε : Nat → Rat) : Nat → Tree → Prop where
  | done {i : Nat} {p : Rat} (nonneg : 0 ≤ p) : Controlled ε i (.done p)
  | step {i : Nat} {t : Tree} (tail : Controlled ε i t) : Controlled ε i (.step t)
  | call {i : Nat} {t : Tree} {f : Rat} (nonneg : 0 ≤ f)
      (localBound : f ≤ (f + t.mass) * ε (i+1)) (tail : Controlled ε (i+1) t) :
      Controlled ε i (.call f t)
  | split {i : Nat} {l r : Tree} (a : Controlled ε i l) (b : Controlled ε i r) :
      Controlled ε i (.split l r)

variable {ε : Nat → Rat} {t : Tree} {i N cap : Nat} {δ : Rat}

theorem Controlled.valid (h : Controlled ε i t) :
    0 ≤ t.firstFailure ∧ t.firstFailure ≤ t.mass := by
  induction h with
  | done hp => exact ⟨Rat.le_refl, hp⟩
  | step _ ih => exact ih
  | call hf _ _ ih =>
    exact ⟨Rat.add_nonneg hf ih.1, Rat.add_le_add_left.mpr ih.2⟩
  | split _ _ ih₁ ih₂ =>
    simp only [Tree.firstFailure, Tree.mass]
    grind

/-- Finite sum ε(i+1) + ... + ε(i+n). -/
def spend (ε : Nat → Rat) (i : Nat) : Nat → Rat
  | 0 => 0
  | n+1 => ε (i+1) + spend ε (i+1) n

private theorem spend_nonneg (pos : ∀ j, 0 < j → 0 ≤ ε j) (i n : Nat) :
    0 ≤ spend ε i n := by
  induction n generalizing i with
  | zero => exact Rat.le_refl
  | succ n ih => exact Rat.add_nonneg (pos _ (Nat.succ_pos _)) (ih _)

/-- The bound is uniform over all continuations of the current history. -/
theorem first_failure_bound (h : Controlled ε i t) (pos : ∀ j, 0 < j → 0 ≤ ε j)
    (hn : t.calls ≤ N) : t.firstFailure ≤ t.mass * spend ε i N := by
  induction h generalizing N with
  | done hp => exact Rat.mul_nonneg hp (spend_nonneg pos _ _)
  | step _ ih => exact ih hn
  | @call i t f hf localBound tail ih =>
    cases N with
    | zero => simp [Tree.calls] at hn
    | succ n =>
      have h₁ := ih (Nat.le_of_succ_le_succ hn)
      have h₂ := Rat.mul_nonneg hf (spend_nonneg pos (i+1) n)
      simp only [Tree.firstFailure, Tree.mass, spend, Rat.mul_add]
      rw [Rat.add_mul f t.mass (spend _ _ _)]
      grind
  | split _ _ ih₁ ih₂ =>
    have h₁ := ih₁ (Nat.max_le.mp hn).1
    have h₂ := ih₂ (Nat.max_le.mp hn).2
    simp only [Tree.firstFailure, Tree.mass, Rat.add_mul]
    grind

private theorem div_nonneg {x y : Rat} (hx : 0 ≤ x) (hy : 0 < y) : 0 ≤ x / y := by
  rw [← Rat.not_lt, Rat.div_lt_iff hy, Rat.zero_mul, Rat.not_lt]
  exact hx

/-- Gaussian allocation for a fixed upper bound N on the number of calls. -/
def fixed (δ : Rat) (N : Nat) (_i : Nat) : Rat := δ / N

theorem fixed_spend (δ : Rat) (hN : 0 < N) : spend (fixed δ N) 0 N = δ := by
  have eq (n i : Nat) : spend (fixed δ N) i n = δ / N * n := by
    induction n generalizing i with
    | zero => simp [spend]
    | succ n ih =>
      rw [spend, ih, Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      unfold fixed
      grind
  rw [eq, Rat.div_mul_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hN))]

/-- Nested projection allocation, numbered from call one. -/
def adaptive (δ : Rat) (j : Nat) : Rat := δ / ((2*j^2 : Nat) : Rat)

private theorem adaptive_step (hδ : 0 ≤ δ) (hj : 0 < i) :
    adaptive δ i ≤ δ / i - δ / ((i+1 : Nat) : Rat) := by
  have hp : 0 < i * (i+1) := Nat.mul_pos hj (Nat.succ_pos _)
  have hq : 0 < 2 * i^2 := Nat.mul_pos (by decide) (Nat.pow_pos hj)
  have hden : i * (i+1) ≤ 2*i^2 := by
    have := Nat.mul_le_mul_left i (show i+1 ≤ 2*i by omega)
    rw [Nat.pow_two]
    grind
  have frac : δ / ((i * (i+1) : Nat) : Rat) = δ / i - δ / ((i+1 : Nat) : Rat) := by
    have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hj))
    have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr (Nat.succ_pos i)))
    simp only [Rat.natCast_mul, Rat.natCast_add, Rat.div_def, Rat.inv_mul_rev] at *
    grind
  rw [← frac, adaptive, ← Rat.not_lt, Rat.lt_div_iff (Rat.natCast_pos.mpr hq)]
  have muldiv (x y z : Rat) : x/y*z = x*z/y := by simp only [Rat.div_def]; grind
  rw [muldiv, Rat.div_lt_iff (Rat.natCast_pos.mpr hp), Rat.not_lt]
  exact Rat.mul_le_mul_of_nonneg_left (Rat.natCast_le_natCast.mpr hden) hδ

/-- The telescoping series has remainder δ/(i+n+1), which bounds the
unused budget from below for the inverse-square allocation. -/
theorem adaptive_spend (hδ : 0 ≤ δ) (i n : Nat) :
    spend (adaptive δ) i n ≤ δ / ((i+1 : Nat) : Rat) - δ / ((i+n+1 : Nat) : Rat) := by
  induction n generalizing i with
  | zero => simp only [spend, Nat.add_zero]; grind
  | succ n ih =>
    have h₁ := adaptive_step hδ (Nat.succ_pos i)
    have h₂ := ih (i+1)
    rw [show i+1+n+1 = i+(n+1)+1 by omega] at h₂
    rw [spend]
    grind

private theorem capped_bound (h : Controlled ε 0 t) (hm : t.mass = 1)
    (pos : ∀ j, 0 < j → 0 ≤ ε j) (hc : t.work ≤ cap) (hn : t.calls ≤ N) :
    t.capped cap ≤ spend ε 0 N := by
  rw [t.cap_exact hc]
  have hb := first_failure_bound h pos hn
  rw [hm, Rat.one_mul] at hb
  exact hb

theorem gaussian_risk (hδ : 0 ≤ δ) (hN : 0 < N)
    (h : Controlled (fixed δ N) 0 t) (hm : t.mass = 1)
    (hc : t.work ≤ cap) (hn : t.calls ≤ N) : t.capped cap ≤ δ := by
  rw [← fixed_spend δ hN]
  exact capped_bound h hm (fun _ _ => div_nonneg hδ (Rat.natCast_pos.mpr hN)) hc hn

theorem nested_risk (hδ : 0 ≤ δ)
    (h : Controlled (adaptive δ) 0 t) (hm : t.mass = 1)
    (hc : t.work ≤ cap) : t.capped cap ≤ δ := by
  have pos (j : Nat) (hj : 0 < j) : 0 ≤ adaptive δ j :=
    div_nonneg hδ (Rat.natCast_pos.mpr (Nat.mul_pos (by decide) (Nat.pow_pos hj)))
  apply Rat.le_trans (capped_bound h hm pos hc (Nat.le_refl t.calls))
  apply Rat.le_trans (adaptive_spend hδ 0 t.calls)
  have h₁ := div_nonneg hδ (Rat.natCast_pos.mpr (Nat.succ_pos t.calls))
  rw [Nat.zero_add, show ((1 : Nat) : Rat) = 1 from rfl, Nat.zero_add]
  have he := Rat.div_mul_cancel (a := δ) (b := 1) (by decide)
  rw [Rat.mul_one] at he
  rw [he]
  grind

/-! ## Precision for dyadic error requests -/

def dyadic (k : Nat) : Rat := 1 / ((2^k : Nat) : Rat)

/-- The reduced rational has numerator one. Its denominator is at most
2^w, hence the binary representation needs at most w+1 bits. -/
def Precision (q : Rat) (w : Nat) : Prop :=
  0 < q ∧ q.num = 1 ∧ q.den ≤ 2^w ∧ q.den.log2 + 1 ≤ w + 1

private theorem unit_precision {d w : Nat} (hd : 0 < d) (hu : d ≤ 2^w) :
    Precision (1 / (d : Rat)) w := by
  have hq : ((1:Rat)/d).num = 1 ∧ ((1:Rat)/d).den = d := by
    change ((↑(1:Int):Rat)/d).num = 1 ∧ ((↑(1:Int):Rat)/d).den = d
    rw [← Rat.mkRat_eq_div, Rat.num_mkRat, Rat.den_mkRat]
    simp [Nat.ne_of_gt hd]
  refine ⟨?_, hq.1, by rw [hq.2]; exact hu, ?_⟩
  · rw [Rat.lt_div_iff (Rat.natCast_pos.mpr hd), Rat.zero_mul]
    decide
  · rw [hq.2]
    apply Nat.succ_le_succ
    apply Nat.le_of_lt_succ
    rw [Nat.log2_lt (Nat.ne_of_gt hd), Nat.pow_succ]
    omega

private theorem accuracy {d w : Nat} (k : Nat) (hd : 0 < d) (hu : d ≤ 2^w) :
    Precision (dyadic k / (d : Rat)) (k+w) := by
  have eq : dyadic k / d = 1 / ((2^k*d : Nat) : Rat) := by
    simp only [dyadic, Rat.natCast_mul, Rat.div_def, Rat.inv_mul_rev]
    grind
  rw [eq]
  apply unit_precision (Nat.mul_pos (Nat.pow_pos (by decide)) hd)
  rw [Nat.pow_add]
  exact Nat.mul_le_mul_left _ hu

theorem gaussian_precision (k : Nat) {w : Nat} (hN : 0 < N) (hn : N ≤ 2^w) (i : Nat) :
    Precision (fixed (dyadic k) N i) (k+w) := accuracy k hN hn

theorem nested_precision (k : Nat) {w : Nat} (hn : N ≤ 2^w) (hi : 0 < i) (hle : i ≤ N) :
    Precision (adaptive (dyadic k) i) (k+(2*w+1)) := by
  apply accuracy k (Nat.mul_pos (by decide) (Nat.pow_pos hi))
  rw [Nat.pow_succ 2 (2*w), Nat.mul_comm 2 w, Nat.pow_mul, Nat.mul_comm 2 (i^2)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_trans hle hn) _)

end IP.Risk
