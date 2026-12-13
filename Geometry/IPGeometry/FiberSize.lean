import IP.Recovery
import IP.IntegralFiber
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Binary width of the unimodular fiber radius

The implemented radius multiplies by 1+|q| at each Euclidean division.
For nonnegative arguments the squares of successive sums telescope. Two
initial divisions suffice to reach nonnegative arguments for arbitrary
signs. These bounds concern one normalization of an input row.
-/

namespace IP.IntegralFiber

private theorem nat_factor (a b : ℕ) (hp : 0 < a+b) :
    radiusFactor a b ≤ (a+b)^2 := by
  by_cases hb : b = 0
  · subst b
    rw [Nat.cast_zero, radiusFactor_zero]
    simpa using (Nat.one_le_pow 2 a (by omega : 0 < a))
  have hp' : 0 < b + a % b := by omega
  rw [radiusFactor_step _ _ (by exact_mod_cast hb), ← Int.natCast_ediv, ← Int.natCast_emod,
    Int.natAbs_natCast]
  have hrem := Nat.mod_lt a (Nat.pos_of_ne_zero hb)
  have h₁ := Nat.mul_le_mul_left (1 + a/b) (nat_factor b (a%b) hp')
  refine h₁.trans ?_
  conv_rhs => rw [← Nat.div_add_mod a b]
  have h₂ := Nat.mul_le_mul_right (a/b) (Nat.pow_le_pow_left hrem.le 2)
  nlinarith only [h₂, Nat.zero_le ((a/b)^2 * b^2)]
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero hb)

/-- A uniform fourth-degree bound on the entire radius multiplier for a
signed pair. The power is independent of the length of its quotient list. -/
theorem radiusFactor_le (a b : ℤ) {H : ℕ} (ha : a.natAbs ≤ H) (hb : b.natAbs ≤ H) :
    radiusFactor a b ≤ (2*(H+1))^4 := by
  by_cases bz : b = 0
  · subst b
    rw [radiusFactor_zero]
    exact Nat.one_le_pow _ _ (by omega)
  let r := a % b
  have rpos : 0 ≤ r := Int.emod_nonneg a bz
  have rbound : r.natAbs ≤ H := by have := Int.emod_lt a bz; dsimp [r]; omega
  have hq : 1+(a/b).natAbs ≤ H+1 := by have := Int.natAbs_ediv_le_natAbs a b; omega
  rw [radiusFactor_step _ _ bz]
  change (1+(a/b).natAbs) * radiusFactor b r ≤ _
  by_cases rz : r = 0
  · rw [rz, radiusFactor_zero, mul_one]
    nlinarith only [hq, Nat.zero_le H, Nat.zero_le (H^2), Nat.zero_le (H^3), Nat.zero_le (H^4)]
  have spos := Int.emod_nonneg b rz
  have sbound : (b%r).natAbs ≤ H := by have := Int.emod_lt b rz; omega
  have hq' : 1+(b/r).natAbs ≤ H+1 := by have := Int.natAbs_ediv_le_natAbs b r; omega
  have hr := nat_factor r.toNat (b%r).toNat (by omega)
  rw [Int.toNat_of_nonneg rpos, Int.toNat_of_nonneg spos] at hr
  have hsum : r.toNat + (b%r).toNat ≤ 2*(H+1) := by omega
  rw [radiusFactor_step b r rz]
  calc
    _ ≤ (2*(H+1)) * ((2*(H+1)) * (2*(H+1))^2) := by
      exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
        (hr.trans (Nat.pow_le_pow_left hsum _)))
    _ = _ := by ring

theorem normalize_radius_le {n H : ℕ} (a : Point (n+1)) (ha : InBox H a) (B : ℕ) :
    (normalize a).radius B ≤ (2*(H+1))^(4*n) * B := by
  induction n with
  | zero => simp [radius_one]
  | succ n ih =>
    let v : Point (n+1) := fun i => a i.succ
    have hv : InBox H v := fun i => ha i.succ
    have h₀ : B ≤ (2*(H+1))^(4*n)*B := Nat.le_mul_of_pos_left _ (by positivity)
    have hprev := max_le h₀ (ih v hv)
    have hpair := radiusFactor_le _ _ (ha 0) (generator_le v hv)
    rw [radius_succ]
    change max (max B ((normalize v).radius B))
      (radiusFactor (a 0) (normalize v).generator * max B ((normalize v).radius B)) ≤ _
    rw [show 4*(n+1) = 4+4*n by omega, pow_add, mul_assoc]
    exact max_le (hprev.trans (Nat.le_mul_of_pos_left _ (by positivity)))
      (Nat.mul_le_mul hpair hprev)

/-- Binary width of the actual radius handed to the child, in terms of
the parent radius and a common bit bound on the coefficients. -/
theorem normalize_radius_bits {n k : ℕ} (a : Point (n+1)) (B : ℕ)
    (ha : ∀ i, (a i).natAbs < 2^k) :
    BitSize.bits ((normalize a).radius B) ≤ BitSize.bits B + 4*n*(k+1) := by
  let H := 2^k-1
  have hh : H+1 = 2^k := Nat.sub_add_cancel (Nat.one_le_two_pow)
  have hg := normalize_radius_le a (H := H) (fun i => by have := ha i; dsimp [H]; omega) B
  rw [hh, show 2*(2^k) = 2^(k+1) by ring, ← pow_mul] at hg
  rcases eq_or_ne ((normalize a).radius B) 0 with hz | hn
  · rw [hz]
    unfold BitSize.bits
    simp only [Nat.log2_zero]
    omega
  have h : (normalize a).radius B < 2^(BitSize.bits B + 4*n*(k+1)) := by
    rw [pow_add, mul_comm (2^BitSize.bits B), Nat.mul_comm (4*n) (k+1)]
    exact hg.trans_lt (Nat.mul_lt_mul_of_pos_left (show B < 2^BitSize.bits B from Nat.lt_log2_self)
      (by positivity))
  exact (Nat.log2_lt hn).mpr h

private theorem member_le_sum {u : ℕ} {xs : List ℕ} (h : u ∈ xs) : u ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons v xs ih =>
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · exact (ih h).trans (Nat.le_add_left _ _)

/-- Quadratic bound in the existing binary query payload for any input row
selected for elimination. -/
theorem radius_queryBits {n : ℕ} {p : System (n+1)} {r : Row (n+1)} (hr : r ∈ p) (B : ℕ) :
    let Q := Recovery.queryBits p B
    BitSize.bits ((normalize r.a).radius B) ≤ Q + 4*Q*(Q+1) := by
  let Q := Recovery.queryBits p B
  let entries := (List.finRange (n+1)).map fun i => BitSize.bits (r.a i).natAbs + 1
  have hrow : Recovery.rowBits r ≤ (p.map Recovery.rowBits).sum :=
    member_le_sum (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have hsum : entries.sum ≤ Q := by
    change BitSize.bits r.b.natAbs + 1 + entries.sum ≤ (p.map Recovery.rowBits).sum at hrow
    change entries.sum ≤ _ + _ + _ + (p.map Recovery.rowBits).sum
    omega
  have hdim : n ≤ Q := by
    have h := List.length_le_sum_of_one_le entries (by
      intro j hj; obtain ⟨i,_,rfl⟩ := List.mem_map.mp hj; omega)
    rw [show entries.length = n+1 by simp only [entries,List.length_map,List.length_finRange]] at h
    omega
  have hB : BitSize.bits B ≤ Q := by dsimp [Q,Recovery.queryBits]; omega
  have h := normalize_radius_bits (k := Q) r.a B (fun i => by
    have hi : i ∈ List.finRange (n+1) := List.mem_ofFn.mpr ⟨i,rfl⟩
    have he : BitSize.bits (r.a i).natAbs + 1 ≤ entries.sum :=
      member_le_sum (List.mem_map.mpr ⟨i,hi,rfl⟩)
    exact lt_of_lt_of_le (show (r.a i).natAbs < 2^BitSize.bits (r.a i).natAbs from Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact h.trans (Nat.add_le_add hB (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdim)))

end IP.IntegralFiber
