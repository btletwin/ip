import IPGeometry.Relaxation

/-!
# Payload length of the half-unit relaxation

The query format stores one sign and at least one magnitude bit per
coefficient. Doubling adds at most one bit to each magnitude. A coordinate
row has one nonzero coefficient, whose magnitude has two bits.
-/

namespace IPGeometry.Relaxation

open IP IP.BitSize IP.Recovery

variable {n : ℕ}

private theorem double_bits {x y : ℕ} (h : y ≤ 2*x+1) : bits y ≤ bits x + 1 := by
  rcases Nat.eq_zero_or_pos y with hz|hp
  · rw [hz]
    exact Nat.succ_pos _
  · have hy : y < 2^(bits x + 1) := by
      rw [Nat.pow_succ]
      have hx : x < 2^bits x := Nat.lt_log2_self
      omega
    exact (Nat.log2_lt hp.ne').mpr hy

private theorem entry_bounds (r : IP.Row n) (is : List (Fin n)) :
    is.length ≤ (is.map fun i => bits (r.a i).natAbs + 1).sum ∧
    (is.map fun i => bits ((halfStep r).a i).natAbs + 1).sum ≤
      (is.map fun i => bits (r.a i).natAbs + 1).sum + is.length := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have h : bits ((halfStep r).a i).natAbs ≤ bits (r.a i).natAbs + 1 :=
      double_bits (by simp only [halfStep]; omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

/-- The extra payload of a transformed input row is at most n+1 bits. -/
theorem halfStep_bits (r : IP.Row n) :
    rowBits (halfStep r) ≤ rowBits r + n + 1 := by
  have h : bits (halfStep r).b.natAbs ≤ bits r.b.natAbs + 1 :=
    double_bits (by simp only [halfStep]; omega)
  have h' := (entry_bounds r (List.finRange n)).2
  rw [List.length_finRange] at h'
  unfold rowBits
  omega

private theorem row_lower (r : IP.Row n) : n + 1 ≤ rowBits r := by
  have h := (entry_bounds r (List.finRange n)).1
  rw [List.length_finRange] at h
  unfold rowBits
  omega

private theorem side_sum (i : Fin n) {c : ℤ} (hc : c.natAbs = 2) :
    (∑ j : Fin n, (bits ((Pi.single i c : Fin n → ℤ) j).natAbs + 1)) = 2*n + 1 := by
  have hs : (∑ j : Fin n, (Pi.single i 1 : Fin n → ℕ) j) = 1 := by
    rw [Fintype.sum_eq_single i, Pi.single_eq_same]
    exact fun j hj => Pi.single_eq_of_ne hj _
  calc
    _ = ∑ j : Fin n, (2 + (Pi.single i 1 : Fin n → ℕ) j) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rcases eq_or_ne j i with he|he
      · rw [he, Pi.single_eq_same, hc, Pi.single_eq_same]
        decide
      · rw [Pi.single_eq_of_ne he, Pi.single_eq_of_ne he]
        decide
    _ = 2*n + 1 := by rw [Finset.sum_add_distrib, hs]; simp [Nat.mul_comm]

/-- A signed coordinate bound has a dense payload, including its zeros. -/
theorem side_bits (B : ℕ) (i : Fin n) {c : ℤ} (hc : c.natAbs = 2) :
    rowBits (side B c i) ≤ 2*n + bits B + 3 := by
  have h : bits (2*(B : ℤ)+1).natAbs ≤ bits B + 1 := double_bits (by omega)
  simp only [rowBits, side, List.finRange, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, side_sum i hc]
  omega

private theorem input_rows (q : IP.System n) :
    q.length ≤ (q.map rowBits).sum ∧
    ((q.map halfStep).map rowBits).sum ≤ 2 * (q.map rowBits).sum := by
  induction q with
  | nil => simp
  | cons r q ih =>
    have := row_lower r
    have := halfStep_bits r
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

private theorem box_rows (B : ℕ) {c : ℤ} (hc : c.natAbs = 2) :
    (((List.finRange n).map (side B c)).map rowBits).sum ≤ n * (2*n + bits B + 3) := by
  suffices h : ∀ is : List (Fin n),
      ((is.map (side B c)).map rowBits).sum ≤ is.length * (2*n + bits B + 3) by
    simpa only [List.length_finRange] using h (List.finRange n)
  intro is
  induction is with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul,
      Nat.add_comm (is.length * _)]
    exact Nat.add_le_add (side_bits B i hc) ih

/-- Separate the transformed rows, new box constraints and header. -/
theorem queryBits_detail (q : IP.System n) (B : ℕ) :
    queryBits (enlargedRows q B) (B+1) ≤
      3 * queryBits q B + 2*n*(2*n + bits B + 3) + 2*n + 2 := by
  obtain ⟨hc, hr⟩ := input_rows q
  have hp := box_rows (n := n) B (c := 2) (by decide)
  have hm := box_rows (n := n) B (c := -2) (by decide)
  have hb : bits (B+1) ≤ bits B + 1 := double_bits (by omega)
  have hlen : bits (q.length+2*n) ≤ q.length+2*n+1 :=
    Nat.succ_le_succ (Nat.log2_le_self _)
  unfold queryBits
  rw [length, enlargedRows, List.map_append, List.map_append, List.sum_append,
    List.sum_append, Nat.mul_assoc 2 n]
  omega

/-- The relaxed bounded query has at most quadratic payload length. -/
theorem queryBits_bound (q : IP.System n) (B : ℕ) :
    queryBits (enlargedRows q B) (B+1) ≤ 4 * (n + queryBits q B)^2 := by
  have h : 2 ≤ queryBits q B := by unfold queryBits bits; omega
  have hb : bits B ≤ queryBits q B := by unfold queryBits; omega
  refine (queryBits_detail q B).trans ?_
  nlinarith [Nat.mul_le_mul_left n hb, Nat.mul_le_mul_left n h,
    Nat.mul_le_mul_left (queryBits q B) h]

end IPGeometry.Relaxation
