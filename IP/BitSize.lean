import IP.Optimize
import IP.Wills
import IP.Nested

/-!
# Input size and scale bounds

Count one sign bit for each numerator and ordinary binary widths for its
magnitude and the positive denominator. Include the row and column counts,
all right hand sides and the objective. This counts payload bits, so any
additional delimiters only increase the available budget.

An LCM can cost the sum of the denominator widths. The proof charges that
cost once per row, even though every coefficient in the row is rescaled.
The resulting bounds apply to *both* calls of the optimizer.
-/

namespace IP.BitSize

variable {n : Nat}

/-- Unsigned binary width, counting one bit for zero. -/
def bits (k : Nat) : Nat := k.log2 + 1

def numerators (qs : List Rat) : Nat := (qs.map fun q => bits q.num.natAbs).sum

def denominators (qs : List Rat) : Nat := (qs.map fun q => bits q.den).sum

def payload (qs : List Rat) : Nat := numerators qs + denominators qs + qs.length

def entries (c : Rational.Coeff n) : List Rat := (List.finRange n).map c

def row (r : Rational.Row n) : Nat := payload (r.b :: entries r.a)

def rows (p : Rational.System n) : Nat := (p.map row).sum

def input (p : Rational.System n) (c : Rational.Coeff n) : Nat :=
  bits n + bits p.length + rows p + payload (entries c)

theorem dimension_le (p : Rational.System n) (c : Rational.Coeff n) :
    n ≤ input p c := by
  unfold input payload
  rw [show (entries c).length = n by simp [entries]]
  omega

theorem row_count_le (p : Rational.System n) (c : Rational.Coeff n) :
    p.length ≤ input p c := by
  have h : p.length ≤ rows p := by
    unfold rows
    induction p with
    | nil => simp
    | cons r rs ih =>
      have h : 0 < row r := by unfold row payload; rw [List.length_cons]; omega
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  unfold input
  omega

private def numeratorSum (qs : List Rat) : Nat := (qs.map fun q => q.num.natAbs).sum

private theorem numerator_bound (qs : List Rat) :
    numeratorSum qs + 1 ≤ 2 ^ numerators qs := by
  induction qs with
  | nil => simp [numeratorSum, numerators]
  | cons q qs ih =>
    have hn : q.num.natAbs + 1 ≤ 2 ^ bits q.num.natAbs := Nat.lt_log2_self
    have hm := Nat.mul_le_mul hn ih
    rw [Nat.succ_mul, Nat.mul_succ, ← Nat.pow_add] at hm
    change q.num.natAbs + numeratorSum qs + 1 ≤ 2 ^ (bits q.num.natAbs + numerators qs)
    omega

theorem common_bound (qs : List Rat) : Rational.common qs ≤ 2 ^ denominators qs := by
  induction qs with
  | nil => simp [Rational.common, denominators]
  | cons q qs ih =>
    change q.den.lcm (Rational.common qs) ≤ 2 ^ (bits q.den + denominators qs)
    rw [Nat.pow_add]
    exact Nat.le_trans (Nat.lcm_le_mul q.den_pos (Rational.common_pos qs))
      (Nat.mul_le_mul (Nat.le_of_lt Nat.lt_log2_self) ih)

private def scaledAbs (k : Nat) (q : Rat) : Nat :=
  (((k / q.den : Nat) : Int) * q.num).natAbs

private theorem sum_le (k : Nat) (qs : List Rat) :
    (qs.map (scaledAbs k)).sum ≤ k * numeratorSum qs := by
  induction qs with
  | nil => simp [numeratorSum]
  | cons q qs ih =>
    change scaledAbs k q + (qs.map (scaledAbs k)).sum ≤ k * (q.num.natAbs + numeratorSum qs)
    rw [Nat.mul_add, scaledAbs, Int.natAbs_mul, Int.natAbs_natCast]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.div_le_self _ _)) ih

private theorem scaled_bound (qs : List Rat) :
    (qs.map (scaledAbs (Rational.common qs))).sum + 1 ≤ 2 ^ payload qs := by
  have hs := sum_le (Rational.common qs) qs
  have hp := Rational.common_pos qs
  calc
    _ ≤ Rational.common qs * (numeratorSum qs + 1) := by rw [Nat.mul_succ]; omega
    _ ≤ 2 ^ denominators qs * 2 ^ numerators qs :=
      Nat.mul_le_mul (common_bound qs) (numerator_bound qs)
    _ ≤ _ := by
      rw [← Nat.pow_add]
      apply Nat.pow_le_pow_right (by decide)
      unfold payload
      omega

theorem row_bound (r : Rational.Row n) :
    Box.radix (Rational.clearRow r) ≤ 2 ^ row r := by
  have h := scaled_bound (r.b :: entries r.a)
  rw [List.map_cons, List.sum_cons, entries, List.map_map] at h
  rw [Box.radix_eq]
  exact h

theorem objective_bound (c : Rational.Coeff n) :
    size (Rational.objective c) + 1 ≤ 2 ^ payload (entries c) := by
  have h := scaled_bound (entries c)
  have hf : Rational.factor c 0 = Rational.common (entries c) := by
    rw [Rational.factor, Rational.common, Rat.zero_den, Nat.lcm_one_left]
    rfl
  change ((List.finRange n).map fun i =>
    scaledAbs (Rational.factor c 0) (c i)).sum + 1 ≤ _
  rw [hf]
  unfold entries at h
  rw [List.map_map] at h
  exact h

theorem capacity_bound (p : Rational.System n) :
    Box.capacity (Rational.clear p) ≤ 2 ^ rows p := by
  induction p with
  | nil => exact Nat.le_refl 1
  | cons r p ih =>
    change Box.radix (Rational.clearRow r) * Box.capacity (Rational.clear p) ≤
      2 ^ (row r + rows p)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul (row_bound r) ih

private theorem homogeneous (p : System n) :
    Box.capacity (p.map fun r : Row n => (⟨r.a, 0⟩ : Row n)) ≤ Box.capacity p := by
  induction p with
  | nil => exact Nat.le_refl 1
  | cons r p ih =>
    rw [List.map_cons, Box.capacity, Box.capacity]
    apply Nat.mul_le_mul _ ih
    rw [Box.radix_eq, Box.radix_eq]
    simp

theorem improvement_bound (p : Rational.System n) (c : Rational.Coeff n) :
    Box.capacity (improvement (Rational.clear p) (Rational.objective c)) ≤
      2 ^ (payload (entries c) + 1 + rows p) := by
  rw [improvement, Box.capacity, Nat.pow_add]
  apply Nat.mul_le_mul _ (Nat.le_trans (homogeneous _) (capacity_bound p))
  rw [Box.radix_eq, Nat.pow_succ]
  have h := objective_bound c
  simp only [size, Int.natAbs_neg, Int.natAbs_one] at h ⊢
  omega

/-- Simultaneous size bounds for a single finite search. The last estimate
counts points in the entire cube. Its exponent depends on the input length. -/
structure Limits (n B L : Nat) : Prop where
  dimension : n ≤ L
  radius : B < 2 ^ L
  scale : Gaussian.rootScale n B < 2 ^ (L + 4)
  gaussian : 1 + (Gaussian.rootScale n B).log2 ≤ L + 4
  nested : Nested.height n B ≤ 1 + 2 * ((L + 1).log2 + 1) / 5
  volume : (2 * B + 1) ^ n ≤ 2 ^ ((L + 1) * n)

private theorem nested_bound {n B L : Nat} (hn : n ≤ L) (hb : B < 2 ^ L) :
    Nested.height n B ≤ 1 + 2 * ((L + 1).log2 + 1) / 5 := by
  have hs : 2 * B + 1 < 2 ^ (L + 1) := by rw [Nat.pow_succ]; omega
  have hl := (Nat.log2_lt (by omega : 2 * B + 1 ≠ 0)).mpr hs
  have hmax : n * (1 + (2 * B + 1).log2) ≤ (L + 1) * (L + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hpow : (L + 1) * (L + 1) < 2 ^ (2 * ((L + 1).log2 + 1)) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt Nat.lt_log2_self)
      Nat.lt_log2_self (Nat.pow_pos (by decide))
  have he := Nat.lt_of_le_of_lt hmax hpow
  unfold Nested.height
  apply Nat.add_le_add_left
  apply Nat.div_le_div_right
  rcases Nat.eq_zero_or_pos (n * (1 + (2 * B + 1).log2)) with h | h
  · rw [h, Nat.log2_zero]
    exact Nat.zero_le _
  · exact Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt h)).mpr he)

private theorem search_limits {n L : Nat} (p : System n) (hn : n ≤ L)
    (hcap : Box.capacity p ≤ 2 ^ (L - bits n)) (hbits : bits n ≤ L) :
    Limits n (bound p) L := by
  have hb : bound p + 1 ≤ 2 ^ (L - bits n) := by
    have hp := Box.capacity_pos p
    unfold bound
    omega
  have hr : bound p < 2 ^ L :=
    Nat.le_trans hb (Nat.pow_le_pow_right (by decide) (Nat.sub_le L _))
  have hm : n * (bound p + 1) ≤ 2 ^ L := by
    have h := Nat.mul_le_mul (Nat.le_of_lt (show n < 2 ^ bits n from Nat.lt_log2_self)) hb
    rw [← Nat.pow_add, Nat.add_sub_of_le hbits] at h
    exact h
  have hs : Gaussian.rootScale n (bound p) < 2 ^ (L + 4) := by
    have hp : 0 < 2 ^ L := Nat.pow_pos (by decide)
    rw [Gaussian.rootScale, Nat.mul_assoc, Nat.pow_add]
    omega
  refine ⟨hn, hr, hs, ?_, nested_bound hn hr, ?_⟩
  · have hp : Gaussian.rootScale n (bound p) ≠ 0 := by unfold Gaussian.rootScale; omega
    have hj := (Nat.log2_lt hp).mpr hs
    omega
  · rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [Nat.pow_succ]
    omega

/-- Uniform size bounds for the original decision problem and the
improving-direction problem. No bound on coefficient magnitudes is required. -/
theorem bounds (p : Rational.System n) (c : Rational.Coeff n) :
    Limits n (bound (Rational.clear p)) (input p c) ∧
    Limits n (bound (improvement (Rational.clear p) (Rational.objective c))) (input p c) := by
  have h : bits n ≤ input p c := by unfold input; omega
  have hp : 0 < bits p.length := Nat.succ_pos _
  constructor
  · apply search_limits _ (dimension_le p c) _ h
    apply Nat.le_trans (capacity_bound p)
    apply Nat.pow_le_pow_right (by decide)
    unfold input
    omega
  · apply search_limits _ (dimension_le p c) _ h
    apply Nat.le_trans (improvement_bound p c)
    apply Nat.pow_le_pow_right (by decide)
    unfold input
    omega

end IP.BitSize
