import IP.Recovery

/-!
# Self-delimiting bit strings for rational integer programs

A nonnegative integer of binary width b has a unary header for b−1
followed by exactly b magnitude bits, least significant first. Signed
integers add one sign bit. Rational numbers use their reduced numerator
and positive denominator. The error exponent k is written in unary.

The streaming readers return the unconsumed suffix. The strict decoders
accept exactly canonical packets, rejecting trailing data and alternate
representations of the same number.
-/

namespace IP.Encoding

abbrev Reader (α : Type) := List Bool → Option (α × List Bool)

variable {n m : Nat}

def unary (k : Nat) : List Bool := List.replicate k true ++ [false]

def readUnary : Reader Nat
  | [] => none
  | false :: xs => some (0, xs)
  | true :: xs => (readUnary xs).map fun (k, rest) => (k+1, rest)

theorem read_unary (k : Nat) (rest : List Bool) :
    readUnary (unary k ++ rest) = some (k, rest) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show unary (k+1) = true :: unary k by simp [unary, List.replicate_succ], List.cons_append, readUnary, ih]
    rfl

private def digit (v : Nat) : Bool := decide (v % 2 = 1)

private theorem digit_value (v : Nat) : (digit v).toNat + 2 * (v/2) = v := by
  rcases show v % 2 = 0 ∨ v % 2 = 1 by omega with he | he <;>
    simp [digit, he] <;> omega

private def binary : Nat → Nat → List Bool
  | 0, _ => []
  | w+1, v => digit v :: binary w (v/2)

private def readBinary : Nat → Reader Nat
  | 0, xs => some (0, xs)
  | _+1, [] => none
  | w+1, d :: xs => (readBinary w xs).map fun (v, rest) => (d.toNat + 2*v, rest)

private theorem read_binary (w v : Nat) (hv : v < 2^w) (rest : List Bool) :
    readBinary w (binary w v ++ rest) = some (v, rest) := by
  induction w generalizing v with
  | zero =>
    rw [show v = 0 by omega]
    rfl
  | succ w ih =>
    rw [Nat.pow_succ] at hv
    rw [binary, List.cons_append, readBinary, ih (v/2) (by omega)]
    simp [digit_value]

def natural (v : Nat) : List Bool :=
  unary v.log2 ++ binary (BitSize.bits v) v

def readNat (xs : List Bool) : Option (Nat × List Bool) := do
  let (k, tail) ← readUnary xs
  readBinary (k+1) tail

theorem read_natural (v : Nat) (rest : List Bool) :
    readNat (natural v ++ rest) = some (v, rest) := by
  simp only [readNat, natural, List.append_assoc, read_unary]
  exact read_binary _ _ Nat.lt_log2_self _

def integer (z : Int) : List Bool :=
  decide (z < 0) :: natural z.natAbs

def readInt : Reader Int
  | [] => none
  | sign :: xs => (readNat xs).map fun (m, rest) =>
      ((1 - 2 * (sign.toNat : Int)) * (m : Int), rest)

theorem read_integer (z : Int) (rest : List Bool) :
    readInt (integer z ++ rest) = some (z, rest) := by
  simp only [integer, List.cons_append, readInt, read_natural, Option.map_some]
  cases z with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg n))]
    simp
  | negSucc n =>
    rw [decide_eq_true (Int.negSucc_lt_zero n)]
    simp
    <;> omega

private def rational (q : Rat) := integer q.num ++ natural q.den

private def readRat (xs : List Bool) : Option (Rat × List Bool) := do
  let (a, ys) ← readInt xs
  let (b, rest) ← readNat ys
  return (mkRat a b, rest)

private theorem read_rational (q : Rat) (rest : List Bool) :
    readRat (rational q ++ rest) = some (q, rest) := by
  simp [readRat, rational, List.append_assoc, read_integer, read_natural]

def vector {α : Type} (put : α → List Bool) (v : Fin n → α) :=
  ((List.finRange n).map v).flatMap put

def readVector {α : Type} (read : Reader α) :
    (n : Nat) → Reader (Fin n → α)
  | 0, xs => some (Fin.elim0, xs)
  | n+1, xs => do
    let (a, ys) ← read xs
    let (v, rest) ← readVector read n ys
    return (Fin.cases a v, rest)

theorem read_vector {α : Type} {put : α → List Bool} {read : Reader α}
    (ok : ∀ a rest, read (put a ++ rest) = some (a, rest)) (v : Fin n → α) (rest : List Bool) :
    readVector read n (vector put v ++ rest) = some (v, rest) := by
  induction n with
  | zero =>
    rw [show v = Fin.elim0 by funext i; exact Fin.elim0 i]
    rfl
  | succ n ih =>
    have he : vector put v = put (v 0) ++ vector put (fun i : Fin n => v i.succ) := by
      simp [vector, List.finRange_succ, Function.comp_def]
    have hv : (Fin.cases (motive := fun _ => α) (v 0) fun i => v i.succ) = v := by
      funext i
      cases i using Fin.cases <;> rfl
    simp [he, List.append_assoc, readVector, ok, ih, hv]

private def row (r : Rational.Row n) : List Bool := rational r.b ++ vector rational r.a

private def readRow (n : Nat) : Reader (Rational.Row n) := fun xs => do
  let (b, ys) ← readRat xs
  let (a, rest) ← readVector readRat n ys
  return (⟨a,b⟩, rest)

private theorem read_row (r : Rational.Row n) (rest : List Bool) :
    readRow n (row r ++ rest) = some (r, rest) := by
  simp [readRow, row, List.append_assoc, read_rational, read_vector read_rational]

private def readRows (n : Nat) : Nat → Reader (Rational.System n)
  | 0, xs => some ([], xs)
  | m+1, xs => do
    let (r, ys) ← readRow n xs
    let (rs, rest) ← readRows n m ys
    return (r::rs, rest)

private theorem read_rows (p : Rational.System n) (rest : List Bool) :
    readRows n p.length (p.flatMap row ++ rest) = some (p, rest) := by
  induction p with
  | nil => rfl
  | cons r rs ih =>
    simp [List.append_assoc, readRows, read_row, ih]

/-- Header fields are dimension, number of inequalities, and unary error
exponent. The objective precedes the rows. Each row starts with its bound. -/
def input (p : Rational.System n) (c : Rational.Coeff n) (k : Nat) : List Bool :=
  natural n ++ natural p.length ++ unary k ++ vector rational c ++ p.flatMap row

structure Input where
  dim : Nat
  constraints : Rational.System dim
  objective : Rational.Coeff dim
  exponent : Nat

def readInput : Reader Input := fun xs => do
  let (n, xs) ← readNat xs
  let (m, xs) ← readNat xs
  let (k, xs) ← readUnary xs
  let (c, xs) ← readVector readRat n xs
  let (p, rest) ← readRows n m xs
  return (⟨n,p,c,k⟩, rest)

@[simp] theorem read_input (p : Rational.System n) (c : Rational.Coeff n) (k : Nat)
    (rest : List Bool) :
    readInput (input p c k ++ rest) = some (⟨n,p,c,k⟩, rest) := by
  simp [readInput, input, List.append_assoc, read_natural, read_unary,
    read_vector read_rational, read_rows]

private def verdict : Answer n → List Bool
  | .infeasible => [false]
  | .optimal x => true :: false :: vector integer x
  | .unbounded x d => true :: true :: (vector integer x ++ vector integer d)

/-- Dimension followed by tag 0, 10 or 11 and the required witness vectors. -/
def output (a : Answer n) : List Bool := natural n ++ verdict a

structure Output where
  dim : Nat
  answer : Answer dim

private def readVerdict (n : Nat) : Reader (Answer n)
  | [] | [true] => none
  | false :: xs => some (.infeasible, xs)
  | true :: false :: xs => (readVector readInt n xs).map fun (x, rest) => (.optimal x, rest)
  | true :: true :: xs => do
    let (x, xs) ← readVector readInt n xs
    let (d, rest) ← readVector readInt n xs
    return (.unbounded x d, rest)

def readOutput : Reader Output := fun xs => do
  let (n, xs) ← readNat xs
  let (a, rest) ← readVerdict n xs
  return (⟨n,a⟩, rest)

@[simp] theorem read_output (a : Answer n) (rest : List Bool) :
    readOutput (output a ++ rest) = some (⟨n,a⟩, rest) := by
  cases a <;>
    simp [readOutput, output, List.append_assoc, read_natural, readVerdict, verdict,
      read_vector read_integer]

/-! ## Canonical packets and prefix uniqueness -/

def decodeInput (xs : List Bool) : Option Input :=
  ((readInput xs).map Prod.fst).filter fun t =>
    input t.constraints t.objective t.exponent == xs

def decodeOutput (xs : List Bool) : Option Output :=
  ((readOutput xs).map Prod.fst).filter fun t => output t.answer == xs

@[simp] theorem decode_input (p : Rational.System n) (c : Rational.Coeff n) (k : Nat) :
    decodeInput (input p c k) = some ⟨n,p,c,k⟩ := by
  have h := read_input p c k []
  rw [List.append_nil] at h
  simp [decodeInput, h]

@[simp] theorem decode_output (a : Answer n) :
    decodeOutput (output a) = some ⟨n,a⟩ := by
  have h := read_output a []
  rw [List.append_nil] at h
  simp [decodeOutput, h]

theorem decodeInput_iff {xs : List Bool} {t : Input} :
    decodeInput xs = some t ↔ xs = input t.constraints t.objective t.exponent := by
  constructor
  · intro h
    exact (eq_of_beq (Option.filter_eq_some_iff.mp h).2).symm
  · intro h
    rw [h, decode_input]

theorem decodeOutput_iff {xs : List Bool} {t : Output} :
    decodeOutput xs = some t ↔ xs = output t.answer := by
  constructor
  · intro h
    exact (eq_of_beq (Option.filter_eq_some_iff.mp h).2).symm
  · intro h
    rw [h, decode_output]

theorem input_prefix {p : Rational.System n} {q : Rational.System m}
    {c : Rational.Coeff n} {d : Rational.Coeff m} {k l : Nat} {xs ys : List Bool}
    (h : input p c k ++ xs = input q d l ++ ys) :
    Input.mk n p c k = Input.mk m q d l ∧ xs = ys := by
  have he := congrArg readInput h
  rw [read_input, read_input] at he
  exact Prod.mk.inj (Option.some.inj he)

theorem output_prefix {a : Answer n} {b : Answer m} {xs ys : List Bool}
    (h : output a ++ xs = output b ++ ys) :
    Output.mk n a = Output.mk m b ∧ xs = ys := by
  have he := congrArg readOutput h
  rw [read_output, read_output] at he
  exact Prod.mk.inj (Option.some.inj he)

theorem input_injective {p q : Rational.System n} {c d : Rational.Coeff n} {k l : Nat}
    (h : input p c k = input q d l) : p = q ∧ c = d ∧ k = l := by
  have he := congrArg decodeInput h
  rw [decode_input, decode_input] at he
  cases Option.some.inj he
  exact ⟨rfl, rfl, rfl⟩

theorem output_injective {a b : Answer n} (h : output a = output b) : a = b := by
  have he := congrArg decodeOutput h
  rw [decode_output, decode_output] at he
  cases Option.some.inj he
  rfl

/-! ## Bit counts -/

theorem unary_length (k : Nat) : (unary k).length = k + 1 := by simp [unary]

private theorem binary_length (w v : Nat) : (binary w v).length = w := by
  induction w generalizing v with
  | zero => rfl
  | succ w ih => simp [binary, ih]

theorem natural_length (v : Nat) : (natural v).length = 2 * BitSize.bits v := by
  rw [natural, List.length_append, unary_length, binary_length, BitSize.bits]
  omega

theorem integer_length (z : Int) :
    (integer z).length = 2 * BitSize.bits z.natAbs + 1 := by
  rw [integer, List.length_cons, natural_length]

private theorem rational_length (qs : List Rat) :
    BitSize.payload qs ≤ (qs.flatMap rational).length ∧
      (qs.flatMap rational).length ≤ 2 * BitSize.payload qs := by
  induction qs with
  | nil => simp [BitSize.payload, BitSize.numerators, BitSize.denominators]
  | cons q qs ih =>
    simp only [BitSize.payload, BitSize.numerators, BitSize.denominators, List.map_cons,
      List.sum_cons, List.length_cons, List.flatMap_cons, List.length_append, rational,
      natural_length, integer_length] at ih ⊢
    omega

private theorem rows_length (p : Rational.System n) :
    BitSize.rows p ≤ (p.flatMap row).length ∧ (p.flatMap row).length ≤ 2 * BitSize.rows p := by
  induction p with
  | nil => simp [BitSize.rows]
  | cons r rs ih =>
    have hr : BitSize.row r ≤ (row r).length ∧ (row r).length ≤ 2 * BitSize.row r :=
      rational_length (r.b :: BitSize.entries r.a)
    simp only [BitSize.rows, List.flatMap_cons, List.length_append, List.map_cons, List.sum_cons]
      at ih ⊢
    omega

/-- The self-delimiting format adds at most one header bit per payload
bit, plus exactly k+1 bits for the requested error exponent. -/
theorem input_length (p : Rational.System n) (c : Rational.Coeff n) (k : Nat) :
    BitSize.input p c + k + 1 ≤ (input p c k).length ∧
    (input p c k).length ≤ 2 * BitSize.input p c + k + 1 := by
  have hr := rows_length p
  have hc : BitSize.payload (BitSize.entries c) ≤ (vector rational c).length ∧
      (vector rational c).length ≤ 2 * BitSize.payload (BitSize.entries c) :=
    rational_length (BitSize.entries c)
  simp only [input, BitSize.input, List.length_append, natural_length, unary_length]
  omega

def Fits (L : Nat) : Answer n → Prop
  | .infeasible => True
  | .optimal x => InBox (2^L) x
  | .unbounded x d => InBox (2^L) x ∧ InBox (2^L) d

private theorem point_length {x : Point n} {L : Nat} (h : InBox (2^L) x) :
    (vector integer x).length ≤ n * (2*L+3) := by
  have bound (i : Fin n) : (integer (x i)).length ≤ 2*L+3 := by
    have hlog : (x i).natAbs.log2 ≤ L := by
      rcases Nat.eq_zero_or_pos (x i).natAbs with he | he
      · rw [he, Nat.log2_zero]; exact Nat.zero_le _
      · apply Nat.le_of_lt_succ
        rw [Nat.log2_lt (Nat.ne_of_gt he), Nat.pow_succ]
        have := h i
        omega
    rw [integer_length, BitSize.bits]
    omega
  have hl (is : List (Fin n)) : ((is.map x).flatMap integer).length ≤ is.length * (2*L+3) := by
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul]
      have := bound i
      omega
  simpa [vector] using hl (List.finRange n)

theorem output_length {L : Nat} {a : Answer n} (h : Fits L a) :
    (output a).length ≤ 2 * BitSize.bits n + 2 + 2 * (n * (2*L+3)) := by
  rw [output, List.length_append, natural_length]
  cases a with
  | infeasible => simp [verdict]; omega
  | optimal x =>
    have := point_length (x := x) (L := L) h
    simp only [verdict, List.length_cons]
    omega
  | unbounded x d =>
    have hx := point_length h.1
    have hd := point_length h.2
    simp only [verdict, List.length_cons, List.length_append]
    omega

/-! ## Output size of binary recovery, including erroneous executions -/

private theorem bisect_range (o : Recovery.Decision n) (B : Nat) (p : System n)
    (c : Point n) (k : Nat) (a : Int) :
    let v := (Recovery.bisect o B p c k a).answer
    a ≤ v ∧ v < a + ((2^k : Nat) : Int) := by
  induction k generalizing a with
  | zero => simp [Recovery.bisect]; omega
  | succ k ih =>
    let half : Int := (2 ^ k : Nat)
    have hh : 1 ≤ half := Int.ofNat_le.mpr Nat.one_le_two_pow
    let q := Recovery.ask o (⟨c, a + half - 1⟩ :: p) B
    have flag : (!q.answer).toNat = 0 ∨ (!q.answer).toNat = 1 := by
      cases q.answer <;> simp
    have hs : 0 ≤ half * ((!q.answer).toNat : Int) ∧
        half * ((!q.answer).toNat : Int) ≤ half := by
      rcases flag with h | h <;> rw [h] <;> simp <;> omega
    obtain ⟨lo, hi⟩ := ih (a + half * ((!q.answer).toNat : Int))
    rw [Nat.pow_succ, Int.natCast_mul]
    exact ⟨Int.le_trans (by omega) lo, Int.lt_of_lt_of_le hi (by unfold half at *; omega)⟩

private theorem minimum_bound (o : Recovery.Decision n) (B L : Nat) (p : System n)
    (c : Point n) : (Recovery.minimum o B L p c).answer.natAbs ≤ 2^L := by
  obtain ⟨lo, hi⟩ := bisect_range o B p c (L+1) (-((2^L : Nat) : Int))
  rw [Nat.pow_succ, Int.natCast_mul] at hi
  unfold Recovery.minimum
  omega

private theorem recover_bound (o : Recovery.Decision n) (B L : Nat) (is : List (Fin n))
    (p : System n) : InBox (2^L) (Recovery.recover o B L is p).answer := by
  induction is generalizing p with
  | nil => intro j; simp [Recovery.recover]
  | cons i is ih =>
    let v := Recovery.minimum o B L p (Recovery.unitRow i)
    intro j
    have ht := ih (⟨Recovery.unitRow i, v.answer⟩ :: p) j
    have hu : Recovery.unitRow i j = 0 ∨ Recovery.unitRow i j = 1 := by
      unfold Recovery.unitRow
      cases decide (j=i) <;> simp
    simp only [Recovery.recover]
    rcases hu with he | he
    · simp only [he, Int.zero_mul, Int.sub_zero, Int.one_mul, Int.zero_add]
      exact ht
    · simp only [he, Int.one_mul, Int.sub_self, Int.zero_mul, Int.add_zero]
      exact minimum_bound o B L p (Recovery.unitRow i)

private theorem classified {x d : Point n} {L : Nat} (ok good : Bool)
    (hx : InBox (2^L) x) (hd : InBox (2^L) d) :
    Fits L (Recovery.classify ok good x d) := by
  cases ok <;> cases good <;> simp [Recovery.classify, Fits, Option.guard, hx, hd]

/-- Every answer of the recovery procedure satisfies the same size limit
independently of correctness of the individual decisions. -/
theorem run_fits (o : Recovery.Decision n) (p : Rational.System n) (c : Rational.Coeff n) :
    Fits (BitSize.input p c) (Recovery.run o p c).answer := by
  simp only [Recovery.run, Recovery.solve, Recovery.maximize]
  exact classified _ _ (recover_bound _ _ _ _ _) (recover_bound _ _ _ _ _)

theorem run_output_length (o : Recovery.Decision n) (p : Rational.System n)
    (c : Rational.Coeff n) :
    let L := BitSize.input p c
    (output (Recovery.run o p c).answer).length ≤ 2*L + 2 + 2*(L*(2*L+3)) := by
  let L := BitSize.input p c
  have hn : n ≤ L := BitSize.dimension_le p c
  have hb : BitSize.bits n ≤ L := by unfold L BitSize.input; omega
  have hm := Nat.mul_le_mul_right (2*L+3) hn
  unfold L at hm
  have ho := output_length (run_fits o p c)
  omega

end IP.Encoding
