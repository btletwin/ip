import Std

/-!
# Bit operations and finite fair-coin experiments

A program is a finite table. Its only unbounded storage consists of four
binary stacks, initially empty except for the input. Each instruction,
including halt, costs one transition. The control labels are constants in
the table. A branch chooses one of two consecutive labels.

A length-t coin word supplies one independent fair bit per transition.
Deterministic instructions ignore the bit. After halting all further bits
are ignored as well. Failure probabilities count whole words uniformly,
so this padding changes no probabilities.
-/

namespace IP.BitMachine

abbrev Bits := List Bool

inductive Stack where
  | input | output | left | right
  deriving Repr, DecidableEq

/-- The two successors of a nonempty pop are base and base+1, according
to the bit removed. A coin instruction has the same two-way dispatch. -/
inductive Instruction where
  | halt
  | jump (target : Nat)
  | push (dst : Stack) (bit : Bool) (target : Nat)
  | pop (src : Stack) (empty base : Nat)
  | coin (base : Nat)
  deriving Repr, DecidableEq

structure Program where
  code : List Instruction
  deriving Repr, DecidableEq

structure Store where
  input : Bits
  output : Bits
  left : Bits
  right : Bits
  deriving Repr, DecidableEq

def Store.read (m : Store) : Stack → Bits
  | .input => m.input
  | .output => m.output
  | .left => m.left
  | .right => m.right

def Store.write (m : Store) (b : Bits) : Stack → Store
  | .input => {m with input := b}
  | .output => {m with output := b}
  | .left => {m with left := b}
  | .right => {m with right := b}

inductive State where
  | live (pc : Nat) (m : Store)
  | done (out : Bits)
  deriving Repr, DecidableEq

def initial (input : Bits) : State := .live 0 ⟨input, [], [], []⟩

def State.result : State → Option Bits
  | .live _ _ => none
  | .done out => some out

def Instruction.exec (m : Store) (rand : Bool) : Instruction → State
  | .halt => .done m.output
  | .jump i => .live i m
  | .push s b i => .live i (m.write (b :: m.read s) s)
  | .pop s e i =>
      match m.read s with
      | [] => .live e m
      | b :: bs => .live (i + b.toNat) (m.write bs s)
  | .coin i => .live (i + rand.toNat) m

namespace Program

def step (P : Program) : State → Bool → State
  | .live pc m, rand => (P.code.getD pc .halt).exec m rand
  | .done out, _ => .done out

def trace (P : Program) (start : State) (coins : Bits) : State :=
  coins.foldl P.step start

/-- A concrete execution. None records that the available transitions
were exhausted before the machine halted. -/
def run (P : Program) (input coins : Bits) : Option Bits :=
  (P.trace (initial input) coins).result

def HaltsWithin (P : Program) (input : Bits) (fuel : Nat) : Prop :=
  ∀ coins : Bits, coins.length = fuel → ∃ out, P.run input coins = some out

variable {P : Program} {input coins out : Bits} {m n : Nat}

theorem trace_append (P : Program) (s : State) (u v : Bits) :
    P.trace s (u ++ v) = P.trace (P.trace s u) v := List.foldl_append

@[simp] theorem trace_done (P : Program) (out coins : Bits) :
    P.trace (.done out) coins = .done out := by
  induction coins with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem run_append (h : P.run input coins = some out) (more : Bits) :
    P.run input (coins ++ more) = some out := by
  unfold run at *
  rw [trace_append]
  cases hc : P.trace (initial input) coins with
  | live i s => rw [hc] at h; contradiction
  | done z => rw [hc] at h; rw [trace_done]; exact h

theorem HaltsWithin.mono (h : P.HaltsWithin input m) (hle : m ≤ n) :
    P.HaltsWithin input n := by
  intro coins hlen
  obtain ⟨out, ho⟩ := h (coins.take m) (by simp [hlen, Nat.min_eq_left hle])
  exact ⟨out, by simpa only [List.take_append_drop] using run_append ho (coins.drop m)⟩

/-- Describing the same bound by arbitrary long tapes avoids any assumption
that the run consumes every bit before halting. -/
theorem haltsWithin_iff :
    P.HaltsWithin input n ↔
      ∀ coins : Bits, n ≤ coins.length → ∃ out, P.run input coins = some out :=
  ⟨fun h c hc => h.mono hc c rfl, fun h c hc => h c (Nat.le_of_eq hc.symm)⟩

private def written : State → Nat
  | .done z => z.length + 1
  | .live _ s => s.output.length

private theorem written_step (P : Program) (s : State) (b : Bool) :
    written (P.step s b) ≤ written s + 1 := by
  cases s with
  | done => exact Nat.le_succ _
  | live pc t =>
    rw [step]
    cases P.code.getD pc .halt with
    | halt => exact Nat.le_refl _
    | jump | coin => exact Nat.le_succ _
    | push a v j => cases a <;> simp [Instruction.exec, Store.write, Store.read, written]
    | pop a e j =>
      simp only [Instruction.exec]
      split
      · exact Nat.le_succ _
      · rename_i v vs h
        cases a <;> simp [Store.write, Store.read, written] at *
        simp [h]
        omega

private theorem written_trace (P : Program) (s : State) (c : Bits) :
    written (P.trace s c) ≤ written s + c.length := by
  induction c generalizing s with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    have h := Nat.le_trans (ih (P.step s b)) (Nat.add_le_add_right (written_step P s b) bs.length)
    rw [Nat.add_assoc, Nat.add_comm 1] at h
    exact h

/-- Each output bit costs a push and the halt costs one final transition. -/
theorem output_length_lt (h : P.run input coins = some out) : out.length < coins.length := by
  have hn := written_trace P (initial input) coins
  unfold run at h
  cases hc : P.trace (initial input) coins <;> rw [hc] at h hn
  · contradiction
  · simp only [State.result, Option.some.injEq] at h
    subst out
    simpa only [initial, written, List.length_nil, Nat.zero_add] using hn

theorem output_length_le (h : P.run input coins = some out) : out.length ≤ coins.length :=
  Nat.le_of_lt (output_length_lt h)

end Program

/-- The uniform sample space. -/
def words : Nat → List Bits
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

@[simp] theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

@[simp] theorem mem_words {c : Bits} {n : Nat} : c ∈ words n ↔ c.length = n := by
  induction n generalizing c with
  | zero => simp [words]
  | succ n ih =>
    cases c with
    | nil => simp [words]
    | cons b bs => cases b <;> simp [words, ih]

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have h (b : Bool) : ((words n).map (b :: ·)).Nodup :=
      List.Pairwise.map _ (fun _ _ hne he => hne (List.cons.inj he).2) ih
    rw [words, List.nodup_append]
    refine ⟨h _, h _, ?_⟩
    intro x hx y hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    simp


/-- The arbitrary postcondition is confined to the specification. In
particular no machine instruction can invoke a test of this form. -/
noncomputable def failed (ok : Bits → Prop) (r : Option Bits) : Bool := by
  classical
  exact decide (¬ ∃ out, r = some out ∧ ok out)

@[simp] theorem failed_iff (ok : Bits → Prop) (r : Option Bits) :
    failed ok r = true ↔ ¬ ∃ out, r = some out ∧ ok out := by
  simp [failed]

namespace Program
noncomputable section

def failuresFrom (P : Program) (s : State) (ok : Bits → Prop) (fuel : Nat) : List Bits :=
  (words fuel).filter fun u => failed ok (P.trace s u).result

def failures (P : Program) (input : Bits) (ok : Bits → Prop) (fuel : Nat) : List Bits :=
  P.failuresFrom (initial input) ok fuel

def badFrom (P : Program) (s : State) (ok : Bits → Prop) (fuel : Nat) : Rat :=
  ((P.failuresFrom s ok fuel).length : Rat) / ((2^fuel : Nat) : Rat)

/-- Failure probability in a uniform length-fuel experiment, counting both
incorrect returns and timeouts. -/
def bad (P : Program) (input : Bits) (ok : Bits → Prop) (fuel : Nat) : Rat :=
  P.badFrom (initial input) ok fuel

theorem bad_eq (P : Program) (input : Bits) (ok : Bits → Prop) (fuel : Nat) :
    P.bad input ok fuel =
      ((P.failures input ok fuel).length : Rat) / ((2^fuel : Nat) : Rat) := rfl

variable {P : Program} {input coins : Bits} {ok : Bits → Prop} {m n : Nat}

@[simp] theorem mem_failures :
    coins ∈ P.failures input ok n ↔
      coins.length = n ∧ ¬ ∃ out, P.run input coins = some out ∧ ok out := by
  simp [failures, failuresFrom, run]

theorem failures_nodup (P : Program) (input : Bits) (ok : Bits → Prop) (fuel : Nat) :
    (P.failures input ok fuel).Nodup := (words_nodup fuel).filter _

theorem failuresFrom_succ (P : Program) (s : State) (ok : Bits → Prop) (n : Nat) :
    (P.failuresFrom s ok (n+1)).length =
      (P.failuresFrom (P.step s false) ok n).length +
      (P.failuresFrom (P.step s true) ok n).length := by
  simp only [failuresFrom, words, List.filter_append, List.length_append,
    List.filter_map, List.length_map]
  rfl

/-- Each transition averages the two successor risks, including when they
coincide. This follows from the exact word counts. -/
theorem badFrom_succ (P : Program) (s : State) (ok : Bits → Prop) (n : Nat) :
    P.badFrom s ok (n+1) =
      (P.badFrom (P.step s false) ok n + P.badFrom (P.step s true) ok n) / 2 := by
  simp only [badFrom, failuresFrom_succ, Nat.pow_succ, Rat.natCast_add, Rat.natCast_mul,
    show ((2 : Nat) : Rat) = 2 by rfl, Rat.div_def, Rat.inv_mul_rev]
  grind

private theorem pow_pos (n : Nat) : 0 < ((2^n : Nat) : Rat) :=
  Rat.natCast_pos.mpr (Nat.pow_pos (by decide))

theorem badFrom_bounds (P : Program) (s : State) (ok : Bits → Prop) (n : Nat) :
    0 ≤ P.badFrom s ok n ∧ P.badFrom s ok n ≤ 1 := by
  have h := pow_pos n
  constructor
  · rw [badFrom, ← Rat.not_lt, Rat.div_lt_iff h, Rat.zero_mul, Rat.not_lt]
    exact Rat.natCast_nonneg
  · rw [badFrom, ← Rat.not_lt, Rat.lt_div_iff h, Rat.one_mul, Rat.not_lt,
      Rat.natCast_le_natCast, failuresFrom]
    exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (words_length n))

theorem bad_bounds (P : Program) (input : Bits) (ok : Bits → Prop) (n : Nat) :
    0 ≤ P.bad input ok n ∧ P.bad input ok n ≤ 1 :=
  P.badFrom_bounds _ _ _

theorem badFrom_live_zero (P : Program) (i : Nat) (a : Store) (ok : Bits → Prop) :
    P.badFrom (.live i a) ok 0 = 1 := by
  have hf : failed ok none = true := by simp
  have he : (P.failuresFrom (.live i a) ok 0).length = 1 := by
    simp [failuresFrom, words, trace, State.result, hf]
  rw [badFrom, he]
  have h := Rat.mul_div_cancel (a := 1) (Rat.ne_of_gt (pow_pos 0))
  rw [Rat.one_mul] at h
  exact h

theorem bad_zero_fuel (P : Program) (input : Bits) (ok : Bits → Prop) :
    P.bad input ok 0 = 1 := P.badFrom_live_zero 0 ⟨input, [], [], []⟩ ok

theorem bad_eq_zero_iff : P.bad input ok n = 0 ↔
    ∀ c : Bits, c.length = n → ∃ out, P.run input c = some out ∧ ok out := by
  have he : P.bad input ok n = 0 ↔ (P.failures input ok n).length = 0 := by
    rw [bad_eq]
    constructor
    · intro h
      have h' := congrArg (· * ((2^n : Nat) : Rat)) h
      dsimp only at h'
      rw [Rat.div_mul_cancel (Rat.ne_of_gt (pow_pos n)), Rat.zero_mul] at h'
      exact Rat.natCast_inj.mp h'
    · intro h
      rw [h, Rat.div_def]
      exact Rat.zero_mul _
  rw [he, List.length_eq_zero_iff, failures, failuresFrom, List.filter_eq_nil_iff]
  simp [run]

theorem haltsWithin_iff_bad_eq_zero : P.HaltsWithin input n ↔ P.bad input (fun _ => True) n = 0 := by
  simp [bad_eq_zero_iff, HaltsWithin]


private theorem div_mono {x y z : Rat} (h : x ≤ y) (hz : 0 < z) : x/z ≤ y/z := by
  apply Rat.le_of_mul_le_mul_right _ hz
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hz), Rat.div_mul_cancel (Rat.ne_of_gt hz)]
  exact h

private theorem mean_self (x : Rat) : (x+x)/2 = x := by
  rw [show x+x = x*2 by grind, Rat.mul_div_cancel (by decide)]

private theorem badFrom_succ_le (P : Program) (s : State) (ok : Bits → Prop) (n : Nat) :
    P.badFrom s ok (n+1) ≤ P.badFrom s ok n := by
  induction n generalizing s with
  | zero =>
    cases s with
    | done z =>
      rw [badFrom_succ, step, step, mean_self]
      exact Rat.le_refl
    | live i a =>
      rw [badFrom_live_zero]
      exact (P.badFrom_bounds _ _ _).2
  | succ n ih =>
    rw [badFrom_succ, badFrom_succ P s ok n]
    exact div_mono (Rat.le_trans (Rat.add_le_add_right.mpr (ih _))
      (Rat.add_le_add_left.mpr (ih _))) (by decide)

/-- Increasing the cap cannot create a failed execution. -/
theorem bad_mono (P : Program) (input : Bits) (ok : Bits → Prop) (h : m ≤ n) :
    P.bad input ok n ≤ P.bad input ok m := by
  induction h with
  | refl => exact Rat.le_refl
  | step _ ih => exact Rat.le_trans (P.badFrom_succ_le _ _ _) ih

private theorem badFrom_succ_eq {s : State}
    (h : ∀ coins : Bits, coins.length = n → ∃ out, (P.trace s coins).result = some out) :
    P.badFrom s ok (n+1) = P.badFrom s ok n := by
  induction n generalizing s with
  | zero =>
    obtain ⟨out, he⟩ := h [] rfl
    cases s with
    | live => contradiction
    | done z => rw [badFrom_succ, step, step, mean_self]
  | succ n ih =>
    have hs (b : Bool) (c : Bits) (hc : c.length = n) :
        ∃ out, (P.trace (P.step s b) c).result = some out :=
      h (b :: c) (by simp [hc])
    rw [badFrom_succ, badFrom_succ P s ok n, ih (hs false), ih (hs true)]

/-- Once every path halts, all larger caps give exactly the same risk. -/
theorem HaltsWithin.bad_eq (h : P.HaltsWithin input m) (ok : Bits → Prop) (hle : m ≤ n) :
    P.bad input ok n = P.bad input ok m := by
  induction hle with
  | refl => rfl
  | step hle ih => exact (badFrom_succ_eq (P := P) (s := initial input) (ok := ok)
      (h.mono hle)).trans ih

private theorem filter_mono {p q : Bits → Bool} (h : ∀ c, p c = true → q c = true)
    (xs : List Bits) : (xs.filter p).length ≤ (xs.filter q).length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    by_cases hp : p c = true
    · rw [List.filter_cons_of_pos hp, List.filter_cons_of_pos (h c hp)]
      exact Nat.succ_le_succ ih
    · rw [List.filter_cons_of_neg hp]
      by_cases hq : q c = true
      · rw [List.filter_cons_of_pos hq]
        exact Nat.le_succ_of_le ih
      · rw [List.filter_cons_of_neg hq]
        exact ih

/-- A weaker output condition incurs at most the failure risk of the
stronger condition. -/
theorem bad_weaken (P : Program) (input : Bits) (n : Nat) {ok' : Bits → Prop}
    (h : ∀ out, ok out → ok' out) : P.bad input ok' n ≤ P.bad input ok n := by
  rw [bad_eq, bad_eq]
  apply div_mono _ (pow_pos n)
  apply Rat.natCast_le_natCast.mpr
  unfold failures failuresFrom
  apply filter_mono
  intro c hc
  rw [failed_iff] at hc ⊢
  rintro ⟨out, he, ho⟩
  exact hc ⟨out, he, h _ ho⟩

/-- Strictly positive success probability guarantees a concrete successful
word, and every successful word has positive probability. -/
theorem bad_lt_one_iff :
    P.bad input ok n < 1 ↔
      ∃ c : Bits, c.length = n ∧ ∃ out, P.run input c = some out ∧ ok out := by
  have h : (P.failures input ok n).length ≤ (words n).length :=
    List.length_filter_le _ _
  rw [bad_eq, Rat.div_lt_iff (pow_pos n), Rat.one_mul, Rat.natCast_lt_natCast,
    ← words_length n, show (P.failures input ok n).length < (words n).length ↔
      ¬ (P.failures input ok n).length = (words n).length by omega,
    failures, failuresFrom, List.length_filter_eq_length_iff]
  simp [run]

/-- Partial correctness over all finite paths, regardless of the cap. -/
def Correct (P : Program) (input : Bits) (ok : Bits → Prop) : Prop :=
  ∀ c out, P.run input c = some out → ok out

theorem bad_zero_iff_correct :
    P.bad input ok n = 0 ↔ P.HaltsWithin input n ∧ P.Correct input ok := by
  constructor
  · intro h
    refine ⟨fun c hc => ?_, fun c out hc => ?_⟩
    · obtain ⟨out, he, _⟩ := bad_eq_zero_iff.mp h c hc
      exact ⟨out, he⟩
    · have hz : P.bad input ok (c.length+n) = 0 :=
        Rat.le_antisymm (Rat.le_trans (P.bad_mono input ok (Nat.le_add_left _ _))
          (by rw [h]; exact Rat.le_refl)) (P.bad_bounds input ok _).1
      obtain ⟨z, he, ho⟩ := bad_eq_zero_iff.mp hz (c ++ List.replicate n false) (by simp)
      rw [run_append hc] at he
      exact (Option.some.inj he).symm ▸ ho
  · rintro ⟨hh, hc⟩
    apply bad_eq_zero_iff.mpr
    intro c h
    obtain ⟨out, he⟩ := hh c h
    exact ⟨out, he, hc c out he⟩

end

/-- Exhaustive evaluator for a decidable output test. This evaluates the
specification externally and is not part of a program's step budget. -/
def rejected (P : Program) (input : Bits) (test : Bits → Bool) (fuel : Nat) : List Bits :=
  (words fuel).filter fun c => !(P.run input c).any test

def risk (P : Program) (input : Bits) (test : Bits → Bool) (fuel : Nat) : Rat :=
  ((P.rejected input test fuel).length : Rat) / ((2^fuel : Nat) : Rat)

theorem failures_eq_rejected (P : Program) (input : Bits) (test : Bits → Bool) (fuel : Nat) :
    P.failures input (fun out => test out = true) fuel = P.rejected input test fuel := by
  unfold failures failuresFrom rejected
  apply List.filter_congr
  intro c _
  change failed _ (P.run input c) = _
  rw [Bool.eq_iff_iff, failed_iff, ← Option.any_eq_true]
  simp

theorem bad_eq_risk (P : Program) (input : Bits) (test : Bits → Bool) (fuel : Nat) :
    P.bad input (fun out => test out = true) fuel = P.risk input test fuel := by
  rw [bad_eq, failures_eq_rejected]
  rfl

end Program

/-- A fair-bit example, using three transitions on both paths. -/
def toss : Program :=
  ⟨[.coin 1, .push .output false 3, .push .output true 3, .halt]⟩

theorem toss_run (input : Bits) (b c d : Bool) :
    toss.run input [b,c,d] = some [b] := by
  cases b <;> rfl

theorem toss_halts (input : Bits) : toss.HaltsWithin input 3 := by
  intro c h
  match c with
  | [a,b,d] => exact ⟨_, toss_run input a b d⟩
  | [] | [_] | [_,_] | _ :: _ :: _ :: _ :: _ => simp at h

theorem toss_risk (input : Bits) :
    toss.bad input (fun out => out = [true]) 3 = 1/2 := by
  let test := fun out : Bits => out == [true]
  have he : (fun out : Bits => out = [true]) = (fun out => test out = true) := by
    funext out
    simp [test]
  rw [he, Program.bad_eq_risk, Program.risk]
  have hc : (toss.rejected input test 3).length = 4 := by rfl
  rw [hc, show (2^3 : Nat) = 2*4 by decide, Rat.natCast_mul,
    Rat.div_def, Rat.inv_mul_rev, Rat.div_def]
  have h := Rat.mul_inv_cancel ((4 : Nat) : Rat) (Rat.ne_of_gt (Rat.natCast_pos.mpr (by decide)))
  rw [← Rat.mul_assoc, h]
  rfl

theorem toss_timeout (input : Bits) (ok : Bits → Prop) : toss.bad input ok 2 = 1 := by
  have hc : (toss.failures input ok 2).length = 2^2 := by
    have hf : failed ok none = true := by simp
    have hh : (toss.failures input ok 2) = words 2 := by
      apply List.filter_eq_self.mpr
      intro c h
      have hl := mem_words.mp h
      match c with
      | [a,b] => cases a <;> exact hf
      | [] | [_] | _ :: _ :: _ :: _ => simp at hl
    rw [hh, words_length]
  rw [Program.bad_eq, hc]
  have h := Rat.mul_div_cancel (a := 1) (Rat.ne_of_gt (Rat.natCast_pos.mpr
    (show 0 < 2^2 by decide)))
  rw [Rat.one_mul] at h
  exact h

end IP.BitMachine
