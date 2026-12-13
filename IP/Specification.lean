import IP.BitMachine
import IP.Encoding
import IP.Policy
import IP.Risk

/-!
# What the running-time claim means

One finite program and two natural constants must work in every dimension.
The precision request k is a unary count of bits of accuracy. A real
tolerance is handled in IPGeometry.Precision. An incorrect output includes
every string which is not exactly a canonical certificate.
-/

namespace IP.Runtime

open IP.BitMachine

variable {n : Nat}

def GoodOutput (p : Rational.System n) (c : Rational.Coeff n) (out : Bits) : Prop :=
  ∃ a : Answer n, out = Encoding.output a ∧ Rational.Correct p c a

def Solves (P : Program) : Prop :=
  ∃ A C : Nat, ∀ {n : Nat} (p : Rational.System n) (c : Rational.Coeff n) (k : Nat),
    2 ≤ k →
      let input := Encoding.input p c k
      let time := Policy.price A C n (BitSize.input p c) k
      P.HaltsWithin input time ∧ P.bad input (GoodOutput p c) time ≤ Risk.dyadic k

/-- The unrestricted dyadic problem. The two routes must also exhibit
the recursion that produced the program's certificates. -/
def SingleExponential : Prop := ∃ P, Solves P

end IP.Runtime

namespace IP

variable {n : Nat}

/-- The same packet answers the decision and witness problems. -/
def Answer.witness : Answer n → Option (Point n)
  | .infeasible => none
  | .optimal x | .unbounded x _ => some x

def Answer.decision (a : Answer n) : Bool := a.witness.isSome

def Answer.Spec (a : Answer n) (p : Rational.System n) (c : Rational.Coeff n) : Prop :=
  (a.decision = true ↔ ∃ x, Rational.Feasible p x) ∧
  (∀ x, a.witness = some x → Rational.Feasible p x) ∧
  Rational.Correct p c a

theorem Answer.spec_iff {a : Answer n} {p : Rational.System n} {c : Rational.Coeff n} :
    a.Spec p c ↔ Rational.Correct p c a := by
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · cases a with
    | infeasible => exact ⟨fun z => (by cases z), fun e => False.elim (h e)⟩
    | optimal x => exact ⟨fun _ => ⟨x,h.1⟩, fun _ => rfl⟩
    | unbounded x _ => exact ⟨fun _ => ⟨x,h.1⟩, fun _ => rfl⟩
  · cases a with
    | infeasible => intro _ e; cases e
    | optimal x => intro y e; cases e; exact h.1
    | unbounded x _ => intro y e; cases e; exact h.1

theorem Runtime.goodOutput_iff {p : Rational.System n} {c : Rational.Coeff n}
    {out : BitMachine.Bits} :
    Runtime.GoodOutput p c out ↔
      ∃ a : Answer n, Encoding.decodeOutput out = some ⟨n,a⟩ ∧ a.Spec p c := by
  exact exists_congr fun a => and_congr (Encoding.decodeOutput_iff (t := ⟨n,a⟩)).symm Answer.spec_iff.symm

end IP
