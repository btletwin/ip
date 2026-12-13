import IP.Recovery

namespace IP

variable {n : Nat}

/-- These costs charge calls and the size of their inputs, with a separate
account for each implementation. -/
def Guarantees (p : Rational.System n) (c : Rational.Coeff n)
    (result : Recovery.Result (Answer n)) : Prop :=
  let L := BitSize.input p c
  Rational.Correct p c result.answer ∧
    result.calls = 3 + 2*L + 2*n*(L+1) ∧
    result.maxBits ≤ Recovery.queryBudget L

end IP
