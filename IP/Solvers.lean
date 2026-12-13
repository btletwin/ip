import IP.GaussianMain
import IP.MultipleRecursionMain

/-!
The two concrete procedures on unrestricted rational systems. Both produce
an optimal integer point, an infeasibility verdict, or a base point and an
integer direction witnessing unboundedness. The query counts include all
coordinate recovery calls and the separate search for an improving direction.
-/

namespace IP

variable {n : Nat}

theorem agreement (p : Rational.System n) : Gaussian.feasible p = Nested.feasible p :=
  Bool.eq_iff_iff.mpr ((Gaussian.feasible_iff p).trans (Nested.feasible_iff p).symm)

/-- Unconditional correctness for both maximizers. -/
theorem solvers_correct (p : Rational.System n) (c : Rational.Coeff n) :
    Rational.Correct p c (Gaussian.solve p c) ∧ Rational.Correct p c (Nested.solve p c) :=
  ⟨Gaussian.correct p c, Nested.correct p c⟩

end IP
