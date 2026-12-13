import IP.Solvers
import IP.Runtime
import IP.Certificates
import IP.Cover
import IP.Risk
import IP.GaussianCost
import IP.NestedScale
import IP.LatticeSearch
import IP.LatticeFiber
import IP.Transfer
import IP.NestedCuts
import IP.ProjectionSize

/-!
Top-level theorem for the two exact rational solvers. Follow each
conjunct into GaussianMain or MultipleRecursionMain, then into the
reduction and the corresponding bounded search.
-/

namespace IP

variable {n : Nat}

theorem main (p : Rational.System n) (c : Rational.Coeff n) :
    Guarantees p c (Recovery.run Gaussian.decideBox p c) ∧
    Guarantees p c (Recovery.run Nested.decideBox p c) :=
  ⟨Gaussian.main p c, Nested.main p c⟩

/-- Both answer packets certify feasibility, witness recovery and
maximization, including detection of an improving integer ray. -/
theorem answers (p : Rational.System n) (c : Rational.Coeff n) :
    (Gaussian.solve p c).Spec p c ∧ (Nested.solve p c).Spec p c := by
  obtain ⟨g,m⟩ := main p c
  exact ⟨Answer.spec_iff.mpr g.1, Answer.spec_iff.mpr m.1⟩

end IP
