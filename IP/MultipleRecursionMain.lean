import IP.Guarantees
import IP.Nested

/-!
# Exact optimization by multiple recursion by nested projections

Start at `main`. The first subgoal reduces all three possible answers
to bounded feasibility. The other two track query count and size.
-/

namespace IP.Nested

variable {n : Nat}

theorem main (p : Rational.System n) (c : Rational.Coeff n) :
    Guarantees p c (Recovery.run decideBox p c) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (Recovery.run_correct decideBox bounded p c).1
  · exact Recovery.run_calls _ p c
  · exact Recovery.run_maxBits _ p c
where
  bounded : Recovery.Exact (decideBox (n := n)) := by
    intro rows radius
    exact decideBox_iff

def feasible (p : Rational.System n) : Bool :=
  let q := Rational.clear p
  decideBox q (bound q)

theorem feasible_iff (p : Rational.System n) :
    feasible p = true ↔ ∃ x, Rational.Feasible p x := by
  rw [feasible, decideBox_iff, small_solution]
  simp only [Rational.feasible_iff]

def solve (p : Rational.System n) (c : Rational.Coeff n) : Answer n :=
  (Recovery.run decideBox p c).answer

theorem correct (p : Rational.System n) (c : Rational.Coeff n) :
    Rational.Correct p c (solve p c) :=
  (main p c).1

theorem query_count (p : Rational.System n) (c : Rational.Coeff n) :
    (Recovery.run decideBox p c).calls =
      3 + 2 * BitSize.input p c + 2*n*(BitSize.input p c + 1) :=
  (main p c).2.1

end IP.Nested
