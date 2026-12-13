import IPGeometry.MultipleRecursionRun
import IPGeometry.Precision
import IPGeometry.QueryScale

/-!
# Multiple recursion by nested projections, Theorem 1.2

Read downwards from Goal. The proof reduces the global statement to
realizing the level transitions and local work estimates on a machine.
No inhabitant of that implementation problem is asserted here.
-/

namespace IPGeometry.MultipleRecursionMain

open IP IP.BitMachine IPGeometry.Nested IPGeometry.NestedExecution

/-- Full target, including existence of one uniform program. -/
def Goal : Prop := ∃ P : Program, Implements P ∧ Precision.Solves P

/-- Verified part of the proof. The three subordinate arguments give
the local failure schedule, integer soundness, and the price of a whole
decision tree. The reduction then composes all adaptive queries. -/
theorem reduction {P : Program} (implementation : Implements P) : Precision.Solves P := by
  obtain ⟨cfg, a, b, machine⟩ := implementation
  apply Precision.of_dyadic
  exact Runtime.assemble allocation (correct cfg a b) (cost cfg a b) machine
where
  allocation : ∀ {k t}, schedule k t → Runtime.Allocation k t :=
    fun h => .adaptive h

  correct (cfg : Params) (a b n k : ℕ) : Policy.Exact (Decision cfg a b n k) := by
    rintro rows B answer w ⟨t, _, certificate, _⟩
    exact certificate.exact

  cost (cfg : Params) (a b n k : ℕ) :
      Policy.Priced (Decision cfg a b n k) (baseExponent cfg+2+a) (b+2) k := by
    rintro rows B answer w ⟨t, rfl, _, run, proper, top, localWork⟩
    have width : ((2*B+2 : ℕ) : ℝ) ≤ (2 : ℝ)^(n+Recovery.queryBits rows B) := by
      exact_mod_cast QueryScale.width_bound rows B
    have root := top.trans (pow_le_pow_left₀ (Nat.cast_nonneg _) width n)
    exact (execution_bound (k := k) (a := a) (b := b) run proper root localWork).2.2

end IPGeometry.MultipleRecursionMain
