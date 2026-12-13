import IPGeometry.GaussianRun
import IPGeometry.Precision

/-!
# Gaussian fiber weights, Theorem 1.1

Read downwards from Goal. The proof reduces the global statement to
realizing the Gaussian transitions and local work estimates on a machine.
No inhabitant of that implementation problem is asserted here.
-/

namespace IPGeometry.GaussianMain

open IP IP.BitMachine IPGeometry.GaussianTree IPGeometry.GaussianExecution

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
  allocation : ∀ {k t}, schedule k t → Runtime.Allocation k t := by
    rintro k tree ⟨N, pos, calls, controlled⟩
    exact .fixed pos calls controlled

  correct (cfg : Parameters) (a b n k : ℕ) : Policy.Exact (Decision cfg a b n k) := by
    rintro rows B answer w ⟨t, s, _, certificate, _⟩
    exact certificate.exact

  cost (cfg : Parameters) (a b n k : ℕ) :
      Policy.Priced (Decision cfg a b n k) (baseExponent cfg+a) (basePoly cfg+b) k := by
    rintro rows B answer w ⟨t, s, rfl, _, _, initial, run, localWork⟩
    have root : t.report.phi ≤ 2 := by
      rcases initial with ⟨nonempty, mass⟩ | ⟨_, _, mass⟩
      · rw [mass]
        exact (Relaxation.mass nonempty).2.le
      · rw [mass]
        norm_num
    exact (execution_bound (k := k) (a := a) (b := b) (Nat.le_add_right _ _)
      (QueryScale.relaxed_index_bound cfg rows B) run root localWork).2.2

end IPGeometry.GaussianMain
