import IPGeometry.GaussianMain
import IPGeometry.MultipleRecursionMain
import IPGeometry.CoveringMain
import IPGeometry.SearchMain
import IPGeometry.PhaseSaturation
import IPGeometry.SectionDensity
import IPGeometry.GaussianProfile
import IPGeometry.PrimitiveBasis
import IPGeometry.FiberSize
import IPGeometry.NestedCuts
import IPGeometry.SampleSize
import IPGeometry.PhasePrefix
import IPGeometry.Acceptance
import IPGeometry.CountingBranch
import IPGeometry.InteriorRadius
import IPGeometry.RelaxationSize
import IPGeometry.Root
import IPGeometry.Rounding
import IPGeometry.Exposure
import IPGeometry.Transfer
import IPGeometry.Energy
import IPGeometry.Lift
import IPGeometry.Nested
import IPGeometry.Sections
import IPGeometry.Vanishing

/-!
# Integer programming in single-exponential time

Start at Goal, then follow the two proofs into GaussianMain and
MultipleRecursionMain. The runtime claim is Precision.Solves. Its
quantifiers range over all dimensions, rational inputs and real error
tolerances. Both existential implementation problems remain open.

The independent unconditional theorems for the two exact coordinate
solvers are in the root package, beginning at IP.main. The shared
executable value estimator and index-two selector begin at Search.main.
-/

namespace IPGeometry

/-- Requested pair of existence statements. This is a specification. -/
def Goal : Prop := GaussianMain.Goal ∧ MultipleRecursionMain.Goal

/-- The two remaining construction problems. Each requires a finite
program, bounds on node costs and reduction overhead, a deadline for
failed histories and a local error allocation. -/
def Constructions : Prop :=
  (∃ P, GaussianMain.Implements P) ∧ (∃ P, MultipleRecursionMain.Implements P)

/-- The remaining construction problems suffice for the two full bounds. -/
theorem reduction (h : Constructions) : Goal := by
  obtain ⟨⟨gaussian, g⟩, ⟨multiple, m⟩⟩ := h
  constructor
  · exact ⟨gaussian, g, GaussianMain.reduction g⟩
  · exact ⟨multiple, m, MultipleRecursionMain.reduction m⟩

/-- Geometric prerequisites from the drafts. These are separate
mathematical problems. See CoveringMain.lean for the small dimensions. -/
def CoveringGoals : Prop := CoveringProblems.Averaged ∧ CoveringProblems.Stable

theorem covering_reduction : CoveringGoals ↔
    (∀ n ≥ 2, CoveringProblems.AveragedAt n) ∧
      (∃ G ≥ 1, ∀ n ≥ 2, CoveringProblems.StableAt G n) :=
  and_congr CoveringProblems.averaged_iff CoveringProblems.stable_iff

end IPGeometry
