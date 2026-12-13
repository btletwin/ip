import IP.Runtime
import IP.Certificates
import IPGeometry.NestedExecution

/-!
# Local evidence for one multiple-recursion implementation

The same tree carries the integer certificates, the projection levels,
the section estimates, and the local work. The height is recomputed from
the actual query, including each constraint introduced by recovery.
-/

namespace IPGeometry.NestedExecution

def Tree.children : Tree → List Tree
  | .node _ _ cs => cs

end IPGeometry.NestedExecution

namespace IPGeometry.MultipleRecursionMain

open IP IP.BitMachine
open IP.NestedCost (prices)
open IPGeometry.Nested IPGeometry.NestedExecution

/-- Per-query evidence. No upper bound on the total work occurs here. -/
def Decision (cfg : Params) (a b : ℕ) : Runtime.Family :=
  fun n k rows B answer work =>
    let L := n + Recovery.queryBits rows B
    let h := height n L
    let levels := Finset.range (h + 1)
    ∃ t : Tree,
      work = t.work ∧
      Certificates.Certified Tree.children rows B t answer ∧
      NestedExecution.Valid cfg levels n (IP.NestedCost.root n (prices cfg.G cfg.F 1 h)) t ∧
      (∀ i < h, t.profile.val i = 1) ∧
      t.profile.val h ≤ ((2*B+2 : ℕ) : ℝ)^n ∧
      Priced levels ((2 : ℝ)^(a*n) * ((L+k+2 : ℕ) : ℝ)^b) t

def schedule (k : ℕ) (tree : Risk.Tree) : Prop :=
  Risk.Controlled (Risk.adaptive (Risk.dyadic k)) 0 tree

/-- Open implementation problem. The constants are fixed before seeing
any input, dimension, objective, or error request. -/
def Implements (P : Program) : Prop :=
  ∃ (cfg : Params) (a b : ℕ),
    Runtime.Simulates schedule (Decision cfg a b) P (baseExponent cfg+2+a) (b+2)

end IPGeometry.MultipleRecursionMain
