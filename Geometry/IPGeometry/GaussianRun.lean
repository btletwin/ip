import IP.Runtime
import IP.Certificates
import IPGeometry.GaussianExecution
import IPGeometry.Relaxation
import IPGeometry.QueryScale

/-!
# Local evidence for one Gaussian fiber implementation

The root metric and number of scales are determined by the bounded
integer query. The execution uses real section masses. Integer branch
certificates and charges refer to the same finite recursion tree.
-/

namespace IPGeometry.GaussianMain

open IP IP.BitMachine IPGeometry.GaussianTree IPGeometry.GaussianExecution

/-- An empty relaxation stops immediately. Charge it one unit of mass.
For a nonempty body the initial mass is its actual Gaussian integral. -/
def Initial {n : ℕ} (rows : IP.System n) (B : ℕ) (t : Tree) : Prop :=
  ((Relaxation.body rows B).Nonempty ∧ t.report.phi = wills (Relaxation.body rows B)) ∨
  (Relaxation.body rows B = ∅ ∧ t.children = [] ∧ t.report.phi = 1)

/-- Per-query evidence. The determinant and mass changes are local.
The sum of the charges will be bounded in GaussianMain.lean. -/
def Decision (cfg : Parameters) (a b : ℕ) : Runtime.Family :=
  fun n k rows B answer work =>
    let L := n + Recovery.queryBits rows B
    let J := QueryScale.index cfg n (B+1)
    ∃ (t : Tree) (s : GaussianTree.State (atSize cfg n J)),
      work = t.work ∧
      Certificates.Certified Tree.children rows B t answer ∧
      s.hidden = n ∧ Initial rows B t ∧
      GaussianExecution.Valid s t ∧
      Priced ((2 : ℝ)^(a*n) * ((L+k+2 : ℕ) : ℝ)^b) t

def schedule (k : ℕ) (tree : Risk.Tree) : Prop :=
  ∃ N : ℕ, 0 < N ∧ tree.calls ≤ N ∧
    Risk.Controlled (Risk.fixed (Risk.dyadic k) N) 0 tree

/-- Open implementation problem. All analytic and computational
constants must be uniform over the dimension and input. -/
def Implements (P : Program) : Prop :=
  ∃ (cfg : Parameters) (a b : ℕ),
    Runtime.Simulates schedule (Decision cfg a b) P (baseExponent cfg+a) (basePoly cfg+b)

end IPGeometry.GaussianMain
