import IPGeometry.Compute
import IPGeometry.DualMove
import IPGeometry.Inverse
import IPGeometry.Attainment

/-!
# Shared lattice-search primitive for both algorithms

The executable functions take the entries of the dual basis, a move
budget J, a confidence index k and a coin word. Read 'value_bound' and
'main' first, then follow the estimates to ValueMain and Compute.
The program enumerates all grid forms and a box of lattice translations.
These theorems bound failure probability and coin count, not bit time.
-/

namespace IPGeometry.Search

open IPGeometry.Forms IPGeometry.Estimator
open IPGeometry.RationalCost (Entries inverse inverse_spec)
open IP.LatticeSearch (Move moves pick)
open IP.BitMachine (Bits)

variable {m : ℕ}

def valueEstimate (A : Entries m) (J k : ℕ) (w : Bits) : ℚ :=
  compute (denom J) A (inverse A) (Sampling.decode (trials m J k) m (precision J) w)

def chooseMove (A : Entries m) (J k : ℕ) (w : Bits) : Option (Move m) :=
  pick fun a => valueEstimate (DualMove.columns a A) J (k+m) w

variable {e : DualMove.Basis m} {A : Entries m} (hm : 0 < m)
    (hA : ∀ i j, e i j = (A i j : ℝ))

include hm hA
/-- A fixed-length, executable experiment on the input dual basis. -/
theorem value_bound (J k : ℕ) :
    (Sampling.rejects (coinCount m J k)
      (fun w => ¬ Within e J (valueEstimate A J k w))).length * 2^k ≤
        2^(coinCount m J k) := by
  simp only [valueEstimate, compute_spec hm hA (inverse_spec hA)]
  exact Estimator.main e hm ⟨A,hA⟩ J k

/-- The selected candidate is compared to every other index-two move. -/
def Good (e : DualMove.Basis m) (J : ℕ) (out : Option (Move m)) : Prop :=
  ∃ a ∈ moves m, out = some a ∧ ∀ b ∈ moves m,
    RealSelection.factor J * fullValue (DualMove.family e b) ≤ fullValue (DualMove.family e a)

/-- Failure count for the executable selector including all the value
estimates, with no accuracy or nearest-vector oracle in the hypotheses. -/
theorem main (J k : ℕ) :
    (Sampling.rejects (coinCount m J (k+m))
      (fun w => ¬ Good e J (chooseMove A J k w))).length * 2^k ≤
        2^(coinCount m J (k+m)) := by
  let he := DualMove.family_rational (e := e) ⟨A,hA⟩
  have eq (w : Bits) :
      chooseMove A J k w =
        pick (choices (DualMove.family e) hm he J k
          (Sampling.decode (trials m J (k+m)) m (precision J) w)) := by
    apply congrArg pick
    funext a
    exact compute_spec hm (DualMove.columns_cast a hA)
      (inverse_spec (DualMove.columns_cast a hA)) J _
  simp only [eq]
  exact selection (DualMove.family e) hm he J k

end IPGeometry.Search
