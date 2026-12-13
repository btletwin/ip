import IPGeometry.PhaseMain
import IPGeometry.IntegralStart

/-!
# Shared lattice phase on an integer basis

The input contains only the basis entries, the requested confidence
index, and a word of the computed length. No bound on the basis,
minimum separation, or estimate accuracy is supplied by the caller.
-/

open IPGeometry.DualMove IPGeometry.Forms
open IPGeometry.Sampling (rejects)
open IPGeometry.RationalCost (Entries)
open IP.BitMachine (Bits)

namespace IPGeometry.Search

variable {m : ℕ}

def inputBits (A : Fin m → Fin m → ℤ) (k : ℕ) : ℕ :=
  phaseBits m (lengthBits A) k

def integerEndpoint (A : Fin m → Fin m → ℤ) (k : ℕ) (w : Bits) : Entries m :=
  endpoint (dualTable A) (lengthBits A) k w

theorem integer_phase {d : Basis m} (hm : 0 < m) (A : Fin m → Fin m → ℤ)
    (hd : ∀ i j, d i j = (A i j:ℝ)) (k : ℕ) :
    (rejects (inputBits A k) (fun w =>
      ¬ PhaseResult (dualTable A) (dualBasis d) (lengthBits A) k w)).length * 2^k ≤
      2^inputBits A k := by
  obtain ⟨ha,he,hl⟩ := integer_start hm A hd
  exact phase (L := lengthBits A) hm ha he hl k

theorem inputBits_bound (A : Fin m → Fin m → ℤ) (k : ℕ) :
    let i := rounds m (lengthBits A)
    inputBits A k ≤ i*(2^35*(m+i+(k+(i+1))+2)^7) :=
  phaseBits_bound m (lengthBits A) k

end IPGeometry.Search
