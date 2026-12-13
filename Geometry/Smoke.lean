import IPGeometry.SearchMain
import IPGeometry.PiBounds

/-! Small executable checks, independent of the proof audit. -/

open IPGeometry IPGeometry.RationalCost

namespace SearchSmoke

def unitLine : Entries 1 := fun _ _ => 1
def plane : Entries 2 := fun i j => (Pi.single i 1 : Fin 2 → ℚ) j
def ones : Entries 2 := fun _ _ => 1
def samplePoint : Fin 1 → Fin 1 → Fin 3 := fun _ _ => 2
def pivot : IP.LatticeSearch.Move 2 := ⟨fun _ => 1,0⟩

#guard PSD.check ones
#guard !PSD.check (fun i j : Fin 2 => (1 : ℚ) - plane i j)
#guard !PSD.regularTest 4 ones
#guard PSD.regularTest 4 (fun i j : Fin 2 => plane i j / 2)
#guard PSD.regularTest 4 unitLine
#guard !PSD.regularTest 4 (fun _ _ : Fin 1 => (2 : ℚ))
#guard Sampling.decode 1 2 2 [true,false,false,true] 0 0 == 1
#guard Sampling.decode 1 2 2 [true,false,false,true] 0 1 == 2
#guard DualMove.columns pivot plane 0 1 == -1/2
#guard DualMove.primalUpdate plane pivot 1 0 == 1
#guard inverse (DualMove.columns pivot plane) 1 0 == 1
#guard minimum 4 unitLine unitLine unitLine (samplePoint 0) == 1/9
#guard Estimator.compute 4 unitLine unitLine samplePoint == 1/9
#guard 3 < PiBounds.estimate 100 ∧ PiBounds.estimate 100 < 22/7

end SearchSmoke
