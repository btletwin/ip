import IPGeometry.SearchMain
import IPGeometry.PiBounds
import IPGeometry.GaussianMetric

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

namespace GaussianSmoke

open GaussianTest GaussianMetric

private def unitGram : PSD.Input 2 := ![![1,0], ![0,1]]
private def zeroPivot : PSD.Input 2 := ![![0,1], ![1,2]]
private def positivePivot : PSD.Input 2 := ![![2,2], ![2,1]]
private def coordinates (v : Coordinates 2) := (v 0, v 1)

#guard (direction (m := 0) (fun _ _ => 0)).isNone
#guard (test unitGram unitGram (2/3)).isNone
#guard (test zeroPivot unitGram 0).map coordinates == some (-3/2, 1)
#guard (test positivePivot unitGram 0).map coordinates == some (-1, 1)

-- The first block passes. The second returns (-1,1), whose stretch by
-- two has Gram matrix [[5/2,-3/2],[-3/2,5/2]]. The mesh adds 1/8 I.
private def stepResult :=
  next (rank := fun _ : Bool => 2) (fun b => match b with
    | false => unitGram | true => positivePivot) (fun _ => unitGram)
    (fun _ => 0) (fun _ w => w) 4 unitGram 1 [false,true]

#guard stepResult.map (fun ⟨i, w, g⟩ => (i, coordinates w, g 0 0, g 0 1, g 1 0, g 1 1)) ==
  some (true, (-1,1), 21/8, -3/2, -3/2, 21/8)

end GaussianSmoke
