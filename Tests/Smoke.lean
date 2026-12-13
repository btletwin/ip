import IP
import IP.NestedCuts

/-! Concrete regressions. Run with `lake env lean Tests/Smoke.lean`. -/

open IP

namespace Tests

def pair (a b : Rat) : Rational.Coeff 2 := Fin.cases a (fun _ => b)

def box : Rational.System 2 :=
  [⟨pair 1 2, 5⟩, ⟨pair (-1) 0, 0⟩, ⟨pair 0 (-1), 0⟩]

def parity : Rational.System 2 :=
  [⟨pair 2 2, 1⟩, ⟨pair (-2) (-2), -1⟩]

def fractional : Rational.System 1 :=
  [⟨fun _ => 1/3, -1/2⟩, ⟨fun _ => -2, 13/2⟩]

def optimum {n : Nat} : Answer n → Option (List Int)
  | .optimal x => some (List.ofFn x)
  | _ => none

def hasRay {n : Nat} (p : Rational.System n) (c : Rational.Coeff n) : Answer n → Bool
  | .unbounded x d =>
    p.all (fun r => decide (Rational.value r.a x ≤ r.b) && decide (Rational.value r.a d ≤ 0)) &&
      decide (0 < Rational.value c d)
  | _ => false

def impossible {n : Nat} : Answer n → Bool
  | .infeasible => true
  | _ => false

#guard Gaussian.feasible box
#guard Nested.feasible box
#guard !Gaussian.feasible parity
#guard !Nested.feasible parity
#guard impossible (Gaussian.solve parity (pair 0 1))
#guard impossible (Nested.solve parity (pair 0 1))
#guard optimum (Gaussian.solve box (pair 1 3)) == some [1,2]
#guard optimum (Nested.solve box (pair 1 3)) == some [1,2]
#guard optimum (Gaussian.solve fractional (fun _ => 5/2)) == some [-2]
#guard optimum (Nested.solve fractional (fun _ => 5/2)) == some [-2]

def openHalfPlane : Rational.System 2 := [⟨pair 1 2, 5⟩]
#guard hasRay openHalfPlane (pair 1 3) (Gaussian.solve openHalfPlane (pair 1 3))
#guard hasRay openHalfPlane (pair 1 3) (Nested.solve openHalfPlane (pair 1 3))
#guard optimum (Gaussian.solve ([] : Rational.System 0) Fin.elim0) == some []
#guard optimum (Nested.solve ([] : Rational.System 0) Fin.elim0) == some []
#guard !Gaussian.feasible ([⟨Fin.elim0, -1⟩] : Rational.System 0)
#guard !Nested.feasible ([⟨Fin.elim0, -1⟩] : Rational.System 0)

-- These two checks use an interval too large to materialize.
def wide : System 1 := [⟨fun _ => -1, -(2^80 : Int)⟩]
#guard Gaussian.decideBox wide (2^90)
#guard Nested.decideBox wide (2^90)

-- Internal checks for the weight and the central and exterior pieces.
#guard Gaussian.massProduct 4 [0,3,1] == 140
#guard Gaussian.stretch 64 3 == 4
#guard (Nested.descend [] 2 ⟨-4,4⟩).mergeSort == [-4,-3,-2,-1,0,1,2,3,4]

private def shellMembership (x : Rat) : List Bool :=
  let rows : Rational.System 1 := [⟨fun _ => 1, 2⟩, ⟨fun _ => -1, 1⟩]
  (NestedCuts.pieces (fun _ => 1/2) rows 1 1).map fun p => Transfer.check p (fun _ => x)

-- At the shared plane both closed pieces contain the point.
#guard shellMembership (7/2) == [true,true,false]
#guard shellMembership 4 == [false,true,false]
#guard shellMembership (-4) == [false,false,true]
#guard shellMembership 7 == [false,false,false]

end Tests

namespace Tests

def strip : Rational.System 2 :=
  [⟨pair 1 (-2), 3⟩, ⟨pair (-1) 2, 1⟩]

#guard Transfer.usable 10 strip
#guard Transfer.width 10 strip == 4
#guard !(Transfer.usable 0 strip)
#guard (Transfer.envelope 10 strip).length == 2
#guard (LatticeSearch.moves 3).length == 7
#guard (Gaussian.candidates 5 (ProjectionSize.oddSum 4) 0 [1]).length == 6
#guard (Nested.descend (Nested.projection 5 (ProjectionSize.oddSum 4)) 2 (full 5)).length == 6

-- Two non-unit coefficients. The equation meets the box of radius two
-- at (-2,2), but its integral line misses the box of radius one.
def equality (a : Point 2) (b : Int) : System 2 := [⟨a,b⟩, ⟨fun i => -a i,-b⟩]
def tilted := equality (Fin.cases 6 (fun _ => 10)) 8
#guard (IntegralFiber.choose tilted 2).map (fun s => s.interval.mass) == some 1
#guard Gaussian.decideBox tilted 2 && Nested.decideBox tilted 2
#guard !(Gaussian.decideBox tilted 1) && !(Nested.decideBox tilted 1)

-- The odd right-hand side misses the projected lattice, even at a radius
-- that makes either original coordinate list too large to construct.
def largeOdd := ProjectionSize.oddSum (2^120)
#guard (IntegralFiber.choose largeOdd (2^121)).map (fun s => s.interval.mass) == some 0
#guard !(Gaussian.decideBox largeOdd (2^121)) && !(Nested.decideBox largeOdd (2^121))

-- Unequal row multiples reach the shear test. An empty projected shear
-- must reject even when a center callback and fallback always say yes.
private def emptyShear : System 2 := [⟨fun _ => 2, 1⟩, ⟨fun _ => -4, -2⟩]
#guard (IntegralFiber.choose emptyShear 100).isNone
#guard !(Oblique.decide (fun {_} _ _ => true) (fun {_} _ _ => true) emptyShear 100)

-- The only feasible point is (2,2), which both center certificates find.
-- It is the rightmost point of an exponentially wide oblique interval.
private def centeredCone (B : Nat) : System 2 :=
  let r := fun (x y b : Int) => (⟨Fin.cases x (fun _ => y), b⟩ : Row 2)
  [r 1 1 4, r (-1) (-1) (B-4 : Int), r (-2) (-1) (-6), r (-1) (-2) (-6),
   r 1 0 ((B : Int)/2+1), r 0 1 ((B : Int)/2+1)]

#guard ((Oblique.select (2^80) (centeredCone (2^80))).map (fun q => q.interval.hi)) == some 4
#guard Gaussian.decideBox (centeredCone (2^80)) (2^80)
#guard Nested.decideBox (centeredCone (2^80)) (2^80)

-- Exercise multiple Euclidean quotients, signs, and a zero leading entry.
def normal3 : Point 3 := Fin.cases 0 (Fin.cases (-21) (fun _ => 34))
#guard (IntegralFiber.normalize normal3).generator.natAbs == 1
#guard (IntegralFiber.normalize (fun _ : Fin 3 => (0 : Int))).generator == 0

def eqs2 : System 2 :=
  [⟨Fin.cases 1 (fun _ => 1), 5⟩, ⟨Fin.cases 2 (fun _ => -1), 1⟩]
#guard (LatticeFiber.witness eqs2).map List.ofFn == some [2,3]
#guard (LatticeFiber.witness (⟨fun _ => 0, 1⟩ :: eqs2)).isNone
#guard (LatticeFiber.witness ([⟨fun _ => 0,0⟩] : System 0)).isSome

-- The original columns have nontrivial index in their integral plane.
-- Saturation must recover a unimodular basis of the first two coordinates.
def indexedPlane : List (Point 3) :=
  [Fin.cases 2 (Fin.cases 0 (fun _ => 0)), Fin.cases 1 (Fin.cases 3 (fun _ => 0))]
#guard (LatticeFiber.saturation indexedPlane).rank == 2
def planeColumns := List.ofFn (LatticeFiber.saturation indexedPlane).columns
#guard match planeColumns with
  | [u,v] => u 2 == 0 && v 2 == 0 && (u 0 * v 1 - u 1 * v 0).natAbs == 1
  | _ => false

end Tests

namespace Tests

open IP.BitMachine

def packet := Encoding.input fractional (fun _ => 5/2) 7
#guard (Encoding.decodeInput packet).map Encoding.Input.exponent == some 7
#guard (Encoding.decodeInput (packet ++ [false])).isNone
#guard (Encoding.decodeOutput (Encoding.output (Answer.infeasible (n := 0)))).isSome
#guard (Encoding.decodeOutput (Encoding.output (Gaussian.solve box (pair 1 3)))).isSome
#guard (Encoding.decodeOutput (Encoding.output (Nested.solve openHalfPlane (pair 1 3)))).isSome
#guard (Encoding.decodeOutput (Encoding.output (Answer.infeasible (n := 0)) ++ [true])).isNone
#guard (Encoding.readQuery (Encoding.query wide (2^90) 5 ++ [true])).map Prod.snd == some [true]
#guard toss.risk [] (fun out => out == [true]) 3 == 1/2
#guard toss.risk [] (fun _ => true) 2 == 1
#guard (Policy.eval Gaussian.decideBox (Policy.optimize fractional (fun _ => 5/2))).calls ==
  (Recovery.run Gaussian.decideBox fractional (fun _ => 5/2)).calls

/- A concrete transition trace of a single impossible zero-variable query.
The first transition returns false. Two more pushes and halt complete the
canonical infeasible packet. The remaining tape can have any length. -/
def impossibleZero : System 0 := [⟨Fin.elim0, -1⟩]

def rejectZero : Program := ⟨[
  .push .output false 1, .push .output false 2, .push .output false 3, .halt]⟩

def zeroCall : Policy.DecisionRun 0 :=
  fun p B b w => b = Gaussian.decideBox p B ∧ w = 1

def zeroPlan : Policy.Plan 0 (Answer 0) :=
  .ask impossibleZero 0 fun _ => .done .infeasible

example (k : Nat) (x y z f : Bool) (rest : Bits) :
    Runtime.Trace zeroCall rejectZero k zeroPlan
      (initial (Encoding.query impossibleZero 0 k)) (x::y::z::f::rest) 3 := by
  have hr : false = Gaussian.decideBox impossibleZero 0 := by
    apply Bool.eq_iff_iff.mpr
    rw [Gaussian.decideBox_iff]
    refine ⟨fun h => (by cases h), ?_⟩
    rintro ⟨x,hx,_⟩
    have contra : (0 : Int) ≤ -1 := hx _ List.mem_cons_self
    omega
  let input := Encoding.query impossibleZero 0 k
  exact .ask (i := 0) (j := 1) (entry := ⟨input,[],[],[]⟩)
    (reply := ⟨input,[false],[],[]⟩) (prep := []) (block := [x])
    (rest := y::z::f::rest) (b := false) (overhead := 3) rfl rfl rfl rfl rfl
    ⟨hr,rfl⟩ (.done (finish := [y,z,f]) (spare := rest) rfl)

end Tests
