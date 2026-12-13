import IP.Interval
import IP.LatticeSearch

/-!
# Integral fibers of an arbitrary integer row

Euclidean column operations change an integer normal to a multiple of the
first coordinate. The same operations transport every other inequality.
The coordinate change has an integral inverse, including for a
nonprimitive normal. No search over a box enters the construction.
-/

namespace IP.IntegralFiber

private abbrev Pair := Int × Int

private def pairing (a x : Pair) : Int := a.1 * x.1 + a.2 * x.2

private def step (q : Int) (x : Pair) : Pair := (x.2, x.1 - q * x.2)
private def unstep (q : Int) (x : Pair) : Pair := (x.2 + q * x.1, x.1)

private theorem step_adjoint (q : Int) (a x : Pair) :
    pairing a (step q x) = pairing (step q a) x := by
  simp only [pairing, step]
  grind

private def decodePair : List Int → Pair → Pair
  | [], x => x
  | q :: qs, x => step q (decodePair qs x)

private def encodePair : List Int → Pair → Pair
  | [], x => x
  | q :: qs, x => encodePair qs (unstep q x)

private def pullPair : List Int → Pair → Pair
  | [], a => a
  | q :: qs, a => pullPair qs (step q a)

private theorem decode_encode (qs : List Int) (x : Pair) :
    decodePair qs (encodePair qs x) = x := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih => simp [encodePair, decodePair, ih, step, unstep]

private theorem encode_decode (qs : List Int) (x : Pair) :
    encodePair qs (decodePair qs x) = x := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih => simp [encodePair, decodePair, ih, step, unstep]

private theorem pull_pairing (qs : List Int) (a x : Pair) :
    pairing a (decodePair qs x) = pairing (pullPair qs a) x := by
  induction qs generalizing a with
  | nil => rfl
  | cons q qs ih => exact (step_adjoint _ _ _).trans (ih _)

/-- Euclidean quotients and the final signed generator of the row image. -/
private def euclid (a b : Int) : List Int × Int :=
  match _h : b == 0 with
  | true => ([], a)
  | false =>
    let tail := euclid b (a % b)
    (a / b :: tail.1, tail.2)
termination_by b.natAbs
decreasing_by
  have hb : b ≠ 0 := by simpa using _h
  have := Int.emod_nonneg a hb
  have := Int.emod_lt a hb
  omega

private theorem euclid_row (a b : Int) :
    pullPair (euclid a b).1 (a,b) = ((euclid a b).2,0) := by
  rw [euclid]
  split
  · rename_i h
    simp_all [pullPair]
  · have hs : step (a/b) (a,b) = (b,a%b) := by
      simp only [step, Prod.mk.injEq, true_and]
      have := Int.ediv_mul_add_emod a b
      omega
    simpa only [pullPair, hs] using euclid_row b (a%b)
termination_by b.natAbs
decreasing_by
  have hb : b ≠ 0 := by simpa using ‹(b == 0) = false›
  have := Int.emod_nonneg a hb
  have := Int.emod_lt a hb
  omega

private def tail {n : Nat} (x : Point (n+1)) : Point n := fun i => x i.succ

private theorem eta {n : Nat} (x : Point (n+1)) : Fin.cases (x 0) (tail x) = x := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem dot_cons {n : Nat} (a x : Point (n+1)) :
    dot a x = a 0 * x 0 + dot (tail a) (tail x) := by
  simp [dot, tail, List.finRange_succ, Function.comp_def]

/-- Integer coordinate change and the induced action on row coefficients. -/
structure Chart (n : Nat) where
  decode : Point n → Point n
  encode : Point n → Point n
  pull : Point n → Point n
  decode_encode : ∀ x, decode (encode x) = x
  encode_decode : ∀ y, encode (decode y) = y
  adjoint : ∀ a y, dot a (decode y) = dot (pull a) y
  radius : Nat → Nat
  encode_inside : ∀ {B x}, InBox B x → InBox (radius B) (encode x)

private def ident (n : Nat) : Chart n where
  decode := id
  encode := id
  pull := id
  decode_encode _ := rfl
  encode_decode _ := rfl
  adjoint _ _ := rfl
  radius := id
  encode_inside h := h

private def compose {n : Nat} (c d : Chart n) : Chart n where
  decode x := c.decode (d.decode x)
  encode x := d.encode (c.encode x)
  pull a := d.pull (c.pull a)
  decode_encode x := by rw [d.decode_encode, c.decode_encode]
  encode_decode x := by rw [c.encode_decode, d.encode_decode]
  adjoint a y := (c.adjoint _ _).trans (d.adjoint _ _)
  radius B := d.radius (c.radius B)
  encode_inside h := d.encode_inside (c.encode_inside h)

private def onTail {n : Nat} (f : Point n → Point n) (x : Point (n+1)) : Point (n+1) :=
  Fin.cases (x 0) (f (tail x))

private theorem onTail_inverse {n : Nat} {f g : Point n → Point n}
    (h : ∀ x, f (g x) = x) (x : Point (n+1)) : onTail f (onTail g x) = x := by
  change Fin.cases (x 0) (f (g (tail x))) = x
  rw [h, eta]

private def liftTail {n : Nat} (c : Chart n) : Chart (n+1) where
  decode := onTail c.decode
  encode := onTail c.encode
  pull := onTail c.pull
  decode_encode := onTail_inverse c.decode_encode
  encode_decode := onTail_inverse c.encode_decode
  adjoint a y := by
    rw [dot_cons, dot_cons (onTail _ _)]
    exact congrArg (a 0 * y 0 + ·) (c.adjoint _ _)
  radius B := max B (c.radius B)
  encode_inside {B x} h i := by
    cases i using Fin.cases with
    | zero => exact Nat.le_trans (h 0) (Nat.le_max_left ..)
    | succ j =>
      exact Nat.le_trans (c.encode_inside (x := tail x) (fun l => h l.succ) j) (Nat.le_max_right ..)

private def headPair {n : Nat} (x : Point (n+2)) : Pair := (x 0, tail x 0)

private def onPair {n : Nat} (f : Pair → Pair) (x : Point (n+2)) : Point (n+2) :=
  let y := f (headPair x)
  Fin.cases y.1 (Fin.cases y.2 (tail (tail x)))

private theorem onPair_inverse {n : Nat} {f g : Pair → Pair} (h : ∀ x, f (g x) = x)
    (x : Point (n+2)) : onPair f (onPair g x) = x := by
  change Fin.cases (f (g (headPair x))).1
    (Fin.cases (f (g (headPair x))).2 (tail (tail x))) = x
  rw [h]
  change Fin.cases (x 0) (Fin.cases (tail x 0) (tail (tail x))) = x
  rw [eta, eta]

private theorem dot_two {n : Nat} (a x : Point (n+2)) :
    dot a x = pairing (headPair a) (headPair x) + dot (tail (tail a)) (tail (tail x)) := by
  rw [dot_cons, dot_cons (tail a)]
  simp [pairing, headPair, Int.add_assoc]

private def pairRadius : List Int → Nat → Nat
  | [], B => B
  | q :: qs, B => pairRadius qs (B + q.natAbs * B)

private theorem encodePair_bound (qs : List Int) (B : Nat) (x : Pair)
    (h : x.1.natAbs ≤ B ∧ x.2.natAbs ≤ B) :
    (encodePair qs x).1.natAbs ≤ pairRadius qs B ∧
    (encodePair qs x).2.natAbs ≤ pairRadius qs B := by
  induction qs generalizing x B with
  | nil => exact h
  | cons q qs ih =>
    apply ih
    refine ⟨Nat.le_trans (Int.natAbs_add_le ..) ?_, Nat.le_trans h.1 (Nat.le_add_right ..)⟩
    rw [Int.natAbs_mul]
    exact Nat.add_le_add h.2 (Nat.mul_le_mul_left _ h.1)

private def firstTwo (n : Nat) (qs : List Int) : Chart (n+2) where
  decode := onPair (decodePair qs)
  encode := onPair (encodePair qs)
  pull := onPair (pullPair qs)
  decode_encode := onPair_inverse (decode_encode qs)
  encode_decode := onPair_inverse (encode_decode qs)
  adjoint a y := by
    rw [dot_two, dot_two (onPair _ _)]
    exact congrArg (· + dot (tail (tail a)) (tail (tail y))) (pull_pairing qs _ _)
  radius B := max B (pairRadius qs B)
  encode_inside {B x} h i := by
    have hb := encodePair_bound qs B (headPair x) ⟨h 0, h (Fin.succ 0)⟩
    cases i using Fin.cases with
    | zero => exact Nat.le_trans hb.1 (Nat.le_max_right ..)
    | succ j =>
      cases j using Fin.cases with
      | zero => exact Nat.le_trans hb.2 (Nat.le_max_right ..)
      | succ l => exact Nat.le_trans (h l.succ.succ) (Nat.le_max_left ..)

/-- Column normal form together with its exact integer change of variables. -/
structure Normal {n : Nat} (a : Point (n+1)) extends Chart (n+1) where
  generator : Int
  normal : ∀ y, dot a (decode y) = generator * y 0

def normalize : {n : Nat} → (a : Point (n+1)) → Normal a
  | 0, a => { ident 1 with
      generator := a 0
      normal := fun y => by
        simp [ident, dot, show List.finRange 1 = [0] from rfl] }
  | n+1, a =>
    let c := normalize (tail a)
    let e := euclid (a 0) c.generator
    { compose (liftTail c.toChart) (firstTwo n e.1) with
      generator := e.2
      normal := fun y => by
        let v := onPair (decodePair e.1) y
        change dot a (onTail c.decode v) = e.2 * y 0
        rw [dot_cons]
        change a 0 * v 0 + dot (tail a) (c.decode (tail v)) = _
        rw [c.normal]
        change pairing (a 0,c.generator) (decodePair e.1 (headPair y)) = _
        rw [pull_pairing, euclid_row]
        simp [pairing, headPair, e] }

/-- An integral value is in the projected lattice exactly when divisible by
the generator. This includes the zero row, whose image is the singleton zero. -/
theorem image_iff {n : Nat} (a : Point (n+1)) (z : Int) :
    (∃ x, dot a x = z) ↔ (normalize a).generator ∣ z := by
  let c := normalize a
  constructor
  · rintro ⟨x,rfl⟩
    exact ⟨c.encode x 0, by simpa only [c.decode_encode] using c.normal (c.encode x)⟩
  · rintro ⟨u,rfl⟩
    exact ⟨c.decode (Fin.cases u (fun _ => 0)), c.normal _⟩

/-- Substitute a projected coordinate in any row of the original system. -/
def Chart.sliceRow {n : Nat} (c : Chart (n+1)) (u : Int) (r : Row (n+1)) : Row n :=
  let a := c.pull r.a
  ⟨fun i => a i.succ, r.b - a 0 * u⟩

theorem Chart.sliceRow_eval {n : Nat} (c : Chart (n+1)) (u : Int) (r : Row (n+1))
    (y : Point n) : dot r.a (c.decode (Fin.cases u y)) - r.b =
      dot (c.sliceRow u r).a y - (c.sliceRow u r).b := by
  rw [c.adjoint, dot_cons]
  change c.pull r.a 0 * u + dot (fun i => c.pull r.a i.succ) y - r.b =
    dot (fun i => c.pull r.a i.succ) y - (r.b - c.pull r.a 0 * u)
  omega

end IP.IntegralFiber

namespace IP.IntegralFiber

/-- Multiplicative growth of the implemented radius under the Euclidean
operations on a pair. -/
def radiusFactor (a b : Int) : Nat := pairRadius (euclid a b).1 1

private theorem pairRadius_mul (qs : List Int) (B : Nat) :
    pairRadius qs B = pairRadius qs 1 * B := by
  induction qs generalizing B with
  | nil => simp [pairRadius]
  | cons q qs ih =>
    simp only [pairRadius, Nat.mul_one]
    rw [ih (B + q.natAbs * B), ih (1 + q.natAbs), Nat.mul_assoc, Nat.add_mul, Nat.one_mul]

theorem radiusFactor_zero (a : Int) : radiusFactor a 0 = 1 := by
  simp [radiusFactor, euclid, pairRadius]

theorem radiusFactor_step (a b : Int) (hb : b ≠ 0) :
    radiusFactor a b = (1 + (a/b).natAbs) * radiusFactor b (a%b) := by
  unfold radiusFactor
  rw [euclid]
  split
  · rename_i h
    exact False.elim (hb (eq_of_beq h))
  · simp only [pairRadius, Nat.mul_one]
    rw [pairRadius_mul, Nat.mul_comm]

private theorem euclid_generator_le (a b : Int) :
    (euclid a b).2.natAbs ≤ max a.natAbs b.natAbs := by
  rw [euclid]
  split
  · exact Nat.le_max_left ..
  · have hb : b ≠ 0 := by simpa using ‹(b == 0) = false›
    have hn := Int.emod_nonneg a hb
    have hl := Int.emod_lt a hb
    exact Nat.le_trans (euclid_generator_le b (a%b)) (by omega)
termination_by b.natAbs
decreasing_by
  have hb : b ≠ 0 := by simpa using ‹(b == 0) = false›
  have := Int.emod_nonneg a hb
  have := Int.emod_lt a hb
  omega

theorem generator_le {n H : Nat} (a : Point (n+1)) (h : InBox H a) :
    (normalize a).generator.natAbs ≤ H := by
  induction n with
  | zero => exact h 0
  | succ n ih =>
    exact Nat.le_trans (euclid_generator_le (a 0) (normalize (tail a)).generator)
      (Nat.max_le.mpr ⟨h 0, ih (tail a) (fun i => h i.succ)⟩)

theorem radius_one (a : Point 1) (B : Nat) : (normalize a).radius B = B := rfl

theorem radius_succ {n : Nat} (a : Point (n+2)) (B : Nat) :
    let c := normalize (fun i => a i.succ : Point (n+1))
    let prev := max B (c.radius B)
    (normalize a).radius B = max prev (radiusFactor (a 0) c.generator * prev) := by
  dsimp only
  change max _ (pairRadius _ _) = max _ _
  rw [pairRadius_mul]
  rfl

end IP.IntegralFiber
