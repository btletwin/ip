import IP.Transfer

/-! Rational polyhedral cuts of nested-projections §4.4. -/

namespace IP.NestedCuts

open Rational (Coeff)
variable {n : Nat}

/-- The dilate about c carries the original row plane to this parallel plane. -/
def dilate (c : Coeff n) (s : Rat) (r : Rational.Row n) : Rational.Row n :=
  let h := Transfer.linear r.a c
  ⟨r.a, h + s * (r.b - h)⟩

def exterior (r : Rational.Row n) : Rational.Row n :=
  ⟨fun i => -r.a i, -r.b⟩

def central (c : Coeff n) (p : Rational.System n) (t : Rat) : Rational.System n :=
  p.map (dilate c (2*t))

/-- One closed outer piece for each row at the preceding half-scale. -/
def shell (c : Coeff n) (p : Rational.System n) (t : Rat) : List (Rational.System n) :=
  p.map fun r => exterior (dilate c t r) :: central c p t

def pieces (c : Coeff n) (p : Rational.System n) (t : Rat) : Nat → List (Rational.System n)
  | 0 => [central c p t]
  | k+1 => pieces c p t k ++ shell c p (2^(k+1)*t)

@[simp] theorem shell_length (c : Coeff n) (p : Rational.System n) (t : Rat) :
    (shell c p t).length = p.length := List.length_map _

theorem pieces_length (c : Coeff n) (p : Rational.System n) (t : Rat) (k : Nat) :
    (pieces c p t k).length = 1 + k * p.length := by
  induction k with
  | zero => simp [pieces]
  | succ k ih => simp [pieces, ih, Nat.succ_mul, Nat.add_assoc]

end IP.NestedCuts
