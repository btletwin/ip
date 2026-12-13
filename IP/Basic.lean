import Std

/-!
Integer systems in the original coordinates. A row represents a non-strict
inequality. Empty systems and zero-dimensional spaces are allowed.
-/

namespace IP

abbrev Point (n : Nat) := Fin n → Int

structure Row (n : Nat) where
  a : Point n
  b : Int

abbrev System (n : Nat) := List (Row n)

variable {n : Nat}

def dot (a x : Point n) : Int :=
  ((List.finRange n).map fun i => a i * x i).sum

def Feasible (p : System n) (x : Point n) : Prop :=
  ∀ r ∈ p, dot r.a x ≤ r.b

def Ray (p : System n) (d : Point n) : Prop :=
  ∀ r ∈ p, dot r.a d ≤ 0

def InBox (B : Nat) (x : Point n) : Prop :=
  ∀ i, (x i).natAbs ≤ B

def accepts (p : System n) (x : Point n) : Bool :=
  p.all fun r => decide (dot r.a x ≤ r.b)

@[simp] theorem accepts_eq_true {p : System n} {x : Point n} :
    accepts p x = true ↔ Feasible p x := by
  simp [accepts, Feasible]

theorem dot_add (a x y : Point n) :
    dot a (fun i => x i + y i) = dot a x + dot a y := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.mul_add]
    omega

theorem dot_sub (a x y : Point n) :
    dot a (fun i => x i - y i) = dot a x - dot a y := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    rw [Int.mul_sub]
    omega

theorem dot_smul (a : Point n) (c : Int) (x : Point n) :
    dot a (fun i => c * x i) = c * dot a x := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, ih, Int.mul_add]
    rw [Int.mul_left_comm (a i) c]

end IP
