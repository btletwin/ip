import IPGeometry.Forms

/-!
# Exact positive semidefinite test on rational matrices

Eliminate one pivot at a time, subtracting the associated square.
Division is total, so a zero pivot leaves the matrix unchanged.
The final zero-matrix check detects any unresolved off-diagonal entries.
-/

namespace IPGeometry.PSD

open Finset IPGeometry.Forms

abbrev Input (m : ℕ) := Fin m → Fin m → ℚ

variable {m : ℕ} (A : Input m)

def eliminate (i : Fin m) : Input m :=
  fun j k => A j k - A i j * A i k / A i i

def test : List (Fin m) → Input m → Bool
  | [], B => decide (∀ i j, B i j = 0)
  | i :: is, B => decide (0 ≤ B i i) && test is (eliminate B i)

def check (B : Input m) := test (List.finRange m) B

noncomputable section

def cast : Mat m := fun i j => A i j
def positive : Prop := ∀ x, 0 ≤ eval (cast A) x
def symm : Prop := ∀ i j, A i j = A j i
noncomputable def row (i : Fin m) (x : Vec m) : ℝ := ∑ j, (A i j:ℝ) * x j

variable {A}

theorem symm.next (h : symm A) (i : Fin m) : symm (eliminate A i) := by
  intro j k
  rw [eliminate,eliminate,h j k,mul_comm (A i j)]

theorem expand (h : symm A) (i : Fin m) (x : Vec m) (t : ℝ) :
    eval (cast A) (x + Pi.single i t) =
      eval (cast A) x + 2 * t * row A i x + (A i i:ℝ)*t^2 := by
  simp only [eval,cast,Pi.add_apply,mul_add,add_mul,sum_add_distrib]
  simp only [Pi.single_apply,mul_ite,ite_mul,mul_zero,zero_mul,
    sum_ite_eq',mem_univ,ite_true]
  have he : (∑ j, (A j i:ℝ) * x j * t) = row A i x * t := by
    rw [row,sum_mul]
    exact sum_congr rfl fun j _ => by rw [h j i]
  have hf : (∑ j, (A i j:ℝ) * t * x j) = row A i x * t := by
    rw [row,sum_mul]
    exact sum_congr rfl fun j _ => by ring
  conv_lhs =>
    lhs
    rhs
    rw [sum_comm]
  simp only [sum_ite_eq',mem_univ,ite_true]
  rw [he,hf]
  ring

theorem decompose (A : Input m) (i : Fin m) (x : Vec m) :
    eval (cast (eliminate A i)) x =
      eval (cast A) x - (row A i x)^2 / (A i i:ℝ) := by
  simp only [eval,cast,eliminate,Rat.cast_sub,Rat.cast_div,Rat.cast_mul,
    sub_mul,sum_sub_distrib, row, sq, sum_mul, mul_sum, sum_div]
  congr 1
  exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

theorem positive.diag (hp : positive A) (i : Fin m) : 0 ≤ A i i := by
  have h := hp (Pi.single i 1)
  simpa [eval,cast,Pi.single_apply] using h

theorem positive.next (hp : positive A) (h : symm A) (i : Fin m) :
    positive (eliminate A i) := by
  intro x
  rw [decompose]
  by_cases hz : A i i = 0
  · simpa [hz] using hp x
  have hn : (A i i:ℝ) ≠ 0 := by exact_mod_cast hz
  have ht := hp (x + Pi.single i (-(row A i x) / (A i i:ℝ)))
  rw [expand h] at ht
  convert ht using 1
  field_simp
  ring

theorem positive.zero (hp : positive A) (h : symm A) (i j : Fin m) :
    eliminate A i i j = 0 := by
  unfold eliminate
  by_cases hz : A i i = 0
  · have hx : ∀ x : Vec m, row A i x = 0 := by
      intro x
      by_contra hn
      let t := -(eval (cast A) x + 1)/(2 * row A i x)
      have ht := hp (x + Pi.single i t)
      rw [expand h, hz, Rat.cast_zero, zero_mul, add_zero] at ht
      have he : 2*t*row A i x = -(eval (cast A) x + 1) := by
        unfold t
        field_simp
      rw [he] at ht
      linarith
    simpa [row,Pi.single_apply,hz] using hx (Pi.single j 1)
  · field_simp
    ring

theorem test_sound (l : List (Fin m)) (ht : test l A = true) : positive A := by
  induction l generalizing A with
  | nil =>
    intro x
    simp only [test, decide_eq_true_eq] at ht
    simp [eval,cast,ht]
  | cons i l ih =>
    intro x
    rw [test,Bool.and_eq_true,decide_eq_true_eq] at ht
    have hx := ih ht.2 x
    rw [decompose] at hx
    exact le_trans hx (sub_le_self _ (div_nonneg (sq_nonneg _) (by exact_mod_cast ht.1)))

theorem test_iff (is : List (Fin m)) (h : symm A)
    (support : ∀ i, i ∉ is → ∀ j, A i j = 0) :
    test is A = true ↔ positive A := by
  induction is generalizing A with
  | nil =>
    have hz : ∀ i j, A i j = 0 := fun i => support i (by simp)
    exact iff_of_true (by simp [test,hz]) (fun x => by simp [eval,cast,hz])
  | cons i is ih =>
    rw [test, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · intro ht
      exact test_sound (i :: is) (by rwa [test,Bool.and_eq_true,decide_eq_true_eq])
    · intro hp
      refine ⟨hp.diag i, (ih (h.next i) ?_).mpr (hp.next h i)⟩
      intro k hk j
      by_cases he : k = i
      · rw [he]
        exact hp.zero h i j
      have hz := support k (by simp [he,hk])
      simp [eliminate,h i k,hz]

theorem check_iff (h : symm A) : check A = true ↔ positive A :=
  test_iff _ h (by simp)

end
end IPGeometry.PSD
