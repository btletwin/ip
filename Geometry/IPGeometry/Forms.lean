import IPGeometry.Sampling
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import IP.BitSize

/-!
# A finite net of regularized trace-one forms

The lattice search uses a common grid sample for every quadratic form.
Coding all entries after shifting by one gives an explicit finite cover.
Only its cardinality is used in the draw count. Constructing or traversing
the net is unnecessary for the algorithm.
-/

open Finset
noncomputable section
namespace IPGeometry.Forms

abbrev Vec (m : ℕ) := Fin m → ℝ
abbrev Mat (m : ℕ) := Fin m → Fin m → ℝ
variable {m d : ℕ} {Q R : Mat m}

def energy (x : Vec m) : ℝ := ∑ i, x i ^ 2
def eval (Q : Mat m) (x : Vec m) := ∑ i, ∑ j, Q i j * x i * x j

structure Traced (Q : Mat m) : Prop where
  symmetric : ∀ i j, Q i j = Q j i
  trace : (∑ i, Q i i) = 1
  positive : ∀ x, 0 ≤ eval Q x

structure Regular (d : ℕ) (Q : Mat m) : Prop extends Traced Q where
  lower : ∀ x, energy x / ((d:ℝ)*m) ≤ eval Q x

def uniform (m : ℕ) : Mat m := fun i => Pi.single i (1/(m:ℝ))

def mix (Q R : Mat m) (b : ℝ) : Mat m :=
  fun i j => (1-b)*Q i j + b*R i j

theorem eval_uniform (x : Vec m) : eval (uniform m) x = energy x / m := by
  unfold eval uniform energy
  rw [sum_div]
  refine sum_congr rfl ?_
  intro i _
  rw [Fintype.sum_eq_single i, Pi.single_eq_same]
  · ring
  · intro j h
    rw [Pi.single_eq_of_ne h, zero_mul, zero_mul]

theorem trace_uniform (hm : 0 < m) : Traced (uniform m) := by
  constructor
  · intro i j
    by_cases e : i = j
    · rw [e]
    · simp [uniform, Pi.single_eq_of_ne e, Pi.single_eq_of_ne (Ne.symm e)]
  · simp only [uniform, Pi.single_eq_same, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  · intro x
    rw [eval_uniform]
    exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

theorem eval_mix (Q R : Mat m) (b : ℝ) (x : Vec m) :
    eval (mix Q R b) x = (1-b)*eval Q x + b*eval R x := by
  simp only [eval, mix, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem regularize (h : Traced Q) (hm : 0 < m) (hd : 0 < d) :
    Regular d (mix Q (uniform m) (1/d)) := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hi : 0 ≤ 1-1/(d:ℝ) := sub_nonneg.mpr ((div_le_iff₀ hp).mpr
    (by rw [one_mul]; exact_mod_cast hd))
  have hu := trace_uniform hm
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro i j
    rw [mix, mix, h.symmetric i j, hu.symmetric i j]
  · simp only [mix, sum_add_distrib, ← mul_sum, h.trace, hu.trace]
    ring
  · intro x
    rw [eval_mix]
    exact add_nonneg (mul_nonneg hi (h.positive _)) (mul_nonneg (by positivity) (hu.positive _))
  · intro x
    rw [eval_mix, eval_uniform]
    refine le_trans (le_of_eq ?_) (le_add_of_nonneg_left (mul_nonneg hi (h.positive x)))
    field_simp

private theorem eval_single (Q : Mat m) (i : Fin m) : eval Q (Pi.single i 1) = Q i i := by
  simp [eval, Pi.single_apply]

private theorem eval_pair (Q : Mat m) (i j : Fin m) (a : ℝ) :
    eval Q (Pi.single i 1 + Pi.single j a) =
      Q i i + Q i j*a + Q j i*a + Q j j*a^2 := by
  simp only [eval, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  simp [Pi.single_apply, mul_ite, ite_mul]
  ring

theorem Traced.entries (h : Traced Q) (i j : Fin m) : |Q i j| ≤ 1 := by
  have hd (k : Fin m) : 0 ≤ Q k k := eval_single Q k ▸ h.positive _
  have hu (k : Fin m) : Q k k ≤ 1 :=
    (single_le_sum (f := fun l => Q l l) (fun l _ => hd l) (mem_univ k)).trans_eq h.trace
  have hpair (a : ℝ) : 0 ≤ Q i i + Q i j*a + Q i j*a + Q j j*a^2 := by
    have aux := h.positive (Pi.single i 1 + Pi.single j a)
    rw [eval_pair Q i j a, h.symmetric j i] at aux
    exact aux
  rw [abs_le]
  constructor <;> linarith only [hpair 1,hpair (-1),hu i,hu j]

end IPGeometry.Forms
