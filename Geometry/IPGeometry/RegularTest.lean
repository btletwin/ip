import IPGeometry.Semidefinite

/-!
# Rational feasibility of a regularized quadratic form

The test checks symmetry and trace, then applies exact symmetric
elimination to the matrix shifted by I/(dm).
-/

namespace IPGeometry.PSD
open IPGeometry.Forms Finset

variable {m : ℕ} (d : ℕ) (A : Input m)

def shifted : Input m := fun i j => A i j - (Pi.single i (1 / ((d:ℚ)*m)) : Fin m → ℚ) j

def regularTest : Bool :=
  decide (∀ i j, A i j = A j i) && decide ((∑ i, A i i) = 1) && check (shifted d A)

theorem shifted_symm (h : symm A) : symm (shifted d A) := by
  intro i j
  by_cases he : i = j
  · rw [he]
  · simp [shifted, Pi.single_eq_of_ne he, Pi.single_eq_of_ne (Ne.symm he), h i j]

theorem shifted_eval (x : Vec m) :
    eval (cast (shifted d A)) x = eval (cast A) x - energy x / ((d:ℝ)*m) := by
  simp only [eval,cast,shifted,Rat.cast_sub,sub_mul,sum_sub_distrib]
  congr 1
  rw [energy, sum_div]
  refine sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_eq_single i, Pi.single_eq_same]
  · push_cast
    ring
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

theorem regularTest_iff : regularTest d A = true ↔ Regular d (cast A) := by
  simp only [regularTest, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hs,ht⟩,hc⟩
    have hl (x : Vec m) : energy x / ((d:ℝ)*m) ≤ eval (cast A) x :=
      sub_nonneg.mp (shifted_eval d A x ▸ ((check_iff (shifted_symm d A hs)).mp hc x))
    refine ⟨⟨fun i j => by simp [cast,hs i j],?_,?_⟩,hl⟩
    · unfold cast
      exact_mod_cast ht
    · intro x
      exact le_trans (div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)) (hl x)
  · intro hr
    have hs : symm A := by
      intro i j
      exact_mod_cast (show (A i j:ℝ) = A j i from hr.symmetric i j)
    refine ⟨⟨hs,?_⟩,(check_iff (shifted_symm d A hs)).mpr ?_⟩
    · exact_mod_cast (show (∑ i, (A i i:ℝ)) = 1 from hr.trace)
    · intro x
      rw [shifted_eval]
      exact sub_nonneg.mpr (hr.lower x)

end IPGeometry.PSD
