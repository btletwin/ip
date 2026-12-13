import IPGeometry.Empirical

/-!
# Two-sided variations around a definite form

Every trace-one test R admits a trace-one test S on the other side
of a regular form Q. An upper bound on a linear functional at all
tests is therefore an equality at every test once it is attained at Q.
-/

open Finset
noncomputable section
namespace IPGeometry.Forms

variable {m d : ℕ} {Q R : Mat m}

def opposite (Q R : Mat m) (c : ℝ) : Mat m :=
  fun i j => (c * Q i j - R i j) / (c-1)

theorem eval_opposite (Q R : Mat m) (c : ℝ) (x : Vec m) :
    eval (opposite Q R c) x = (c*eval Q x - eval R x)/(c-1) := by
  simp only [eval,opposite, div_mul_eq_mul_div, sub_mul, mul_assoc, ← sum_div,
    sum_sub_distrib, mul_sum]

theorem opposite_test (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R) :
    ∃ (c : ℝ) (S : Mat m), 1 < c ∧ Traced S ∧
      ∀ x, (c-1)*eval S x = c*eval Q x - eval R x := by
  let c := (d:ℝ)*m+1
  have hc : 1 < c := lt_add_of_pos_left 1 (by positivity)
  have hp := sub_pos.mpr hc
  refine ⟨c, opposite Q R c, hc, ⟨?_,?_,?_⟩,?_⟩
  · intro i j
    rw [opposite,opposite,hq.symmetric i j,hr.symmetric i j]
  · simp only [opposite,← sum_div,sum_sub_distrib,← mul_sum,hq.trace,hr.trace,mul_one,
      div_self hp.ne']
  · intro x
    rw [eval_opposite]
    apply div_nonneg _ hp.le
    have h := (div_le_iff₀' (by positivity : (0:ℝ) < d*m)).mp (hq.lower x)
    exact sub_nonneg.mpr ((hr.eval_le_energy x).trans (h.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (hq.positive _))))
  · intro x
    rw [eval_opposite, mul_div_cancel₀ _ hp.ne']

end IPGeometry.Forms
