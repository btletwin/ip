import IPGeometry.Forms

/-!
# Entry bins and the cost of simultaneous accuracy

All regularized forms are in the entry cube [-1,1]. Two forms assigned
the same code differ by at most 1/(dm)² in each entry. Their quadratic
forms differ by at most a fraction 1/d in every direction.
-/

open Finset
namespace IPGeometry.Forms

variable {m d : ℕ}

def resolution (m d : ℕ) := d^2 * m^2
def bins (m d : ℕ) := 2 * resolution m d + 1
def bits (m d : ℕ) := IP.BitSize.bits (bins m d) * m * m
abbrev Code (m d : ℕ) := Fin m → Fin m → Fin (bins m d)
abbrev Domain (m d : ℕ) := { Q : Mat m // Regular d Q }

theorem code_card (m d : ℕ) : Fintype.card (Code m d) ≤ 2^bits m d := by
  simp only [Code, bits, Fintype.card_fun, Fintype.card_fin, pow_mul]
  have h : bins m d < 2^IP.BitSize.bits (bins m d) := Nat.lt_log2_self
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h.le _) _

noncomputable section

private def digit (m d : ℕ) (x : ℝ) (h : |x| ≤ 1) : Fin (bins m d) :=
  ⟨⌊(x+1)*resolution m d⌋₊, by
    apply Nat.lt_succ_of_le
    apply Nat.floor_le_of_le
    push_cast
    exact mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp h).2]) (by positivity)⟩

noncomputable def code (Q : Domain m d) : Code m d :=
  fun i j => digit m d (Q.1 i j) (Q.2.entries i j)

variable {Q R : Domain m d}

theorem entry_close (h : code Q = code R) (i j : Fin m) :
    |Q.1 i j - R.1 i j| * (resolution m d : ℝ) ≤ 1 := by
  let M : ℝ := resolution m d
  have hn : 0 ≤ M := Nat.cast_nonneg _
  have floor (V : Domain m d) : ((code V i j).val : ℝ) ≤ (V.1 i j + 1)*M ∧
      (V.1 i j + 1)*M < ((code V i j).val : ℝ) + 1 :=
    ⟨Nat.floor_le (mul_nonneg (by linarith [(abs_le.mp (V.2.entries i j)).1]) hn),
     Nat.lt_floor_add_one _⟩
  have hq := floor Q
  rw [h] at hq
  change |Q.1 i j - R.1 i j| * M ≤ 1
  rw [← abs_of_nonneg hn, ← abs_mul, abs_le]
  constructor <;> linarith only [hq.1, hq.2, (floor R).1, (floor R).2]

theorem cost_close (h : code Q = code R) (x : Vec m) :
    |eval Q.1 x - eval R.1 x| * resolution m d ≤ (m:ℝ) * energy x := by
  have point (i j : Fin m) :
      |(Q.1 i j*x i*x j - R.1 i j*x i*x j)*(resolution m d : ℝ)| ≤
      (x i ^ 2 + x j ^ 2)/2 := by
    rw [← sub_mul, ← sub_mul, mul_assoc (Q.1 i j - R.1 i j), mul_right_comm,
      abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg (resolution m d) : (0 : ℝ) ≤ resolution m d), abs_mul]
    have hmul := mul_le_mul_of_nonneg_right (entry_close h i j)
      (show 0 ≤ |x i| * |x j| by positivity)
    have hs := sq_nonneg (|x i| - |x j|)
    rw [sub_sq, sq_abs, sq_abs] at hs
    linarith only [hmul, hs]
  have sum : ∑ i : Fin m, ∑ j : Fin m, (x i^2+x j^2)/2 = (m:ℝ)*energy x := by
    simp only [← sum_div, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul, energy, ← mul_sum]
    ring
  rw [← sum, ← abs_of_nonneg (Nat.cast_nonneg (resolution m d) : 0 ≤ (resolution m d:ℝ)),
    ← abs_mul, eval, eval, ← sum_sub_distrib, sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sum_sub_distrib, sum_mul]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => point i j)

theorem compare (hm : 0 < m) (hd : 0 < d) (h : code Q = code R) (x : Vec m) :
    eval Q.1 x ≤ (1+1/(d:ℝ))*eval R.1 x := by
  have h₁ := (le_abs_self _).trans
    ((le_div_iff₀ (by unfold resolution; positivity : (0:ℝ) < resolution m d)).mpr
      (cost_close h x))
  rw [add_mul, one_mul, ← sub_le_iff_le_add']
  refine h₁.trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (R.2.lower x) (by positivity))
  unfold resolution
  push_cast
  field_simp

end
end IPGeometry.Forms
