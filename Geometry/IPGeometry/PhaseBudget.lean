import IPGeometry.ShortSection

/-!
# Polynomial move count from a binary length bound

Only the logarithm of a bound on one nonzero primal vector is needed.
The separation condition gives a lower bound on the covolume through
a cube contained in the Euclidean Voronoi cell.
-/

open MeasureTheory IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Real Matrix

namespace IPGeometry.Search

def heightBits (m L : ℕ) := m+L+2
def radiusBits (m L : ℕ) := 4+m+(1+m+heightBits m L)*m
def rounds (m L : ℕ) := (m+m+radiusBits m L)*m+1

noncomputable section
variable {m L : ℕ} {e : Basis m}

def LengthBound (e : Basis m) (L : ℕ) : Prop :=
  ∃ x ∈ lattice (dualBasis e), x ≠ 0 ∧ energy x ≤ ((2:ℝ)^L)^2

theorem min_volume (hm : 0 < m) (he : Separated e) :
    (1/(m:ℝ))^m ≤ detAbs (dualBasis e) := by
  let r := 1/(2*(m:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hu := uniform_regular hm (by decide : 0 < 1)
  have hv := measureReal_mono (μ := volume) (uniform_cube (dualBasis e) hm he)
    (cell_compact (dualBasis e) hm (by decide) hu).measure_lt_top.ne
  rw [cell_volume_real _ (cell_fundamental _ hm (by decide) hu)] at hv
  have hs : r - -r = 1/(m:ℝ) := by unfold r; ring
  refine le_trans (le_of_eq ?_) hv
  change _ = (volume (Set.Icc (fun _ : Fin m => -r) (fun _ => r))).toReal
  rw [Real.volume_Icc_pi_toReal (fun _ => neg_le_self hr.le)]
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin]

private theorem dim_pow (m : ℕ) : (m:ℝ) ≤ 2^m := by
  exact_mod_cast (Nat.lt_two_pow_self (n := m)).le

theorem rounds_large (hm : 0 < m) (he : Separated e) (L : ℕ) :
    ((m:ℝ)*2^radiusBits m L)^m < 2^rounds m L * detAbs (dualBasis e) := by
  have h := min_volume hm he
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_left h (by positivity))
  rw [div_pow,one_pow,← mul_div_assoc,mul_one,lt_div_iff₀ (by positivity),← mul_pow]
  have hh : (m:ℝ)*2^radiusBits m L*m ≤ 2^(m+m+radiusBits m L) := by
    rw [pow_add _ (m+m),pow_add]
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right (mul_self_le_mul_self (by positivity) (dim_pow m))
      (by positivity)
  refine (pow_le_pow_left₀ (by positivity) hh m).trans_lt ?_
  rw [← pow_mul, rounds]
  exact pow_lt_pow_right₀ (by norm_num) (Nat.lt_succ_self _)

theorem radius_large (m L : ℕ) :
    shortBound m (2^heightBits m L) ≤ ((2:ℝ)^radiusBits m L)^2 := by
  have h1 : 2*(m:ℝ)*2^heightBits m L ≤ 2^(1+m+heightBits m L) := by
    rw [pow_add _ (1+m), pow_add _ 1, pow_one]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dim_pow m)
      (by norm_num)) (by positivity)
  have h2 := pow_le_pow_left₀ (by positivity) h1 m
  rw [← pow_mul] at h2
  have h3 : 16*(m:ℝ) ≤ (4*2^m)^2 := by
    rw [mul_pow]
    exact mul_le_mul (by norm_num) ((dim_pow _).trans (le_self_pow₀
      (one_le_pow₀ (by norm_num)) (by decide))) (by positivity) (by positivity)
  unfold shortBound
  refine (mul_le_mul h3 (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_left h2 (by norm_num : (0:ℝ) ≤ 4)) 2)
    (sq_nonneg _) (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,radiusBits,pow_add _ (4+m),pow_add _ 4]
  ring

theorem height_large (hm : 0 < m) (hl : LengthBound e L) :
    √(m:ℝ)/2 ≤ 2^heightBits m L * √((4/5:ℝ)*fullValue e) := by
  obtain ⟨x,hx,hn,hb⟩ := hl
  have hp := energy_pos hn
  have hv := character_lower e hm hn ((mem_dualBasis_iff e x).mp hx)
  have hf := fullValue_pos e hm
  have h : 1 ≤ fullValue e * (16*((2:ℝ)^L)^2) :=
    ((div_le_iff₀ (by positivity)).mp hv).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (by norm_num)) hf.le)
  have hm' : (m:ℝ) ≤ (2^m)^2 :=
    (dim_pow _).trans (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by decide))
  apply le_of_sq_le_sq _ (by positivity)
  rw [div_pow, Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity),
    heightBits, pow_add _ (m+L), pow_add _ m]
  have hh := mul_le_mul hm' h zero_le_one (sq_nonneg _)
  linarith only [hh,Nat.cast_nonneg (α := ℝ) m]

end
end IPGeometry.Search
