import IPGeometry.ShortSpan
import IPGeometry.CellIntegral
import IPGeometry.CellRadius
import IPGeometry.SectionVolume

/-!
# A squared-length cutoff for a full spanning family

The minimum length gives a cube inside the uniform Voronoi cell.
Its volume equals the covolume, so packing smaller cubes along any
radius gives an outer box as well. The cutoff is monotone in rank,
allowing one budget for all projected lattices.
-/

open IPGeometry.TorusGrid IPGeometry.DualMove
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ}

def shortBound (m : ℕ) (H : ℝ) := 16*(m:ℝ)*((4:ℝ)*((2*(m:ℝ)*H)^m))^2

theorem shortBound_mono {n m : ℕ} {H : ℝ} (hn : 0 < n) (hm : n ≤ m) (hH : 1 ≤ H) :
    shortBound n H ≤ shortBound m H := by
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hm' : (n:ℝ) ≤ m := by exact_mod_cast hm
  have hbase : (1:ℝ) ≤ 2*n*H :=
    one_le_mul_of_one_le_of_one_le (by linarith only [hn']) hH
  have hpow : (2*(n:ℝ)*H)^n ≤ (2*(m:ℝ)*H)^m :=
    (pow_le_pow_right₀ hbase hm).trans
      (pow_le_pow_left₀ (zero_le_one.trans hbase)
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm' (by norm_num))
          (zero_le_one.trans hH)) m)
  exact mul_le_mul (mul_le_mul_of_nonneg_left hm' (by norm_num))
    (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hpow (by norm_num)) 2)
    (sq_nonneg _) (by positivity)

theorem uniform_radius (e : Basis m) (hm : 0 < m)
    (hmin : ∀ y ∈ lattice e, y ≠ 0 → 1 ≤ energy y) {H : ℝ} (hd : detAbs e ≤ H^m)
    {x : Vec m} (hx : x ∈ cell e (uniform m)) (i : Fin m) :
    |x i| ≤ 4*(2*(m:ℝ)*H)^m := by
  let r := 1/(2*(m:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have hu : r ≤ 1 := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    exact (div_le_one (by positivity)).mpr (by linarith)
  have hq := uniform_regular hm (by decide : 0 < 1)
  have hb := cube_radius_mul hr (cell_compact e hm (by decide) hq)
    (cell_convex e hq.toTraced) (uniform_cube e hm hmin) hx i
  rw [cell_volume_real e (cell_fundamental e hm (by decide) hq)] at hb
  refine hb.trans (mul_le_mul (show 4*r ≤ 4 by linarith only [hu]) ?_
    (div_nonneg (detAbs_pos e).le (by positivity)) (by norm_num))
  unfold r
  rw [one_div, inv_pow, div_inv_eq_mul, mul_pow (2*(m:ℝ)) H, mul_comm (detAbs e)]
  exact mul_le_mul_of_nonneg_left hd (by positivity)

theorem short_span (e : Basis m) (hm : 0 < m)
    (hmin : ∀ y ∈ lattice e, y ≠ 0 → 1 ≤ energy y)
    {H : ℝ} (hH : 1 ≤ H) (hd : detAbs e ≤ H^m) :
    Submodule.span ℝ {x | x ∈ lattice e ∧ energy x ≤ shortBound m H} = ⊤ := by
  have hp : 0 < H := zero_lt_one.trans_le hH
  exact uniform_span e hm (R := 4*(2*(m:ℝ)*H)^m) (by positivity)
    (fun _ hx i => uniform_radius e hm hmin hd hx i)

end IPGeometry.Forms
