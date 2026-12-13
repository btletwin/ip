import IPGeometry.Isotropic
import Mathlib.Algebra.Order.Round
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# A dimension-dependent covering without a slicing hypothesis

Every symmetric isotropic convex body contains the unit ball.
Rounding in each coordinate then proves a standard-lattice cover
at scale √n / 2. The uniform-in-dimension estimate is a separate problem.
-/

open Set
open scoped InnerProductSpace Pointwise Real
noncomputable section
namespace IPGeometry.CoveringProblems

variable {n : ℕ} {D : Set (Space n)}

theorem Isotropic.unit_ball (hd : Isotropic D) (hs : -D = D) {x : Space n}
    (hx : ‖x‖ ≤ 1) : x ∈ D := by
  obtain ⟨z,hz,hmin⟩ := exists_norm_eq_iInf_of_complete_convex
    (hd.1.2.2.mono interior_subset) hd.1.1.isComplete hd.1.2.1 x
  let v := x-z
  have hub (y : Space n) (hy : y ∈ D) : ⟪v,y⟫_ℝ ≤ ⟪v,z⟫_ℝ := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hd.1.2.1 hz).mp hmin y hy
    rw [inner_sub_right,sub_nonpos] at h
    exact h
  have hw := hd.width_bound v (a := -⟪v,z⟫_ℝ) (b := ⟪v,z⟫_ℝ) (by
    intro y hy
    refine ⟨?_,hub y hy⟩
    have hy' : -y ∈ D := by change y ∈ -D; rwa [hs]
    have h := hub _ hy'
    rw [inner_neg_right] at h
    exact neg_le.mp h)
  have hlo : ‖v‖ ≤ ⟪v,z⟫_ℝ := by linarith only [hw]
  have hhi := (real_inner_le_norm v x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hsq : ‖v‖^2 ≤ 0 := by
    rw [← real_inner_self_eq_norm_sq]
    change ⟪v,x-z⟫_ℝ ≤ 0
    rw [inner_sub_right,sub_nonpos]
    exact hhi.trans hlo
  have he : x = z := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp
    (le_antisymm hsq (sq_nonneg _))))
  exact he.symm ▸ hz

theorem rounding_distance (x : Space n) :
    ‖x - WithLp.toLp 2 (fun i => (round (x i) : ℝ))‖ ≤ √(n:ℝ)/2 := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [EuclideanSpace.norm_sq_eq,div_pow,Real.sq_sqrt (by positivity)]
  refine (Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) =>
    show ‖x i - (round (x i) : ℝ)‖^2 ≤ (1 / 2 : ℝ)^2 from ?_)).trans_eq ?_
  · rw [Real.norm_eq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_sub_round _) 2
  · rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    ring

theorem Isotropic.rounding_cover (hn : 0 < n) (hd : Isotropic D) (hs : -D = D) :
    (Set.range fun z : Fin n → ℤ => (WithLp.toLp 2 (fun i => (z i : ℝ)) : Space n)) +
      (√(n:ℝ)/2) • D = univ := by
  let r := √(n:ℝ)/2
  have hr : 0 < r := by unfold r; positivity
  apply eq_univ_of_forall
  intro x
  let y : Space n := WithLp.toLp 2 (fun i => (round (x i) : ℝ))
  have hy : ‖r⁻¹ • (x-y)‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr, mul_one]
    exact rounding_distance x
  refine mem_add.mpr ⟨y,⟨fun i => round (x i),rfl⟩,x-y,mem_smul_set.mpr
    ⟨_,hd.unit_ball hs hy,smul_inv_smul₀ hr.ne' _⟩,add_sub_cancel _ _⟩

end IPGeometry.CoveringProblems
