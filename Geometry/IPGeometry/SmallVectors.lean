import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Real.Archimedean
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A line in the closure of a nondiscrete additive subgroup

Normalize nonzero group elements converging to zero and pass to a
convergent subsequence on the unit sphere. Integer multiples of the
original vectors approach any real multiple of the limiting direction.
-/

open Filter Topology

namespace IPGeometry.SmallVectors

variable {E : Type*} [NormedAddCommGroup E] (H : AddSubgroup E)

theorem small_nonzero (hn : ¬ DiscreteTopology H) {r : ℝ} (hr : 0 < r) :
    ∃ x ∈ H, x ≠ 0 ∧ ‖x‖ < r := by
  by_contra h
  apply hn
  rw [discreteTopology_iff_isOpen_singleton_zero, Metric.isOpen_singleton_iff]
  refine ⟨r, hr, ?_⟩
  intro y hy
  rw [dist_zero_right] at hy
  apply Subtype.ext
  exact Classical.byContradiction fun hne => h ⟨y.val, y.property, hne, hy⟩

private theorem multiple_limit {r : ℕ → ℝ} (hp : ∀ n, 0 < r n)
    (h : Tendsto r atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => (⌊t / r n⌋ : ℝ) * r n) atTop (𝓝 t) := by
  have hlo : Tendsto (fun n => t - r n) atTop (𝓝 t) := by
    simpa using (tendsto_const_nhds (x := t)).sub h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hlo
    (tendsto_const_nhds (x := t)) ?_ ?_
  · intro n
    have hu := (div_lt_iff₀ (hp n)).mp (Int.lt_floor_add_one (t / r n))
    rw [add_mul, one_mul] at hu
    linarith
  · intro n
    exact (le_div_iff₀ (hp n)).mp (Int.floor_le _)

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E]

theorem unit_line_in_closure (hn : ¬ DiscreteTopology H) :
    ∃ v : E, ‖v‖ = 1 ∧ ∀ t : ℝ, t • v ∈ closure (H : Set E) := by
  choose x hx hne hsmall using fun n : ℕ =>
    small_nonzero H hn (show (0 : ℝ) < 1 / ((n : ℝ)+1) by positivity)
  have hp (n : ℕ) := norm_pos_iff.mpr (hne n)
  have hzero : Tendsto (fun n => ‖x n‖) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun n => (hp n).le) (fun n => (hsmall n).le)
  let u (n : ℕ) := ‖x n‖⁻¹ • x n
  have hu (n : ℕ) : u n ∈ Metric.sphere (0 : E) 1 := by
    rw [Metric.mem_sphere, dist_zero_right]
    unfold u
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hp n)), inv_mul_cancel₀ (hp n).ne']
  obtain ⟨v, hv, φ, hφ, hvlim⟩ := (isCompact_sphere (0 : E) 1).tendsto_subseq hu
  rw [Metric.mem_sphere, dist_zero_right] at hv
  refine ⟨v, hv, fun t => ?_⟩
  have hc := multiple_limit (r := fun n => ‖x (φ n)‖) (fun n => hp (φ n))
    (hzero.comp hφ.tendsto_atTop) t
  apply isClosed_closure.mem_of_tendsto (hc.smul hvlim)
  refine Eventually.of_forall fun n => subset_closure ?_
  change ((⌊t / ‖x (φ n)‖⌋ : ℝ) * ‖x (φ n)‖) • (‖x (φ n)‖⁻¹ • x (φ n)) ∈ H
  rw [smul_smul, mul_assoc, mul_inv_cancel₀ (hp _).ne', mul_one, Int.cast_smul_eq_zsmul]
  exact H.zsmul_mem (hx _) _

theorem line_in_closure (hn : ¬ DiscreteTopology H) :
    ∃ v : E, v ≠ 0 ∧ ∀ t : ℝ, t • v ∈ closure (H : Set E) := by
  obtain ⟨v, hv, ht⟩ := unit_line_in_closure H hn
  exact ⟨v, norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero), ht⟩

end IPGeometry.SmallVectors
