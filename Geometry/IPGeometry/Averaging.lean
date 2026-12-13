import IPGeometry.Family

/-!
# The log derivative and finite price of the total Gaussian weight

The base measure may be the visible volume measure or the measure on a
section. Integrate the two linear estimates *before* taking logarithms,
so the derivative is averaged with the original Gaussian mass.
-/

open MeasureTheory Real Set
open scoped Real
noncomputable section
namespace IPGeometry.Family

variable {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

def total (D : Y → Body E) (μ : Measure Y) := ∫ y, wills (D y).carrier ∂μ

def covariance (D : Y → Body E) (μ : Measure Y) (v : E) :=
  ∫ y, (D y).moment v 2 ∂μ

def M (D : Y → Body E) (μ : Measure Y) (v : E) :=
  1 - 2*π*covariance D μ v / total D μ

def deform (D : Y → Body E) (v : E) (s : ℝ) (y : Y) := (D y).expanded v s

variable {D : Y → Body E} (hD : IsCompact (graph D))
    (μ : Measure Y) [IsFiniteMeasure μ] {v : E}
include hD

theorem integrable_two (hv : ‖v‖ = 1) :
    Integrable (fun y => (D y).moment v 2) μ := by
  have he : (fun y => (D y).moment v 2) =
      fun y => (1 - (D y).M v) * wills (D y).carrier / (2*π) := by
    funext y
    rw [Body.M, sub_sub_cancel, div_mul_cancel₀ _ (D y).pos.ne', mul_div_cancel_left₀ _ (by positivity)]
  have hm : Measurable (fun y => (D y).moment v 2) := by
    rw [he]
    exact ((measurable_const.sub (measurable_M hD hv)).mul (measurable_mass hD)).div_const _
  apply ((integrable_mass hD μ).div_const (2*π)).mono' hm.aestronglyMeasurable
  filter_upwards with y
  have h : 0 ≤ (D y).moment v 2 :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  rw [Real.norm_of_nonneg h, le_div_iff₀ (by positivity), mul_comm]
  exact (D y).moment_two hv

theorem integrable_pulled (hv : ‖v‖ = 1) (s : ℝ) :
    Integrable (fun y => (D y).pulled v s) μ := by
  have he : (fun y => (D y).pulled v s) =
      fun y => wills ((D y).expanded v s).carrier / exp s := by
    funext y
    change _ = wills (stretchMap v s '' (D y).carrier) / _
    rw [(D y).change_variables hv, mul_div_cancel_left₀ _ (exp_pos _).ne']
  rw [he]
  exact (integrable_mass (stretched_graph hD v s) μ).div_const _

variable [NeZero μ]

theorem total_pos : 0 < total D μ := by
  apply (integral_pos_iff_support_of_nonneg (fun y => (D y).pos.le) (integrable_mass hD μ)).mpr
  have he : Function.support (fun y => wills (D y).carrier) = univ := by
    ext y
    exact iff_of_true (D y).pos.ne' (mem_univ y)
  rw [he]
  exact Measure.measure_univ_pos.mpr (NeZero.ne μ)

theorem M_bounds (hv : ‖v‖ = 1) : 0 ≤ M D μ v ∧ M D μ v ≤ 1 := by
  have hp := total_pos hD μ
  have hc : 0 ≤ covariance D μ v :=
    integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  unfold M
  refine ⟨sub_nonneg.mpr ((div_le_one hp).mpr ?_), sub_le_self _ (by positivity)⟩
  rw [covariance, ← integral_const_mul]
  exact integral_mono ((integrable_two hD μ hv).const_mul _) (integrable_mass hD μ)
    (fun y => (D y).moment_two hv)

theorem finite_stretch (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10) :
    |log (total (deform D v s) μ / total D μ) - s * M D μ v| ≤
      (10 + 8*π^2*exp π)*s^2 := by
  have hW := integrable_mass hD μ
  have hI := integrable_pulled hD μ hv s
  have ha := integrable_two hD μ hv
  have he : total (deform D v s) μ = exp s * ∫ y, (D y).pulled v s ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun y => (D y).change_variables hv s)
  have hp := total_pos (stretched_graph hD v s) μ
  change 0 < total (deform D v s) μ at hp
  rw [he] at hp ⊢
  have h₁ := hW.sub' (ha.const_mul (2*s*π))
  refine log_price (b := 2*exp π*total D μ) hs hu (total_pos hD μ)
    (pos_of_mul_pos_right hp (exp_pos _).le) ?_ ?_ le_rfl ?_ ?_
  · exact integral_nonneg fun _ => integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (exp_pos _).le
  · rw [covariance, ← integral_const_mul]
    exact integral_mono (ha.const_mul _) hW (fun y => (D y).moment_two hv)
  · have h₂ := (ha.const_mul (8*π)).const_mul (s^2)
    have h := integral_mono (h₁.sub' h₂) hI (fun y => (D y).pulled_lower hv hs hu)
    rw [integral_sub h₁ h₂, integral_sub hW (ha.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul] at h
    exact h
  · have hb := hW.const_mul (2*exp π)
    have h₂ := (ha.const_mul (4*π)).add'' (hb.const_mul (4*π^2))
    have h := integral_mono hI (h₁.add'' (h₂.const_mul (s^2))) (fun y =>
      ((D y).pulled_upper hv hs).trans (add_le_add_left
        (mul_le_mul_of_nonneg_left (add_le_add_left (mul_le_mul_of_nonneg_left
          ((D y).moment_four hv) (by positivity)) _) (sq_nonneg _)) _))
    rw [integral_add h₁ (h₂.const_mul _), integral_sub hW (ha.const_mul _), integral_const_mul,
      integral_const_mul, integral_add (ha.const_mul _) (hb.const_mul _), integral_const_mul,
      integral_const_mul, integral_const_mul] at h
    exact h

theorem log_derivative (hv : ‖v‖ = 1) :
    HasDerivWithinAt (fun s => log (total (deform D v s) μ)) (M D μ v) (Ici 0) 0 := by
  have h₀ : total (deform D v 0) μ = total D μ := by
    apply integral_congr_ae
    filter_upwards with y
    exact congrArg wills ((D y).stretch_zero v)
  apply right_log_derivative (C := 10 + 8*π^2*exp π)
  intro s hs hu
  have h := finite_stretch hD μ hv hs hu
  have hp : 0 < total (deform D v s) μ := total_pos (stretched_graph hD v s) μ
  rw [log_div hp.ne' (total_pos hD μ).ne'] at h
  rw [h₀]
  exact h

end IPGeometry.Family
