import IPGeometry.Expansion
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Calculus.Deriv.Slope

/-!
# Integrability over visible coordinates

Index the fibers by the actual projection of the compact feasible set.
Only compactness of the graph and convexity of the individual nonempty
fibers are needed. Measurability of directional moments follows from
the derivative formula, without a measurable selection of projections.
-/

open MeasureTheory Real Filter Set
open scoped Real Topology
noncomputable section

namespace IPGeometry
variable {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def graph (D : Y → Body E) : Set (Y × E) := {p | p.2 ∈ (D p.1).carrier}

namespace Family

variable {D : Y → Body E} (hD : IsCompact (graph D))
include hD

omit [MeasurableSpace Y] [BorelSpace Y] [T2Space Y]
  [MeasurableSpace E] [BorelSpace E] in
theorem stretched_graph (v : E) (s : ℝ) :
    IsCompact (graph (fun y => (D y).expanded v s)) := by
  let f (p : Y × E) := (p.1, stretchMap v s p.2)
  have hc : Continuous f :=
    continuous_fst.prodMk ((stretchMap v s).continuous_of_finiteDimensional.comp continuous_snd)
  convert hD.image hc using 1
  ext ⟨y,x⟩
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(y,z),hz,rfl⟩
  · rintro ⟨⟨a,b⟩,hb,h⟩
    change (a, stretchMap v s b) = (y,x) at h
    cases h
    exact ⟨b,hb,rfl⟩

variable [SecondCountableTopology E]

theorem measurable_distance :
    Measurable (fun p : Y × E => Metric.infDist p.2 (D p.1).carrier) := by
  apply measurable_of_Iic
  intro a
  let f (p : (Y × E) × E) : Y × E := (p.1.1,p.1.2+p.2)
  have hc : Continuous f :=
    continuous_fst.fst.prodMk (continuous_fst.snd.add continuous_snd)
  have h := (hD.prod (isCompact_closedBall (0:E) a)).image hc
  convert h.measurableSet using 1
  ext ⟨y,x⟩
  change Metric.infDist x (D y).carrier ≤ a ↔ _
  constructor
  · intro ha
    obtain ⟨z,hz,he⟩ := (D y).compact.exists_infDist_eq_dist (D y).inhabited x
    refine ⟨((y,z),x-z),⟨hz,?_⟩,?_⟩
    · simpa only [Metric.mem_closedBall, he, dist_eq_norm, sub_zero] using ha
    · simp [f]
  · rintro ⟨⟨⟨b,z⟩,w⟩,⟨hz,hw⟩,he⟩
    change (b,z+w) = (y,x) at he
    cases he
    apply (Metric.infDist_le_dist_of_mem (show z ∈ (D y).carrier from hz)).trans
    simpa [Metric.mem_closedBall, dist_eq_norm] using hw

theorem measurable_mass :
    Measurable (fun y => wills (D y).carrier) := by
  have h : Measurable (fun p : Y × E => kernel (D p.1).carrier p.2) :=
    (measurable_const.mul ((measurable_distance hD).pow_const 2)).exp
  exact (h.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable

theorem measurable_M {v : E} (hv : ‖v‖ = 1) :
    Measurable (fun y => (D y).M v) := by
  let F (y : Y) (s : ℝ) := log (wills (stretchMap v s '' (D y).carrier))
  have hm (s : ℝ) : Measurable (fun y => F y s) :=
    (measurable_mass (stretched_graph hD v s)).log
  apply measurable_of_tendsto_metrizable' (f := fun s y => slope (F y) 0 s) (𝓝[>] 0)
  · intro s
    simp_rw [slope_def_field]
    exact ((hm s).sub (hm 0)).div_const _
  · apply tendsto_pi_nhds.mpr
    intro y
    exact (hasDerivWithinAt_iff_tendsto_slope' (show (0:ℝ) ∉ Ioi 0 by simp)).mp
      (((D y).log_derivative hv).mono Ioi_subset_Ici_self)

variable (μ : Measure Y) [IsFiniteMeasure μ]

theorem integrable_mass : Integrable (fun y => wills (D y).carrier) μ := by
  let K := Prod.snd '' graph D
  apply (integrable_const (μ := μ) (wills K)).mono' (measurable_mass hD).aestronglyMeasurable
  filter_upwards with y
  have hsub : (D y).carrier ⊆ K := fun z hz => ⟨(y,z),hz,rfl⟩
  rw [Real.norm_of_nonneg (D y).pos.le]
  apply integral_mono (D y).int_kernel (kernel_integrable (hD.image continuous_snd)
    ((D y).inhabited.mono hsub))
  intro z
  apply exp_le_exp.mpr
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_infDist_of_subset hsub (D y).inhabited) 2) (neg_nonpos.mpr pi_pos.le)

end Family
end IPGeometry
