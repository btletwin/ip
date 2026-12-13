import IPGeometry.Averaging

/-!
# Gaussian exposure on an affine section

Write the old hidden space in orthogonal coordinates (u, r, z). Here u
ranges over the tested section of the newly visible block, r is its
orthogonal complement inside that block, and z remains hidden. The old
body contains the points (u, r₀, y) with y in the corresponding new fiber.

Only the distance identity within each fixed u and domination of the
coordinate volume by the old volume are used. The latter allows u to
range just over the projection of the feasible section.
-/

open MeasureTheory Real Set
open scoped Real

noncomputable section
namespace IPGeometry

variable {Y E R F : Type*} [MeasurableSpace Y]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup R] [InnerProductSpace ℝ R]
    [FiniteDimensional ℝ R] [MeasurableSpace R] [BorelSpace R]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]

/- The pointwise comparison integrated below. The old nearest point
can only improve on the nearest competitor constrained to the new slice. -/
omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ R] [MeasurableSpace Y] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [MeasurableSpace R] [BorelSpace R] [FiniteDimensional ℝ R]
  [MeasurableSpace F] [BorelSpace F] [FiniteDimensional ℝ F] in
theorem exposure_kernel {K : Set E} (D : Y → Body F) (T : (Y × R) × F → E) (r₀ : R)
    (contained : ∀ u y, y ∈ (D u).carrier → T ((u,r₀),y) ∈ K)
    (orthogonal : ∀ u r z y, dist (T ((u,r),z)) (T ((u,r₀),y)) ^ 2 =
      dist z y ^ 2 + ‖r-r₀‖ ^ 2) (u : Y) (r : R) (z : F) :
    kernel (D u).carrier z * exp (-π * ‖r-r₀‖^2) ≤ kernel K (T ((u,r),z)) := by
  obtain ⟨y,hy,he⟩ := (D u).compact.exists_infDist_eq_dist (D u).inhabited z
  rw [kernel, kernel, ← exp_add, exp_le_exp, ← mul_add, he, ← orthogonal u]
  exact mul_le_mul_of_nonpos_left (pow_le_pow_left₀ Metric.infDist_nonneg
    (Metric.infDist_le_dist_of_mem (contained u y hy)) 2) (neg_nonpos.mpr pi_pos.le)

/-- The unnormalized exposed section has total Wills weight bounded by
the old Wills functional. Covers sections of dimension zero as well. -/
theorem exposure_integral [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
    {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) {D : Y → Body F}
    (hD : IsCompact (graph D)) (μ : Measure Y) [IsFiniteMeasure μ]
    (T : (Y × R) × F → E) (hm : Measurable T)
    (hvol : Measure.map T ((μ.prod volume).prod volume) ≤ volume)
    (r₀ : R) (contained : ∀ u y, y ∈ (D u).carrier → T ((u,r₀),y) ∈ K)
    (orthogonal : ∀ u r z y, dist (T ((u,r),z)) (T ((u,r₀),y)) ^ 2 =
      dist z y ^ 2 + ‖r-r₀‖ ^ 2) :
    Family.total D μ ≤ wills K := by
  let g (r : R) := exp (-π * ‖r-r₀‖^2)
  have ht : (∫ r, g r) = 1 := by
    have he : (∫ r, g r) = ∫ r : R, exp (-π * ‖r‖^2) := integral_sub_right_eq_self (fun r : R => exp (-π * ‖r‖^2)) r₀
    rw [GaussianFourier.integral_rexp_neg_mul_sq_norm pi_pos, div_self pi_ne_zero, one_rpow] at he
    exact he
  have hi := kernel_integrable hc hn
  have hi' := hi.mono_measure hvol
  have hj := hi'.comp_measurable hm
  let f (u : Y) := wills (D u).carrier
  have hf : Integrable f μ := Family.integrable_mass hD μ
  have hg : Integrable g := Integrable.of_integral_ne_zero (ht.symm ▸ one_ne_zero)
  calc
    _ = ∫ p : Y × R, f p.1 * g p.2 ∂μ.prod volume := by
      rw [integral_prod_mul, ht, mul_one]
      rfl
    _ ≤ ∫ p : Y × R, ∫ z : F, (kernel K ∘ T) (p,z) ∂volume ∂μ.prod volume := by
      apply integral_mono_ae (hf.mul_prod hg) hj.integral_prod_left
      filter_upwards [hj.prod_right_ae] with p hp
      change (∫ z, kernel (D p.1).carrier z) * g p.2 ≤ _
      rw [← integral_mul_const]
      exact integral_mono ((D p.1).int_kernel.mul_const _) hp
        (exposure_kernel D T r₀ contained orthogonal p.1 p.2)
    _ = ∫ z, kernel K z ∂Measure.map T ((μ.prod volume).prod volume) := by
      rw [← integral_prod _ hj, integral_map hm.aemeasurable hi'.aestronglyMeasurable]
      rfl
    _ ≤ _ := integral_mono_measure hvol (Filter.Eventually.of_forall fun _ => (exp_pos _).le) hi

end IPGeometry
