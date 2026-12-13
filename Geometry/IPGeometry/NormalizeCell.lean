import IPGeometry.CoveringProblems
import IPGeometry.Forms
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# From scalar covariance to an isotropic Euclidean body

Transport volume by the inverse of the coordinate change. Haar
uniqueness supplies one common factor for mass and both moments,
so the normalized covariance uses the same change of variables even
in dimension zero.
-/

open MeasureTheory IPGeometry.CoveringProblems
open scoped Matrix InnerProductSpace ENNReal
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ}

/-- A linear change of coordinates rescales all moments and mass by the same factor. -/
private theorem transport (T : Vec m ≃L[ℝ] Space m) (K : Set (Vec m)) :
    ∃ c : ℝ, volume.real (T '' K) = c * volume.real K ∧
      ∀ f : Space m → ℝ, (∫ x in T '' K, f x) = c * ∫ x in K, f (T x) := by
  let a : ℝ≥0∞ := Measure.addHaarScalarFactor (volume.map T.symm) volume
  have hm : volume.map T.symm = a • volume :=
    Measure.isAddLeftInvariant_eq_smul _ _
  have he : T.symm ⁻¹' K = T '' K := congrFun T.toHomeomorph.preimage_symm K
  have h (f : Space m → ℝ) :
      (∫ x in T '' K, f x) = a.toReal * ∫ x in K, f (T x) := by
    have ht := setIntegral_map_equiv (μ := volume) T.symm.toHomeomorph.toMeasurableEquiv
      (fun x => f (T x)) K
    change (∫ x in K, f (T x) ∂volume.map T.symm) =
      (∫ x in T.symm ⁻¹' K, f (T (T.symm x))) at ht
    rw [he, hm, Measure.restrict_smul, integral_smul_measure, smul_eq_mul] at ht
    simpa only [ContinuousLinearEquiv.apply_symm_apply] using ht.symm
  refine ⟨a.toReal, ?_, h⟩
  simpa only [setIntegral_one_eq_measureReal] using h (fun _ => 1)

theorem normalize_cell {K : Set (Vec m)} {s : ℝ} (hs : 0 < s)
    (hc : IsCompact K) (hv : Convex ℝ K) (hi : (interior K).Nonempty)
    (h₁ : ∀ v : Vec m, (∫ x in K, v ⬝ᵥ x) = 0)
    (h₂ : ∀ v : Vec m, (∫ x in K, (v ⬝ᵥ x)^2) = volume.real K * s^2 * energy v) :
    CoveringProblems.Isotropic ((fun x : Vec m => WithLp.toLp 2 (s⁻¹ • x)) '' K) := by
  let T : Vec m ≃L[ℝ] Space m :=
    ((LinearEquiv.smulOfNeZero ℝ (Vec m) s⁻¹ (inv_ne_zero hs.ne')).trans
      (WithLp.linearEquiv 2 ℝ (Vec m)).symm).toContinuousLinearEquiv
  change CoveringProblems.Isotropic (T '' K)
  refine ⟨⟨hc.image T.continuous, hv.linear_image T.toLinearEquiv.toLinearMap, ?_⟩, ?_⟩
  · change (interior (T.toHomeomorph '' K)).Nonempty
    rw [← T.toHomeomorph.image_interior]
    exact hi.image _
  obtain ⟨c, hcvol, hT⟩ := transport T K
  intro v
  have hp (x : Vec m) : ⟪v,T x⟫_ℝ = s⁻¹ * (v.ofLp ⬝ᵥ x) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
    change (s⁻¹ • x) ⬝ᵥ v.ofLp = _
    rw [smul_dotProduct, smul_eq_mul, dotProduct_comm]
  have he : energy v.ofLp = ‖v‖^2 := by
    simp only [energy, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    rfl
  constructor
  · rw [hT]
    simp_rw [hp]
    rw [integral_const_mul, h₁, mul_zero, mul_zero]
  · change (∫ x in T '' K, ⟪v,x⟫_ℝ^2) = volume.real (T '' K) * ‖v‖^2
    rw [hT, hcvol]
    simp_rw [hp, mul_pow]
    rw [integral_const_mul, h₂, he]
    field_simp

end IPGeometry.Forms
