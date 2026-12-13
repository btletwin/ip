import IPGeometry.TorusResidues
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Normalized torus measure and nearest lattice vectors

The real basis supplies discreteness, compactness of the quotient, and
attainment of every distance. Haar measure is normalized on the whole
quotient. These facts discharge the ambient hypotheses of the grid bound.
-/

noncomputable section
open MeasureTheory Set
namespace IPGeometry.TorusGrid

variable {m p : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Module.Basis (Fin m) ℝ E)

/-- The open coordinate cube of radius one isolates the zero lattice point. -/
instance lattice_discrete : DiscreteTopology (lattice e) := by
  letI : FiniteDimensional ℝ E := Module.Finite.of_basis e
  have hc : Continuous e.equivFun := e.equivFun.toContinuousLinearEquiv.continuous
  have h (i : Fin m) : Continuous (fun x : lattice e => e.equivFun x.val i) :=
    (continuous_apply i).comp (hc.comp continuous_subtype_val)
  let U : Set (lattice e) := {x | ∀ i, e.equivFun x.val i ∈ Ioo (-1 : ℝ) 1}
  have ho : IsOpen U := by
    rw [show U = ⋂ i, {x : lattice e | e.equivFun x.val i ∈ Ioo (-1 : ℝ) 1} by
      exact setOf_forall _]
    exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (h i)
  have hz : U = {0} := by
    ext x
    constructor
    · intro hx
      obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp
        (show x.val ∈ (vector e).range from x.property)
      have hvec : e.equivFun x.val = fun i => (z i : ℝ) := by
        rw [← hz]
        exact e.equivFun.apply_symm_apply _
      have h0 : z = 0 := by
        funext i
        have hh := hx i
        rw [hvec] at hh
        change (-1:ℝ) < (z i : ℝ) ∧ (z i : ℝ) < 1 at hh
        have hl : -1 < z i := by exact_mod_cast hh.1
        have hr : z i < 1 := by exact_mod_cast hh.2
        change z i = 0
        omega
      apply mem_singleton_iff.mpr
      apply Subtype.ext
      rw [← hz, h0, map_zero]
      rfl
    · rintro rfl
      intro i
      change e.equivFun (0 : E) i ∈ _
      simp
  rw [discreteTopology_iff_isOpen_singleton_zero, ← hz]
  exact ho

theorem lattice_closed : IsClosed (lattice e : Set E) := AddSubgroup.isClosed_of_discrete

/-- In particular the infimum defining the objective admits an actual
closest vector, including for points on the boundary of a Voronoi cell. -/
theorem closest (x : E) :
    ∃ y ∈ lattice e, Metric.infDist x (lattice e : Set E) = ‖x-y‖ := by
  letI : FiniteDimensional ℝ E := Module.Finite.of_basis e
  obtain ⟨y, hy, he⟩ := (lattice_closed e).exists_infDist_eq_dist ⟨0, (lattice e).zero_mem⟩ x
  exact ⟨y, hy, he.trans (dist_eq_norm x y)⟩

theorem closest_coefficients (x : E) :
    ∃ z : Fin m → ℤ, Metric.infDist x (lattice e : Set E) = ‖x - vector e z‖ := by
  obtain ⟨y, hy, he⟩ := closest e x
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show y ∈ (vector e).range from hy)
  exact ⟨z, he⟩

instance latticeCompact : CompactSpace (E ⧸ lattice e) := torus_compact e

private def whole (G : Type*) [TopologicalSpace G] [CompactSpace G] [Nonempty G] :
    TopologicalSpace.PositiveCompacts G :=
  ⟨⟨univ, isCompact_univ⟩, by simp⟩

section Haar
variable [MeasurableSpace (E ⧸ lattice e)] [BorelSpace (E ⧸ lattice e)]

/-- The additive Haar measure normalized on the entire torus. -/
def haar : Measure (E ⧸ lattice e) := Measure.addHaarMeasure (whole (E ⧸ lattice e))

instance haar_probability : IsProbabilityMeasure (haar e) :=
  ⟨Measure.addHaarMeasure_self (K₀ := whole (E ⧸ lattice e))⟩

instance haar_left : (haar e).IsAddLeftInvariant := by
  unfold haar
  infer_instance

theorem haar_range (z : E ⧸ lattice e) : ‖z‖^2 ≤ 4 * f (haar e) :=
  sq_le_four (haar e) z

theorem haar_relative {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hp : 20/b ≤ (p:ℝ)) :
    |(∑ c : Fin m → Fin p,
      Metric.infDist ((p:ℝ)⁻¹ • ∑ i, ((c i).val : ℝ) • e i) (lattice e : Set E) ^ 2) /
      Fintype.card (Fin m → Fin p) - f (haar e)| ≤ b * f (haar e) :=
  relative_residues e (haar e) hb hb' hp

end Haar

/-- The image of a normalized Haar law under a continuous surjective
additive homomorphism is the normalized Haar law on the target. -/
theorem map_uniform {G H : Type*} [SeminormedAddCommGroup G] [SeminormedAddCommGroup H]
    [CompactSpace H] [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) (ν : Measure H) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure ν] [ν.IsAddLeftInvariant] (q : G →+ H)
    (hc : Continuous q) (hs : Function.Surjective q) :
    μ.map q = ν := by
  letI : (μ.map q).IsAddLeftInvariant :=
    isAddLeftInvariant_map (μ := μ) q.toAddHom hc.measurable hs
  have hi : μ.map q (whole H : Set H) = 1 := by
    change μ.map q univ = 1
    rw [Measure.map_apply hc.measurable MeasurableSet.univ, preimage_univ, measure_univ]
  exact ((Measure.addHaarMeasure_eq_iff (whole H) (μ.map q)).mpr hi).symm.trans
    ((Measure.addHaarMeasure_eq_iff (whole H) ν).mpr measure_univ)

end IPGeometry.TorusGrid
