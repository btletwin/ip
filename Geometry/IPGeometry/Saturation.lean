import IPGeometry.SectionMap
import IPGeometry.DualBasis
import IPGeometry.ProjectedBasis
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Orthonormal coordinates for saturated lattice sections

The coordinates come from an orthonormal basis of the real subspace.
Pulling the entire primal lattice back through the isometric embedding
retains all of its points in the subspace. This group is discrete, and
the lattice-span equality makes it full dimensional in the coordinates.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Matrix InnerProductSpace
noncomputable section
namespace IPGeometry.Saturation

variable {m n : ℕ}

private theorem orthogonal_frame (S : Submodule ℝ (Vec m)) :
    ∃ u : Module.Basis (Fin (Module.finrank ℝ S)) ℝ S,
      ∀ i j, (u i).val ⬝ᵥ (u j).val = (Pi.single i 1 : Vec (Module.finrank ℝ S)) j := by
  let f : Vec m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Vec m)).symm
  let U := S.map f.toLinearMap
  let T : S ≃ₗ[ℝ] U := f.submoduleMap S
  let e := (stdOrthonormalBasis ℝ U).reindex (finCongr T.finrank_eq.symm)
  refine ⟨e.toBasis.map T.symm, ?_⟩
  intro i j
  have h : ⟪(e j).val, (e i).val⟫_ℝ = (Pi.single i 1 : Vec (Module.finrank ℝ S)) j := by
    change ⟪e j, e i⟫_ℝ = _
    rw [← e.repr_apply_apply, e.repr_self]
    simp [EuclideanSpace.single_apply, Pi.single_apply]
  rw [EuclideanSpace.inner_eq_star_dotProduct] at h
  change WithLp.ofLp (e i).val ⬝ᵥ WithLp.ofLp (e j).val = _
  simpa only [star_trivial] using h

theorem exists_projection (S : Submodule ℝ (Vec m)) :
    let n := Module.finrank ℝ S
    ∃ P : Vec m →ₗ[ℝ] Vec n, OrthonormalRows P ∧ LinearMap.range (SectionMap.lift P) = S := by
  obtain ⟨u, hu⟩ := orthogonal_frame S
  let P : Vec m →ₗ[ℝ] Vec (Module.finrank ℝ S) := {
    toFun := fun x i => (u i).val ⬝ᵥ x
    map_add' := by intro x y; funext i; exact dotProduct_add _ _ _
    map_smul' := by intro t x; funext i; exact dotProduct_smul t (u i).val x }
  have hentry (i j) : P (Pi.single j 1) i = (u i).val j :=
    dotProduct_single_one (u i).val j
  refine ⟨P, ?_, ?_⟩
  · intro i j
    simp only [hentry]
    exact hu i j
  have hl (x : Vec (Module.finrank ℝ S)) :
      SectionMap.lift P x = (u.equivFun.symm x).val := by
    change SectionMap.lift P x = S.subtype (u.equivFun.symm x)
    rw [u.equivFun_symm_apply, map_sum]
    funext k
    rw [Finset.sum_apply]
    change (∑ i, P (Pi.single k 1) i * x i) = _
    apply Finset.sum_congr rfl
    intro i _
    rw [map_smul]
    change P (Pi.single k 1) i * x i = x i * (u i).val k
    rw [hentry, mul_comm]
  ext y
  constructor
  · rintro ⟨x,rfl⟩
    rw [hl]
    exact (u.equivFun.symm x).property
  · intro hy
    refine ⟨u.equivFun ⟨y,hy⟩, ?_⟩
    rw [hl, LinearEquiv.symm_apply_apply]

theorem exists_basis (e : Basis m) (S : Submodule ℝ (Vec m))
    (hS : S = Submodule.span ℝ {x | x ∈ lattice (dualBasis e) ∧ x ∈ S}) :
    let n := Module.finrank ℝ S
    ∃ (f : Basis n) (P : Vec m →ₗ[ℝ] Vec n), OrthonormalRows P ∧
      LinearMap.range (SectionMap.lift P) = S ∧
      (SectionMap.lift P) '' (lattice (dualBasis f) : Set (Vec n)) =
        {x | x ∈ lattice (dualBasis e) ∧ x ∈ S} := by
  obtain ⟨P,hp,hr⟩ := exists_projection S
  let L := SectionMap.lift P
  have hi : Function.Injective L := Function.LeftInverse.injective (SectionMap.retract P hp)
  let H := (lattice (dualBasis e)).comap L.toAddMonoidHom
  letI : DiscreteTopology H := by
    letI : DiscreteTopology (lattice (dualBasis e) : Set (Vec m)) :=
      lattice_discrete (dualBasis e)
    change DiscreteTopology (L ⁻¹' (lattice (dualBasis e) : Set (Vec m)))
    exact DiscreteTopology.preimage_of_continuous_injective _
      L.continuous_of_finiteDimensional hi
  have him : L '' (H : Set (Vec (Module.finrank ℝ S))) =
      {x | x ∈ lattice (dualBasis e) ∧ x ∈ S} := by
    change L '' (L ⁻¹' (lattice (dualBasis e) : Set (Vec m))) = _
    rw [Set.image_preimage_eq_inter_range]
    exact congrArg (fun W : Submodule ℝ (Vec m) =>
      (lattice (dualBasis e) : Set (Vec m)) ∩ (W : Set (Vec m))) hr
  have hspan : Submodule.span ℝ (H : Set (Vec (Module.finrank ℝ S))) = ⊤ := by
    apply Submodule.map_injective_of_injective hi
    rw [Submodule.map_span, him, ← hS, Submodule.map_top]
    exact hr.symm
  obtain ⟨d, hd⟩ := basis_of_discrete H hspan
  refine ⟨dualBasis d, P, hp, hr, ?_⟩
  rw [dualBasis_involutive, ← hd]
  exact him

end IPGeometry.Saturation
