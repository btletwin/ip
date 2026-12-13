import IPGeometry.OptimalDiscrete
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Basis of the projected dual lattice

Use a full integer basis for the discrete projected group. An arbitrary
real basis for its span would not determine the same lattice.
-/

open IPGeometry.Forms Module Submodule
noncomputable section
namespace IPGeometry.TorusGrid

variable {m n : ℕ} (e : Basis (Fin m) ℝ (Vec m))

theorem lattice_span : (lattice e).toIntSubmodule = span ℤ (Set.range e) := by
  ext x
  change x ∈ lattice e ↔ _
  rw [mem_lattice, mem_span_range_iff_exists_fun]
  simp only [Int.cast_smul_eq_zsmul]

theorem lattice_spans : span ℝ (lattice e : Set (Vec m)) = ⊤ := by
  change span ℝ ((lattice e).toIntSubmodule : Set (Vec m)) = ⊤
  rw [lattice_span,span_span_of_tower ℤ,e.span_eq]

theorem basis_of_discrete (H : AddSubgroup (Vec n)) [DiscreteTopology H]
    (h : span ℝ (H : Set (Vec n)) = ⊤) :
    ∃ f : Basis (Fin n) ℝ (Vec n), H = lattice f := by
  let L := H.toIntSubmodule
  letI : DiscreteTopology L := (inferInstance : DiscreteTopology H)
  letI : IsZLattice ℝ L := ⟨h⟩
  let b := IsZLattice.basis L
  refine ⟨b.ofZLatticeBasis ℝ L, AddSubgroup.toIntSubmodule.injective ?_⟩
  rw [lattice_span, b.ofZLatticeBasis_span ℝ L]

theorem projected_basis (P : Vec m →ₗ[ℝ] Vec n) (hs : Function.Surjective P)
    [DiscreteTopology ((lattice e).map P.toAddMonoidHom)] :
    ∃ f : Basis (Fin n) ℝ (Vec n), (lattice e).map P.toAddMonoidHom = lattice f := by
  apply basis_of_discrete
  change span ℝ (P '' (lattice e : Set (Vec m))) = ⊤
  rw [← Submodule.map_span,lattice_spans,Submodule.map_top,LinearMap.range_eq_top.mpr hs]

theorem optimizer_basis (hm : 0 < m) {Q : Mat m} (hq : Traced Q)
    (opt : value e Q = fullValue e)
    (P : Vec m →ₗ[ℝ] Vec n) (hs : Function.Surjective P)
    (hk : LinearMap.ker P = LinearMap.ker (action Q)) :
    ∃ f : Basis (Fin n) ℝ (Vec n), (lattice e).map P.toAddMonoidHom = lattice f := by
  letI := optimal_discrete e hm hq opt P hk
  exact projected_basis e P hs

end IPGeometry.TorusGrid
