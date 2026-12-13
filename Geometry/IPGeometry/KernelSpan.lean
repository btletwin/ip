import IPGeometry.Recurrence
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Discrete images give lattice-spanned kernels

A close return modulo the lattice to a multiple of a kernel vector
maps close to zero. Discreteness forces the approximating lattice point
to belong to the kernel itself. Dividing by the return time gives
arbitrarily good approximations within the real span.
-/

namespace IPGeometry.TorusGrid

open IPGeometry.Forms

variable {m : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m)) (L : Vec m →ₗ[ℝ] Vec m)
    [DiscreteTopology ((lattice e).map L.toAddMonoidHom)]

private theorem image_separation :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ lattice e, ‖L y‖ < δ → L y = 0 := by
  let H := (lattice e).map L.toAddMonoidHom
  obtain ⟨δ,hδ,h⟩ := Metric.isOpen_singleton_iff.mp (isOpen_discrete ({0} : Set H))
  refine ⟨δ,hδ,?_⟩
  intro y hy hsmall
  let u : H := ⟨L y,AddSubgroup.mem_map.mpr ⟨y,hy,rfl⟩⟩
  have hu : dist u 0 < δ := by rw [dist_zero_right]; exact hsmall
  exact congrArg Subtype.val (h u hu)

theorem kernel_span : LinearMap.ker L =
    Submodule.span ℝ {x | x ∈ lattice e ∧ L x = 0} := by
  apply le_antisymm
  · intro v hv
    have hv' := LinearMap.mem_ker.mp hv
    let S := Submodule.span ℝ {x | x ∈ lattice e ∧ L x = 0}
    change v ∈ (S : Set (Vec m))
    rw [← S.closed_of_finiteDimensional.closure_eq]
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    rcases eq_or_ne v 0 with h | h
    · exact ⟨0,S.zero_mem,by rwa [h,dist_self]⟩
    obtain ⟨δ,hδ,hsep⟩ := image_separation e L
    obtain ⟨η,hη,hcont⟩ := Metric.continuous_iff.mp L.continuous_of_finiteDimensional 0 δ hδ
    obtain ⟨n,hn,z,_,hclose⟩ := recurrence_nat e h (lt_min hε hη) 0
    obtain ⟨he,hη'⟩ := lt_min_iff.mp hclose
    have hz : vector e z ∈ lattice e := AddMonoidHom.mem_range.mpr ⟨z,rfl⟩
    have hsmall := hcont ((n:ℝ) • v - vector e z) (by rwa [dist_zero_right])
    rw [map_zero, dist_zero_right, map_sub, map_smul, hv', smul_zero,
      zero_sub, norm_neg] at hsmall
    have hm : vector e z ∈ S := Submodule.subset_span ⟨hz,hsep _ hz hsmall⟩
    refine ⟨(n:ℝ)⁻¹ • vector e z,S.smul_mem _ hm,?_⟩
    have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
    have hpos : 0 < (n:ℝ) := by positivity
    have hi : ‖(n:ℝ)⁻¹‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact inv_le_one_of_one_le₀ hn'
    rw [dist_eq_norm, show v - (n:ℝ)⁻¹ • vector e z =
        (n:ℝ)⁻¹ • ((n:ℝ) • v - vector e z) by
          rw [smul_sub, inv_smul_smul₀ hpos.ne'],norm_smul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) hi) he
  · exact Submodule.span_le.mpr fun _ hx => LinearMap.mem_ker.mpr hx.2

/-- A real basis extracted from the kernel lattice, indexed by the
dimension of the kernel. -/
theorem kernel_family :
    ∃ f : Fin (Module.finrank ℝ (LinearMap.ker L)) → Vec m,
      (∀ i, f i ∈ lattice e ∧ L (f i) = 0) ∧
      Submodule.span ℝ (Set.range f) = LinearMap.ker L ∧ LinearIndependent ℝ f := by
  rw [kernel_span e L]
  exact Submodule.exists_fun_fin_finrank_span_eq ℝ {x | x ∈ lattice e ∧ L x = 0}

/-- Integer coefficient witnesses in the supplied lattice basis. -/
theorem kernel_coefficients :
    ∃ z : Fin (Module.finrank ℝ (LinearMap.ker L)) → IP.Point m,
      (∀ i, L (vector e (z i)) = 0) ∧
      Submodule.span ℝ (Set.range fun i => vector e (z i)) = LinearMap.ker L ∧
      LinearIndependent ℝ (fun i => vector e (z i)) := by
  obtain ⟨f,hf,hs,hl⟩ := kernel_family e L
  choose z hz using fun i => AddMonoidHom.mem_range.mp
    (show f i ∈ (vector e).range from (hf i).1)
  refine ⟨z,fun i => by rw [hz]; exact (hf i).2,?_,?_⟩
  · simpa only [hz] using hs
  · simpa only [hz] using hl

end IPGeometry.TorusGrid
