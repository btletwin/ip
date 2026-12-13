import IPGeometry.OptimalPeriod
import IPGeometry.SmallVectors

/-!
# Discrete projected lattices at every maximizer

For any linear map with the same kernel as the optimizer take a linear
section on the image. A line in the closure of the projected lattice
would lift through that section to a line of periods. Optimality forces
the lifted line into the kernel, contradicting the section identity.
-/

open IPGeometry.TorusGrid
open Set
noncomputable section
namespace IPGeometry.Forms

variable {m n : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m)) {Q : Mat m}

private theorem section_exists (P : Vec m →ₗ[ℝ] Vec n) :
    ∃ T : Vec n →ₗ[ℝ] Vec m, ∀ x, P (T (P x)) = P x := by
  obtain ⟨g,hg⟩ := P.rangeRestrict.exists_rightInverse_of_surjective P.range_rangeRestrict
  obtain ⟨T,hT⟩ := g.exists_extend
  refine ⟨T,fun x => ?_⟩
  have he : T (P x) = g (P.rangeRestrict x) := LinearMap.congr_fun hT (P.rangeRestrict x)
  rw [he]
  exact congrArg Subtype.val (LinearMap.congr_fun hg (P.rangeRestrict x))

theorem optimal_discrete (hm : 0 < m) (hq : Traced Q) (opt : value e Q = fullValue e)
    (P : Vec m →ₗ[ℝ] Vec n) (hk : LinearMap.ker P = LinearMap.ker (action Q)) :
    DiscreteTopology ((lattice e).map P.toAddMonoidHom) := by
  obtain ⟨T,hT⟩ := section_exists P
  have htc := T.continuous_of_finiteDimensional
  have hpc := P.continuous_of_finiteDimensional
  let S := {y : Vec n | P (T y) = y ∧ distanceSq (lattice e) Q (T y) = 0}
  have hs : IsClosed S := (isClosed_eq (hpc.comp htc) continuous_id).inter
    (isClosed_eq ((continuous_distanceSq (lattice e) hm hq).comp htc) continuous_const)
  have he : closure (((lattice e).map P.toAddMonoidHom) : Set (Vec n)) ⊆ S := by
    apply closure_minimal _ hs
    rintro _ ⟨x,hx,rfl⟩
    refine ⟨hT x,?_⟩
    have hker : T (P x) - x ∈ LinearMap.ker P := by
      rw [LinearMap.mem_ker, map_sub,hT,sub_self]
    rw [hk,LinearMap.mem_ker] at hker
    have hz := (optimal_period_iff e hm hq opt _).mpr hker 1
    rw [one_smul, sub_eq_add_neg, distanceSq_shift hq _ ((lattice e).neg_mem hx)] at hz
    exact hz
  by_contra nondiscrete
  obtain ⟨v,hv,hline⟩ := SmallVectors.line_in_closure _ nondiscrete
  have hfix : P (T v) = v := (he (by simpa using hline 1 : v ∈
    closure (((lattice e).map P.toAddMonoidHom) : Set (Vec n)))).1
  have hz : T v ∈ LinearMap.ker P := by
    rw [hk,LinearMap.mem_ker,← optimal_period_iff e hm hq opt]
    intro t
    rw [← map_smul]
    exact (he (hline t)).2
  exact hv (hfix.symm.trans hz)

theorem action_discrete (hm : 0 < m) (hq : Traced Q) (opt : value e Q = fullValue e) :
    DiscreteTopology ((lattice e).map (action Q).toAddMonoidHom) :=
  optimal_discrete e hm hq opt _ rfl

end IPGeometry.Forms
