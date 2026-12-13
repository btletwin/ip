import IPGeometry.SectionMap
import IPGeometry.DualBasis
import IPGeometry.KernelSpan
import IPGeometry.OptimalDiscrete

/-!
# Identifying the optimizer's range with a primal lattice section

Saturation is exact. An ambient lattice point belongs to the range
precisely when it comes from the dual of the projected lattice.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Matrix
noncomputable section
namespace IPGeometry.SectionMap

variable {m n : ℕ} {e : Basis m} {f : Basis n} {P : Vec m →ₗ[ℝ] Vec n} {Q : Mat m}

theorem lift_mem (he : (lattice e).map P.toAddMonoidHom = lattice f) (x : Vec n) :
    lift P x ∈ lattice (dualBasis e) ↔ x ∈ lattice (dualBasis f) := by
  rw [mem_dualBasis_iff,mem_dualBasis_iff,← he]
  constructor
  · rintro h _ ⟨y,hy,rfl⟩
    simpa only [adjoint] using h y hy
  · intro h y hy
    rw [adjoint]
    exact h (P y) ⟨y,hy,rfl⟩

theorem range_action (hp : OrthonormalRows P) (hq : Traced Q)
    (hk : LinearMap.ker P = LinearMap.ker (action Q)) :
    LinearMap.range (lift P) = LinearMap.range (action Q) := by
  rw [range_lift P hp,hk,RangeSpan.range_eq_ann _ (symmetric_pair hq)]

theorem section_eq (hp : OrthonormalRows P) (hq : Traced Q)
    (hk : LinearMap.ker P = LinearMap.ker (action Q))
    (he : (lattice e).map P.toAddMonoidHom = lattice f) :
    (lift P) '' (lattice (dualBasis f) : Set (Vec n)) =
      {x | x ∈ lattice (dualBasis e) ∧ x ∈ LinearMap.range (action Q)} := by
  rw [← range_action hp hq hk]
  ext x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨(lift_mem he z).mpr hz, z,rfl⟩
  · rintro ⟨hx,z,rfl⟩
    exact ⟨z,(lift_mem he z).mp hx,rfl⟩

/-- First claim of Lemma A.1. Every optimizer has a lattice-spanned range. -/
theorem optimizer_span (e : Basis m) (hm : 0 < m) (hq : Traced Q)
    (opt : value e Q = fullValue e) :
    LinearMap.range (action Q) =
      Submodule.span ℝ {x | x ∈ lattice (dualBasis e) ∧ x ∈ LinearMap.range (action Q)} := by
  letI := action_discrete e hm hq opt
  exact RangeSpan.range_span (dualBasis_dual e) _ (symmetric_pair hq)
    (kernel_span e (action Q))

end IPGeometry.SectionMap
