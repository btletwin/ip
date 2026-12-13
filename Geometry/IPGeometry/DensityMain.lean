import IPGeometry.CellUpper

/-!
# Top-level comparison for the shared lattice search

Read 'main' for the bound in every rank and 'DimensionFree' for the
stronger target in Appendix A.1. The lower constant in 'main' is
absolute. The upper constant in the verified bound depends on the
dimension of the optimizer range.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.OptimizerRange
open IPGeometry.TorusGrid IPGeometry.SectionMap
open scoped Real
noncomputable section
namespace IPGeometry.Density

variable {m n : ℕ} {e : Basis m} {f : Basis n} {P : Vec m →ₗ[ℝ] Vec n}
  {Q : Mat m} {R : Mat n} {C : ℝ}

/-- The optimizer range is a lattice section of positive rank, its
projected maximum is unchanged and its determinant has the given bound. -/
def Estimate (e : Basis m) (Q : Mat m) (C : ℝ) : Prop :=
  let r := Module.finrank ℝ (LinearMap.range (action Q))
  0 < r ∧
  LinearMap.range (action Q) =
    Submodule.span ℝ {x | x ∈ lattice (dualBasis e) ∧ x ∈ LinearMap.range (action Q)} ∧
  ∃ (f : Basis r) (P : Vec m →ₗ[ℝ] Vec r) (R : Mat r), Section e Q f P R ∧
    tau e ≤ nd (dualBasis f) ∧ nd (dualBasis f) * √(fullValue e) ≤ C ∧
    nd (dualBasis f) ≤ C * ballConstant * tau e

theorem tau_section (hn : 0 < n) (hs : Section e Q f P R) :
    tau e ≤ nd (dualBasis f) := by
  have hb : BddBelow (determinants e) := by
    refine ⟨0,?_⟩
    rintro _ ⟨_,_,_,_,_,_,rfl⟩
    exact (nd_pos _).le
  refine csInf_le hb ⟨n,hn,f,P,hs.rows,?_,rfl⟩
  intro x hx
  exact (hs.primal.le (Set.mem_image_of_mem (lift P) hx)).1

theorem ratio (hm : 0 < m) {a : ℝ} (ha : 0 ≤ a) (h : a * √(fullValue e) ≤ C) :
    a ≤ C * ballConstant * tau e := by
  have hh := fullValue_pos e hm
  have hc := ballConstant_pos
  have ht := (div_le_iff₀ (by positivity)).mp (tau_bound e hm)
  calc
    a ≤ a * (tau e * (ballConstant * √(fullValue e))) := le_mul_of_one_le_right ha ht
    _ = (a * √(fullValue e)) * ballConstant * tau e := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hc.le) (tau_pos e hm).le

private theorem assemble (hm : 0 < m) (hq : Traced Q) (opt : value e Q = fullValue e)
    (hu : ∀ f : Basis (Module.finrank ℝ (LinearMap.range (action Q))),
      0 < Module.finrank ℝ (LinearMap.range (action Q)) → Interior f →
      nd (dualBasis f) * √(fullValue f) ≤ C) : Estimate e Q C := by
  obtain ⟨hr,hspan,f,P,R,hs⟩ := OptimizerRange.main e hm hq opt
  have h := hu f hr ⟨R,hs.traced,hs.optimal,hs.positive⟩
  rw [hs.same_value] at h
  exact ⟨hr,hspan,f,P,R,hs,tau_section hr hs,h,ratio hm (nd_pos _).le h⟩

theorem main (e : Basis m) (hm : 0 < m) :
    (1 / ballConstant^2) / tau e ^ 2 ≤ fullValue e ∧
    ∀ Q, Traced Q → value e Q = fullValue e →
      Estimate e Q (√(Module.finrank ℝ (LinearMap.range (action Q)) : ℝ)/2) :=
  ⟨lower e hm,fun _ hq opt => assemble hm hq opt interior_bound⟩

/-- The uniform version of both bounds in Lemma A.1. -/
def DimensionFree : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ m (e : Basis m), 0 < m →
    (1 / ballConstant^2) / tau e ^ 2 ≤ fullValue e ∧
    ∀ Q, Traced Q → value e Q = fullValue e → Estimate e Q C

theorem of_standard (hc : 0 < C) (cover : StandardBound C) : DimensionFree :=
  ⟨C,hc,fun _ e hm => ⟨lower e hm,fun _ hq opt => assemble hm hq opt
    (fun f hn hi => interior_of_standard f hn hi hc cover)⟩⟩

theorem of_stable (h : CoveringProblems.Stable) : DimensionFree := by
  obtain ⟨_,hc,cover⟩ := standard_of_stable h
  exact of_standard hc cover

end IPGeometry.Density
