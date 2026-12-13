import IPGeometry.ShortSection
import IPGeometry.ShortRank
import IPGeometry.Saturation
import IPGeometry.SaturationValue

/-!
# Rank drop and saturation after a determinant-doubling phase

Use the span of all short vectors of the final lattice. This slower
reference variant makes the geometric argument independent of LLL.
The next lattice is the exact intersection with the starting lattice.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid IPGeometry.SectionMap
open IPGeometry.Density
open scoped Matrix Real
noncomputable section
namespace IPGeometry.Search

variable {m n : ℕ} {e f : Basis m} {T v : ℝ} {i : ℕ}

def Drop (e f : Basis m) (T v : ℝ) : Prop :=
  let S := shortSpace f T
  let n := Module.finrank ℝ S
  0 < n ∧ n < m ∧
  ∃ (u : Basis n) (P : Vec m →ₗ[ℝ] Vec n), OrthonormalRows P ∧
    LinearMap.range (lift P) = S ∧
    lift P '' (lattice (dualBasis u) : Set (Vec n)) =
      {x | x ∈ lattice (dualBasis e) ∧ x ∈ S} ∧
    Separated u ∧ v ≤ fullValue u

theorem Descendant.short_saturated (hd : Descendant e f i) (T : ℝ) :
    shortSpace f T = Submodule.span ℝ
      {x | x ∈ lattice (dualBasis e) ∧ x ∈ shortSpace f T} := by
  apply le_antisymm
  · apply Submodule.span_mono
    intro x hx
    exact ⟨hd.1 hx.1,Submodule.subset_span hx⟩
  · exact Submodule.span_le.mpr fun _ hx => hx.2

theorem short_nonzero (h : HasSection f T v) : 0 < Module.finrank ℝ (shortSpace f T) := by
  obtain ⟨n,hn,u,P,hp,hs,_⟩ := h
  let j : Fin n := ⟨0,hn⟩
  let x := dualBasis u j
  have hx : x ∈ lattice (dualBasis u) := by
    change x ∈ (lattice (dualBasis u)).toIntSubmodule
    rw [lattice_span]
    exact Submodule.subset_span (Set.mem_range_self j)
  have hy := (hs (Set.mem_image_of_mem (lift P) hx)).2
  apply Module.finrank_pos_iff_exists_ne_zero.mpr
  refine ⟨⟨lift P x,hy⟩,?_⟩
  intro hz
  have hh : lift P x = 0 := congrArg Subtype.val hz
  exact (dualBasis u).ne_zero j ((retract P hp x).symm.trans (by rw [hh,map_zero]))

theorem sub_separated {u : Basis n} {P : Vec m →ₗ[ℝ] Vec n}
    (he : Separated e) (hp : OrthonormalRows P)
    (h : ∀ x ∈ lattice (dualBasis u), lift P x ∈ lattice (dualBasis e)) :
    Separated u := by
  intro x hx hn
  have hn' : lift P x ≠ 0 := by
    intro hz
    exact hn ((retract P hp x).symm.trans (by rw [hz,map_zero]))
  have hE : energy (lift P x) = energy x := by
    simpa only [energy,sq,dotProduct] using isometry P hp x x
  exact (he _ (h x hx) hn').trans_eq hE

/-- The length and rank cutoffs are applied to the actual endpoint.
Saturating in the larger lattice keeps at least the section's value. -/
theorem phase_drop (hm : 0 < m) (he : Separated e) (ht : 1 ≤ T)
    (hlarge : ((m:ℝ)*T)^m < 2^i * detAbs (dualBasis e))
    (hd : Descendant e f i) (hs : HasSection f T v) : Drop e f T v := by
  have hn := short_nonzero hs
  rw [← hd.2] at hlarge
  have hlt := short_rank (dualBasis f) hm ht hlarge
  obtain ⟨u,P,hp,hr,hl⟩ := Saturation.exists_basis e (shortSpace f T) (hd.short_saturated T)
  refine ⟨hn,hlt,u,P,hp,hr,hl,sub_separated he hp ?_,?_⟩
  · intro x hx
    exact (hl.le (Set.mem_image_of_mem (lift P) hx)).1
  · obtain ⟨k,hk,g,A,ha,hinc,hval⟩ := hs
    refine hval.trans (Saturation.mono hn hk hp ha ?_)
    rw [hl]
    intro x hx
    exact ⟨hd.1 (hinc hx).1,(hinc hx).2⟩

end IPGeometry.Search
