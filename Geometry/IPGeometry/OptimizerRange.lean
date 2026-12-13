import IPGeometry.SectionLattice
import IPGeometry.ProjectedBasis
import IPGeometry.RangeProjection

/-!
# Lemma A.1, optimizer range and equality of values

The lattice D is given by the dual basis e of its basis, so F(D)
is fullValue e. The returned map lifts the smaller primal lattice
isometrically to the exact section of D by the range of Q. A positive
definite optimizer on that section attains the original maximum.
-/

open IPGeometry.Forms IPGeometry.TorusGrid IPGeometry.DualMove IPGeometry.SectionMap
open scoped Matrix
noncomputable section
namespace IPGeometry.OptimizerRange

variable {m n : ℕ}

def Definite (Q : Mat m) : Prop := ∀ x, x ≠ 0 → 0 < eval Q x

/-- Existence of a full-rank maximizer of this lattice's objective. -/
def Interior (e : Basis m) : Prop :=
  ∃ Q : Mat m, Traced Q ∧ value e Q = fullValue e ∧ Definite Q

/-- All conditions refer to actual bases, forms and maps. -/
structure Section (e : Basis m) (Q : Mat m) (f : Basis n)
    (P : Vec m →ₗ[ℝ] Vec n) (R : Mat n) : Prop where
  rows : OrthonormalRows P
  metric : Q = pullForm P R
  projected : (lattice e).map P.toAddMonoidHom = lattice f
  isometry : ∀ x y, lift P x ⬝ᵥ lift P y = x ⬝ᵥ y
  range_eq : LinearMap.range (lift P) = LinearMap.range (action Q)
  primal : (lift P) '' (lattice (dualBasis f) : Set (Vec n)) =
    {x | x ∈ lattice (dualBasis e) ∧ x ∈ LinearMap.range (action Q)}
  traced : Traced R
  positive : Definite R
  optimal : value f R = fullValue f
  same_value : fullValue f = fullValue e

theorem main (e : Basis m) (hm : 0 < m) {Q : Mat m} (hq : Traced Q)
    (opt : value e Q = fullValue e) :
    let n := Module.finrank ℝ (LinearMap.range (action Q))
    0 < n ∧
    LinearMap.range (action Q) =
      Submodule.span ℝ {x | x ∈ lattice (dualBasis e) ∧ x ∈ LinearMap.range (action Q)} ∧
    ∃ (f : Basis n) (P : Vec m →ₗ[ℝ] Vec n) (R : Mat n), Section e Q f P R := by
  obtain ⟨hn,P,R,hp,hr,hpos,hk,heq⟩ := range_projection hq
  obtain ⟨f,hf⟩ := optimizer_basis e hm hq opt P hp.surjective hk
  have he : value f R = fullValue e :=
    (value_pullForm e f hm hn P hp hf hr).symm.trans (heq ▸ opt)
  have hs : fullValue f = fullValue e := le_antisymm
    (fullValue_mono_of_projection e f hm hn P hp (AddSubgroup.map_le_iff_le_comap.mp hf.le))
    (he.symm.le.trans (le_fullValue f hn hr))
  exact ⟨hn,optimizer_span e hm hq opt,f,P,R,hp,heq,hf,isometry P hp,range_action hp hq hk,
    section_eq hp hq hk hf,hr,hpos,he.trans hs.symm,hs⟩

/-- Every positive rank contains a positive-dimensional primal section
whose value is the original maximum and whose maximizing form is definite. -/
theorem exists_section (e : Basis m) (hm : 0 < m) :
    ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ m) (f : Basis n) (P : Vec m →ₗ[ℝ] Vec n)
      (Q : Mat m) (R : Mat n), Traced Q ∧ value e Q = fullValue e ∧
        Section e Q f P R ∧ Interior f := by
  obtain ⟨Q,hq,opt⟩ := fullValue_attained e hm
  obtain ⟨hn,_,f,P,R,hs⟩ := main e hm hq opt
  refine ⟨_,hn,?_,f,P,Q,R,hq,opt,hs,R,hs.traced,hs.optimal,hs.positive⟩
  simpa [Vec] using Submodule.finrank_le (LinearMap.range (action Q))

end IPGeometry.OptimizerRange
