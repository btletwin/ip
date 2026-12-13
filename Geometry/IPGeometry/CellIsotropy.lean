import IPGeometry.CellVariation
import Mathlib.Topology.Baire.Lemmas
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Covariance of a maximizing Voronoi cell

The derivative bound holds on both sides of every regular maximizer.
In particular the cell integrates every trace-one rank-one form to
the same value. Symmetry makes each first moment vanish.
-/

open MeasureTheory IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Pointwise Matrix

noncomputable section
namespace IPGeometry.Forms

variable {m d : ℕ} (e : Basis m) {Q R : Mat m}

/-- The countable family of translates is a closed cover. -/
theorem cell_interior (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) :
    (interior (cell e Q)).Nonempty := by
  letI : Countable (lattice e) := (Set.countable_range (vector e)).to_subtype
  let C := fun y : lattice e => (fun x => x - y.val) ⁻¹' cell e Q
  have hC (y) : IsClosed (C y) :=
    (cell_closed e Q).preimage (continuous_id.sub continuous_const)
  have hU : ⋃ y, C y = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨y, hy, hx⟩ := cell_cover e hm hd hq x
    exact Set.mem_iUnion.mpr ⟨⟨y, hy⟩,hx⟩
  obtain ⟨y,x,hx⟩ := nonempty_interior_of_iUnion_of_closed hC hU
  let A := (fun z => z + y.val) ⁻¹' interior (C y)
  have ha : IsOpen A := isOpen_interior.preimage (continuous_id.add continuous_const)
  have hs : A ⊆ cell e Q := by
    intro z hz
    have hm' : z + y.val ∈ C y := interior_subset (show z+y.val ∈ interior (C y) from hz)
    change z + y.val - y.val ∈ cell e Q at hm'
    simpa only [add_sub_cancel_right] using hm'
  exact ⟨x-y.val, interior_maximal hs ha (by change x-y.val+y.val ∈ interior (C y); simpa using hx)⟩

theorem cell_centered (hq : Traced Q) (v : Vec m) :
    (∫ x in cell e Q, v ⬝ᵥ x) = 0 := by
  let f := (cell e Q).indicator (fun x => v ⬝ᵥ x)
  have ho (x : Vec m) : f (-x) = -f x := by
    have he : -x ∈ cell e Q ↔ x ∈ cell e Q := by
      change x ∈ -(cell e Q) ↔ _
      rw [cell_symmetric e hq]
    by_cases h : x ∈ cell e Q
    · simp only [f, Set.indicator_of_mem h, Set.indicator_of_mem (he.mpr h),dotProduct_neg]
    · simp only [f, Set.indicator_of_notMem h, Set.indicator_of_notMem (mt he.mp h),neg_zero]
  have h := integral_neg_eq_self f (volume : Measure (Vec m))
  simp_rw [ho] at h
  rw [integral_neg] at h
  rw [← integral_indicator (cell_closed e Q).measurableSet]
  change (∫ x, f x) = 0
  linarith only [h]

theorem cell_moment_eq (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R)
    (opt : value e Q = fullValue e) :
    (∫ x in cell e Q, eval R x) = ∫ x in cell e Q, eval Q x := by
  refine le_antisymm (cell_moment_le e hm hd hq hr opt) ?_
  obtain ⟨c,S,hc,hs,he⟩ := opposite_test hm hd hq hr
  have hi (A : Mat m) : Integrable (eval A) (volume.restrict (cell e Q)) :=
    (eval_continuous A).continuousOn.integrableOn_compact (cell_compact e hm hd hq)
  have ht : (∫ x in cell e Q, (c-1)*eval S x) =
      ∫ x in cell e Q, c*eval Q x - eval R x :=
    integral_congr_ae (Filter.Eventually.of_forall he)
  rw [integral_const_mul,integral_sub ((hi Q).const_mul c) (hi R),integral_const_mul] at ht
  have hl := mul_le_mul_of_nonneg_left (cell_moment_le e hm hd hq hs opt) (sub_nonneg.mpr hc.le)
  linarith only [ht, hl]

theorem cell_moment (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R)
    (opt : value e Q = fullValue e) :
    (∫ x in cell e Q, eval R x) = volume.real (cell e Q) * fullValue e := by
  have hs := (cell_closed e Q).measurableSet
  rw [cell_moment_eq e hm hd hq hr opt]
  refine Eq.trans ?_ ((cell_integral e hm hq.toTraced (cell_fundamental e hm hd hq) hs).trans
    (congrArg (volume.real (cell e Q) * ·) opt))
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem hs] with x hx
  exact ((cell_iff e hq.toTraced).mp hx).symm

/-- The covariance is exactly F times the identity in the original coordinates. -/
theorem cell_isotropic (hm : 0 < m) (hq : Traced Q) (hp : OptimizerRange.Definite Q)
    (opt : value e Q = fullValue e) (v : Vec m) :
    (∫ x in cell e Q, (v ⬝ᵥ x)^2) = volume.real (cell e Q) * fullValue e * energy v := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [energy]
  obtain ⟨d,hd,hr⟩ := regular_exists hm hq hp
  have h := cell_moment e hm hd hr (character_traced hv) opt
  simp_rw [character_eval] at h
  rw [integral_div] at h
  exact (div_eq_iff (energy_pos hv).ne').mp h

end IPGeometry.Forms
