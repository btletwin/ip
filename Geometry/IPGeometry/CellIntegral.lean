import IPGeometry.SectionVolume

/-!
# Integrating over a lattice cell

Pushing restricted volume through the quotient map gives a translation
invariant measure. Its total mass is the covolume, so integrating any
continuous cost on the torus recovers the cell integral after rescaling.
-/

open MeasureTheory IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Pointwise ENNReal
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} (e : Basis m) {S : Set (Vec m)}

theorem cell_volume (hf : IsAddFundamentalDomain (lattice e) S volume) :
    volume S = ENNReal.ofReal (detAbs e) := by
  letI : Countable (lattice e) := (Set.countable_range (vector e)).to_subtype
  have h : IsAddFundamentalDomain (lattice e) (ZSpan.fundamentalDomain e) volume := by
    have he : lattice e = (Submodule.span ℤ (Set.range e)).toAddSubgroup :=
      congrArg Submodule.toAddSubgroup (lattice_span e)
    rw [he]
    exact ZSpan.isAddFundamentalDomain' e volume
  exact (hf.measure_eq h).trans (ZSpan.volume_fundamentalDomain e)

theorem cell_volume_real (hf : IsAddFundamentalDomain (lattice e) S volume) :
    volume.real S = detAbs e := by
  rw [measureReal_def, cell_volume e hf, ENNReal.toReal_ofReal (detAbs_pos e).le]

section Quotient
variable [MeasurableSpace (Vec m ⧸ lattice e)] [BorelSpace (Vec m ⧸ lattice e)]

private theorem map_cell_invariant (hf : IsAddFundamentalDomain (lattice e) S volume)
    (hs : MeasurableSet S) :
    ((volume.restrict S).map (QuotientAddGroup.mk' (lattice e))).IsAddLeftInvariant := by
  letI : Countable (lattice e) := (Set.countable_range (vector e)).to_subtype
  let p := QuotientAddGroup.mk' (lattice e)
  have hp : Measurable p := QuotientAddGroup.continuous_mk.measurable
  constructor
  intro z
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk'_surjective (lattice e) z
  ext A hA
  have ha : Measurable (p y + ·) := (continuous_const.add continuous_id).measurable
  have hperiod (g : lattice e) : (fun x => g +ᵥ x) ⁻¹' (p ⁻¹' A) = p ⁻¹' A := by
    have h0 : p g.val = 0 := (QuotientAddGroup.eq_zero_iff _).mpr g.property
    ext x
    change p (g.val + x) ∈ A ↔ p x ∈ A
    rw [map_add, h0, zero_add]
  have ht := (hf.vadd_of_comm y).measure_set_eq hf (hp hA) hperiod
  rw [Measure.map_apply ha hA, Measure.map_apply hp (ha hA), Measure.map_apply hp hA,
      Measure.restrict_apply' hs, Measure.restrict_apply' hs]
  refine Eq.trans ?_ ht
  rw [← measure_preimage_add volume y ((p ⁻¹' A) ∩ (y +ᵥ S))]
  congr 1
  ext x
  change (p y + p x ∈ A ∧ x ∈ S) ↔ (p (y+x) ∈ A ∧ y+x ∈ y +ᵥ S)
  rw [map_add]
  exact and_congr_right fun _ => ⟨fun hx => ⟨x,hx,rfl⟩, fun ⟨a,ha,he⟩ =>
    add_left_cancel (show y+a = y+x from he) ▸ ha⟩

theorem map_cell (hf : IsAddFundamentalDomain (lattice e) S volume) (hs : MeasurableSet S) :
    (volume.restrict S).map (QuotientAddGroup.mk' (lattice e)) = volume S • haar e := by
  let μ := (volume.restrict S).map (QuotientAddGroup.mk' (lattice e))
  have hu : μ Set.univ = volume S := by
    have hp : Measurable (QuotientAddGroup.mk' (lattice e)) :=
      QuotientAddGroup.continuous_mk.measurable
    unfold μ
    rw [Measure.map_apply hp MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply' hs, Set.univ_inter]
  letI : μ.IsAddLeftInvariant := map_cell_invariant e hf hs
  have hz : volume S ≠ 0 := by
    rw [cell_volume e hf]
    exact (ENNReal.ofReal_pos.mpr (detAbs_pos e)).ne'
  have ht : volume S ≠ ∞ := by rw [cell_volume e hf]; exact ENNReal.ofReal_ne_top
  let ν := (volume S)⁻¹ • μ
  letI : IsProbabilityMeasure ν := ⟨by
    unfold ν
    rw [Measure.smul_apply, smul_eq_mul, hu, ENNReal.inv_mul_cancel hz ht]⟩
  letI : ν.IsAddLeftInvariant := by unfold ν; infer_instance
  have hn : ν = haar e := by
    have h := map_uniform ν (haar e) (AddMonoidHom.id _) continuous_id Function.surjective_id
    change ν.map id = _ at h
    rwa [Measure.map_id] at h
  change μ = _
  rw [← hn]
  unfold ν
  rw [smul_smul, ENNReal.mul_inv_cancel hz ht, one_smul]

end Quotient

theorem cell_integral (hm : 0 < m) {Q : Mat m} (hq : Traced Q)
    (hf : IsAddFundamentalDomain (lattice e) S volume) (hs : MeasurableSet S) :
    (∫ x in S, distanceSq (lattice e) Q x) = volume.real S * value e Q := by
  letI : MeasurableSpace (Vec m ⧸ lattice e) := borel _
  letI : BorelSpace (Vec m ⧸ lattice e) := ⟨rfl⟩
  have hp : Measurable (QuotientAddGroup.mk' (lattice e)) :=
    QuotientAddGroup.continuous_mk.measurable
  have h := integral_map (μ := volume.restrict S) hp.aemeasurable
    (torusCost_continuous e hm hq).aestronglyMeasurable
  simp only [torusCost_mk e hq] at h
  rw [← h, map_cell e hf hs, integral_smul_measure, smul_eq_mul, measureReal_def,
    value_eq_integral e (haar e) hm hq]

end IPGeometry.Forms
