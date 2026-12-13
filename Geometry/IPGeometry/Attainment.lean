import IPGeometry.ValueBound
import IPGeometry.Singular
import Mathlib.Topology.Order.IsLUB

/-!
# Attainment of the lattice functional

At a fixed form Q the cost is continuous in the point of the torus.
Each strict upper bound for that cost is witnessed by a lattice vector.
Compactness of the coordinate cube then makes the upper estimate uniform
over the residue grids for all nearby forms. This proves the required
upper semicontinuity, including at singular forms.
-/

open Filter Topology Set
noncomputable section
namespace IPGeometry.Forms

open IPGeometry.Sampling IPGeometry.TorusGrid

variable {m : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

private theorem entry_continuous (i j : Fin m) : Continuous (fun Q : Mat m => Q i j) :=
  (continuous_apply j).comp (continuous_apply i)

theorem traced_compact (m : ℕ) : IsCompact {Q : Mat m | Traced Q} := by
  have hclosed : IsClosed {Q : Mat m | Traced Q} := by
    have he : {Q : Mat m | Traced Q} =
        {Q : Mat m | ∀ i j, Q i j = Q j i} ∩
        {Q : Mat m | (∑ i, Q i i) = 1} ∩
        {Q : Mat m | ∀ x, 0 ≤ eval Q x} := by
      ext Q
      exact ⟨fun h => ⟨⟨h.symmetric,h.trace⟩,h.positive⟩,
        fun h => ⟨h.1.1,h.1.2,h.2⟩⟩
    rw [he]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · rw [setOf_forall]
      refine isClosed_iInter fun i => ?_
      rw [setOf_forall]
      exact isClosed_iInter fun j => isClosed_eq (entry_continuous i j) (entry_continuous j i)
    · exact isClosed_eq (continuous_finset_sum _ fun i _ => entry_continuous i i) continuous_const
    · rw [setOf_forall]
      refine isClosed_iInter fun x => isClosed_le continuous_const ?_
      unfold eval
      exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
        ((entry_continuous i j).mul continuous_const).mul continuous_const
  refine (isCompact_Icc (a := (-1 : Mat m)) (b := 1)).of_isClosed_subset hclosed ?_
  intro Q h
  have hQ : Traced Q := h
  exact ⟨fun i j => (abs_le.mp (hQ.entries i j)).1, fun i j => (abs_le.mp (hQ.entries i j)).2⟩

private def cube : Set (Vec m) := e.equivFun.symm '' Icc (0 : Vec m) 1

private theorem grid_in_cube {p : ℕ} (c : Fin m → Fin p) : gridPoint e c ∈ cube e := by
  refine ⟨fun i => (p:ℝ)⁻¹ * ((c i).val:ℝ), ⟨fun i => ?_,fun i => ?_⟩, ?_⟩
  · exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Nat.cast_nonneg _)
  · have hp : 0 < (p:ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt (c i).isLt)
    change (p:ℝ)⁻¹ * ((c i).val:ℝ) ≤ 1
    rw [inv_mul_eq_div]
    exact (div_le_one hp).mpr (by exact_mod_cast (c i).isLt.le)
  · rw [e.equivFun_symm_apply, gridPoint, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => (smul_smul _ _ _).symm

private theorem candidate_continuous (t : Vec m) :
    Continuous (fun a : Mat m × Vec m => eval a.1 (a.2 - t)) := by
  have h (i : Fin m) : Continuous (fun a : Mat m × Vec m => (a.2 - t) i) :=
    (continuous_apply i).comp (continuous_snd.sub continuous_const)
  unfold eval
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (((entry_continuous i j).comp continuous_fst).mul (h i)).mul (h j)

/-- Upper semicontinuity uniformly in the point of the coordinate cube. -/
private theorem uniform_upper (hm : 0 < m) {Q : Mat m} (hQ : Traced Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in 𝓝 Q, Traced R → ∀ x ∈ cube e,
       distanceSq (lattice e) R x ≤ distanceSq (lattice e) Q x + ε := by
  let U := ⋃ t : lattice e, {a : Mat m × Vec m |
    eval a.1 (a.2 - t.val) < distanceSq (lattice e) Q a.2 + ε}
  have hU : IsOpen U := isOpen_iUnion fun t => isOpen_lt (candidate_continuous t.val)
    (((continuous_distanceSq _ hm hQ).comp continuous_snd).add continuous_const)
  have hsub : ({Q} : Set (Mat m)) ×ˢ cube e ⊆ U := by
    rintro ⟨P,x⟩ ⟨hp, _⟩
    have he : P = Q := hp
    subst P
    obtain ⟨t, ht⟩ := exists_lt_of_ciInf_lt
      (show (⨅ t : lattice e, eval Q (x-t.val)) < distanceSq (lattice e) Q x + ε from
        lt_add_of_pos_right _ hε)
    exact mem_iUnion.mpr ⟨t, ht⟩
  have hK : IsCompact (cube e) :=
    isCompact_Icc.image e.equivFun.symm.toContinuousLinearEquiv.continuous
  obtain ⟨A, C, ha, _, hqa, hc, hall⟩ := generalized_tube_lemma isCompact_singleton hK hU hsub
  filter_upwards [ha.mem_nhds (hqa (mem_singleton Q))] with R hR
  intro ht x hx
  obtain ⟨t, hh⟩ := mem_iUnion.mp (hall (show (R,x) ∈ A ×ˢ C from ⟨hR,hc hx⟩))
  exact (distanceSq_le ht _ _ t).trans (le_of_lt hh)

theorem value_upper (hm : 0 < m) {Q : Mat m} (hQ : Traced Q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ R in 𝓝 Q, Traced R → value e R ≤ value e Q + ε := by
  filter_upwards [uniform_upper e hm hQ hε] with R hR
  intro ht
  apply le_of_tendsto_of_tendsto (mean_tendsto e hm ht) ((mean_tendsto e hm hQ).add_const ε)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  letI : NeZero p := ⟨hp.ne'⟩
  have h := Finset.sum_le_sum (s := Finset.univ) fun c : Fin m → Fin p =>
    fun _ => hR ht _ (grid_in_cube e c)
  change mean (observation e p R) ≤ mean (observation e p Q) + ε
  unfold mean observation
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
  have hc : 0 < (Fintype.card (Fin m → Fin p) : ℝ) := by positivity
  rw [div_le_iff₀ hc, add_mul, div_mul_cancel₀ _ hc.ne', mul_comm ε]
  exact h

/-- The supremum over all positive semidefinite trace-one forms is a maximum. -/
theorem fullValue_attained (hm : 0 < m) : ∃ Q : Mat m, Traced Q ∧ value e Q = fullValue e := by
  let S := Set.range fun R : {Q : Mat m // Traced Q} => value e R.val
  have hn : S.Nonempty := ⟨_, ⟨uniform m, trace_uniform hm⟩, rfl⟩
  have hb : BddAbove S := by
    refine ⟨fullValue e, ?_⟩
    rintro _ ⟨Q,rfl⟩
    exact le_fullValue e hm Q.property
  obtain ⟨u, _, hu, hmem⟩ := exists_seq_tendsto_sSup hn hb
  choose R hR using hmem
  obtain ⟨Q, hQ, φ, hφ, hlim⟩ :=
    (traced_compact m).tendsto_subseq (x := fun k => (R k).val) (fun k => (R k).property)
  refine ⟨Q, hQ, le_antisymm (le_fullValue e hm hQ) ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hu.comp hφ.tendsto_atTop)
  filter_upwards [hlim.eventually (value_upper e hm hQ hε)] with k hk
  change u (φ k) ≤ value e Q + ε
  rw [← hR]
  exact hk (R (φ k)).property

end IPGeometry.Forms
