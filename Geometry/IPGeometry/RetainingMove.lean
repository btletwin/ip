import IPGeometry.ZeroCost
import IPGeometry.Recurrence
import IPGeometry.HalfShift
import IPGeometry.QuotientValue

/-!
# An exact value-preserving index-two move

A null line returns arbitrarily close to nonzero lattice vectors.
Dividing each such return by the largest common power of two and
then by two produces a nontrivial half shift of arbitrarily small
cost. There are finitely many shifts, so one costs exactly zero.
This proof does not need an a priori rationality theorem for the kernel.
-/

open IPGeometry.Forms IPGeometry.TorusGrid IP.LatticeSearch
noncomputable section
namespace IPGeometry.DualMove

variable {m : ℕ} (e : Basis m) {Q : Mat m}

def offset (a : Move m) : Vec m := (1/2 : ℝ) • direction e a

theorem cheap_shift (hm : 0 < m) (hq : Traced Q) {v : Vec m} (hv : v ≠ 0)
    (hn : eval Q v = 0) {c : ℝ} (hc : 0 < c) :
    ∃ a ∈ moves m, distanceSq (lattice e) Q (offset e a) < c := by
  have hz : distanceSq (lattice e) Q 0 = 0 := distanceSq_member hq (lattice e).zero_mem
  obtain ⟨δ,hδ,h⟩ := Metric.continuousAt_iff.mp
    ((continuous_distanceSq (lattice e) hm hq).continuousAt (x := (0 : Vec m))) c hc
  obtain ⟨t,z,hz',hs⟩ := recurrence e hv hδ
  obtain ⟨r,a,ha,w,he⟩ := vector_decomposition e z hz'
  let b := (2:ℝ)^r * 2
  have hb : 1 ≤ b := one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (by norm_num)
  have hp : 0 < b := lt_of_lt_of_le zero_lt_one hb
  let x := b⁻¹ • (vector e z - t • v)
  have hx : dist x 0 < δ := by
    rw [dist_zero_right]
    dsimp only [x]
    rw [norm_smul,Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), norm_sub_rev]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hb)) hs
  have hxc := h hx
  rw [hz,dist_zero_right,Real.norm_eq_abs] at hxc
  have he' : x = offset e a + vector e w + (-(b⁻¹*t)) • v := by
    change vector e z = b • (offset e a + vector e w) at he
    rw [show x = b⁻¹ • (vector e z - t • v) from rfl, he, smul_sub,
      inv_smul_smul₀ hp.ne', smul_smul, neg_smul, sub_eq_add_neg]
  have hw : vector e w ∈ lattice e := AddMonoidHom.mem_range.mpr ⟨_,rfl⟩
  rw [he', period hm hq _ (null_period hq (lattice e) hn _), distanceSq_shift hq _ hw] at hxc
  exact ⟨a,ha,lt_of_le_of_lt (le_abs_self _) hxc⟩

theorem zero_shift (hm : 0 < m) (hq : Traced Q) {v : Vec m} (hv : v ≠ 0)
    (hn : eval Q v = 0) :
    ∃ a ∈ moves m, distanceSq (lattice e) Q (offset e a) = 0 := by
  classical
  obtain ⟨a,ha,_⟩ := cheap_shift e hm hq hv hn zero_lt_one
  obtain ⟨b,hb,hmin⟩ := (moves m).toFinset.exists_min_image
    (fun b => distanceSq (lattice e) Q (offset e b)) ⟨a,List.mem_toFinset.mpr ha⟩
  refine ⟨b,List.mem_toFinset.mp hb,le_antisymm ?_ (distanceSq_nonneg hq _ _)⟩
  by_contra! h
  obtain ⟨c,hc,hsmall⟩ := cheap_shift e hm hq hv hn h
  exact hsmall.not_ge (hmin c (List.mem_toFinset.mpr hc))

theorem preserves_iff (hm : 0 < m) (hq : Traced Q) (a : Move m) :
    (∀ x, distanceSq (lattice e) Q x = distanceSq (lattice (family e a)) Q x) ↔
    distanceSq (lattice e) Q (offset e a) = 0 := by
  rw [enlargement_iff hm hq (lattice_le e a)]
  constructor
  · exact fun h => h _ (shift_mem e a)
  · intro h x hx
    rcases family_cases e a hx with h' | ⟨w,hw,rfl⟩
    · exact distanceSq_member hq h'
    · rw [distanceSq_shift hq _ hw]
      exact h

theorem retaining_move (hm : 0 < m) (hq : Traced Q) (hopt : value e Q = fullValue e)
    {v : Vec m} (hv : v ≠ 0) (hn : eval Q v = 0) :
    ∃ a ∈ moves m, fullValue (family e a) = fullValue e := by
  obtain ⟨a,ha,hz⟩ := zero_shift e hm hq hv hn
  have he := value_eq_of_cost e (family e a) hm (lattice_le e a) hq
    ((preserves_iff e hm hq a).mpr hz)
  refine ⟨a,ha,le_antisymm (fullValue_mono e _ hm (lattice_le e a)) ?_⟩
  rw [← hopt,he]
  exact le_fullValue _ hm hq

end IPGeometry.DualMove
