import IPGeometry.SectionVolume
import Mathlib.Algebra.Order.Round

/-!
# A covolume criterion for a rank drop

A spanning family of short lattice vectors gives a real basis of
short lattice vectors. Rounding each real coefficient produces a
lattice translate in a cube of side m T. Its volume is therefore at
least the covolume, even when the basis generates a proper sublattice.
-/

open MeasureTheory Finset IPGeometry.TorusGrid IPGeometry.DualMove
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} (e : Basis m) {T : ℝ}

theorem short_cover (ht : 0 ≤ T)
    (hs : Submodule.span ℝ {x | x ∈ lattice e ∧ energy x ≤ T^2} = ⊤)
    (x : Vec m) : ∃ y ∈ lattice e, ∀ j, |(x-y) j| ≤ (m:ℝ)*T/2 := by
  let S := {v | v ∈ lattice e ∧ energy v ≤ T^2}
  have hdim : Module.finrank ℝ (Submodule.span ℝ S) = m := by
    rw [show Submodule.span ℝ S = ⊤ from hs]
    simp [Vec]
  obtain ⟨b,hb,hspan,_⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hx : x ∈ Submodule.span ℝ (Set.range b) := by
    rw [hspan, show Submodule.span ℝ S = ⊤ from hs]
    exact Submodule.mem_top
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  let y := ∑ i, (round (c i) : ℝ) • b i
  have hy : y ∈ lattice e := by
    apply (lattice e).sum_mem
    intro i _
    rw [Int.cast_smul_eq_zsmul]
    exact (lattice e).zsmul_mem (hb i).1 _
  refine ⟨y,hy,?_⟩
  intro j
  have hcoord (i) : |b i j| ≤ T := by
    have h : (b i j)^2 ≤ energy (b i) := single_le_sum (f := fun k => (b i k)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    exact le_of_sq_le_sq (by rw [sq_abs]; exact h.trans (hb i).2) ht
  have he : x-y = ∑ i, (c i - (round (c i) : ℝ)) • b i := by
    simp only [sub_smul, sum_sub_distrib, hc, y]
  rw [he, sum_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => show |((c i - (round (c i) : ℝ)) • b i) j| ≤
    (1/2:ℝ)*T from ?_)).trans_eq ?_
  · rw [Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul (abs_sub_round _) (hcoord i) (abs_nonneg _) (by norm_num)
  · rw [sum_const, card_univ, Fintype.card_fin, hdim, nsmul_eq_mul]
    ring

theorem short_det_le (ht : 0 ≤ T)
    (hs : Submodule.span ℝ {x | x ∈ lattice e ∧ energy x ≤ T^2} = ⊤) :
    detAbs e ≤ ((m:ℝ)*T)^m := by
  let r := (m:ℝ)*T/2
  let K := Set.Icc (fun _ : Fin m => -r) (fun _ => r)
  have hv : ENNReal.ofReal (detAbs e) ≤ volume K := by
    apply detAbs_le_volume
    intro x
    obtain ⟨y,hy,h⟩ := short_cover e ht hs x
    exact ⟨y,hy, fun j => (abs_le.mp (h j)).1, fun j => (abs_le.mp (h j)).2⟩
  have hr : r - -r = (m:ℝ)*T := by unfold r; ring
  simp only [K, Real.volume_Icc_pi, hr, prod_const, card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (show 0 ≤ (m:ℝ)*T by positivity)] at hv
  exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hv

theorem short_rank (hm : 0 < m) {T : ℝ} (ht : 1 ≤ T) (hd : ((m:ℝ)*T)^m < detAbs e) :
    Module.finrank ℝ (Submodule.span ℝ {x | x ∈ lattice e ∧ energy x ≤ T^2}) < m := by
  obtain _ | m := m
  · exact (Nat.lt_irrefl _ hm).elim
  have hpos : 0 < T := zero_lt_one.trans_le ht
  have hn : Submodule.span ℝ {x | x ∈ lattice e ∧ energy x ≤ T^2} ≠ ⊤ :=
    fun hs => hd.not_ge (short_det_le e hpos.le hs)
  simpa [Vec] using Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr hn)

end IPGeometry.Forms
