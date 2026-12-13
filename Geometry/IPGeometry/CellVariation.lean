import IPGeometry.Voronoi
import IPGeometry.Stability
import IPGeometry.CellIntegral
import IPGeometry.TraceCone
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# One-sided first variation of the lattice functional

All integrals are on the fixed Voronoi cell of the unperturbed form.
At almost every point zero is the unique nearest translate and stays
nearest for a sufficiently small step. The step size may depend on
the point. Dominated convergence turns the resulting pointwise limit
into an integral limit, with ties excluded by a measure-zero proof.
-/

open MeasureTheory Filter Topology IPGeometry.DualMove IPGeometry.TorusGrid
noncomputable section
namespace IPGeometry.Forms

variable {m d : ℕ} (e : Basis m) {Q R : Mat m}

theorem eval_continuous (Q : Mat m) : Continuous (eval Q) := by
  unfold eval
  exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
    (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)

def variation (e : Basis m) (Q R : Mat m) (b : ℝ) (x : Vec m) : ℝ :=
  (distanceSq (lattice e) (mix Q R b) x - distanceSq (lattice e) Q x)/b

theorem variation_limit (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R) :
    Tendsto (fun b : ℝ => ∫ x in cell e Q, variation e Q R b x) (𝓝[>] 0)
      (𝓝 (∫ x in cell e Q, eval R x - eval Q x)) := by
  have hb : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  have hc := cell_compact e hm hd hq
  have hS := (cell_closed e Q).measurableSet
  refine tendsto_integral_filter_of_dominated_convergence
    (fun x => eval Q x + eval R x) ?_ ?_ ?_ ?_
  · filter_upwards [hb] with b h
    have ht := hq.toTraced.mix_traced hr h.1.le h.2
    exact (((continuous_distanceSq (lattice e) hm ht).sub
      (continuous_distanceSq (lattice e) hm hq.toTraced)).div_const b).aestronglyMeasurable
  · filter_upwards [hb] with b h
    filter_upwards [ae_restrict_mem hS] with x hx
    rw [Real.norm_eq_abs]
    exact difference_quotient_bound e hq.toTraced hr ((cell_iff e hq.toTraced).mp hx) h.1 h.2
  · exact ((eval_continuous Q).add (eval_continuous R)).continuousOn.integrableOn_compact hc
  · filter_upwards [cell_strict_ae e hm hd hq] with x hx
    exact difference_quotient_tendsto e hm hd hq hr hx

theorem variation_nonpos (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R)
    (opt : value e Q = fullValue e) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    (∫ x in cell e Q, variation e Q R b x) ≤ 0 := by
  have ht := hq.toTraced.mix_traced hr hb.le hu
  have hc := cell_compact e hm hd hq
  have hf := cell_fundamental e hm hd hq
  have hs := (cell_closed e Q).measurableSet
  have hi (A : Mat m) (ha : Traced A) :
      IntegrableOn (distanceSq (lattice e) A) (cell e Q) volume :=
    (continuous_distanceSq (lattice e) hm ha).continuousOn.integrableOn_compact hc
  unfold variation
  rw [integral_div,integral_sub (hi _ ht) (hi _ hq.toTraced),
    cell_integral e hm ht hf hs,cell_integral e hm hq.toTraced hf hs,opt]
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
    (mul_le_mul_of_nonneg_left (le_fullValue e hm ht) measureReal_nonneg)) hb.le

theorem cell_moment_le (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R)
    (opt : value e Q = fullValue e) :
    (∫ x in cell e Q, eval R x) ≤ ∫ x in cell e Q, eval Q x := by
  have hc := cell_compact e hm hd hq
  rw [← sub_nonpos,← integral_sub
    ((eval_continuous R).continuousOn.integrableOn_compact hc)
    ((eval_continuous Q).continuousOn.integrableOn_compact hc)]
  apply le_of_tendsto (variation_limit e hm hd hq hr)
  have hb : ∀ᶠ b : ℝ in 𝓝[>] 0, 0 < b ∧ b ≤ 1 := Ioc_mem_nhdsGT zero_lt_one
  exact hb.mono fun _ h => variation_nonpos e hm hd hq hr opt h.1 h.2

end IPGeometry.Forms
