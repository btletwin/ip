import IPGeometry.Voronoi
import IPGeometry.Stability
import IPGeometry.CellIntegral
import IPGeometry.TraceCone
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# One-sided first variation of the lattice functional

All integrals are on the fixed Voronoi cell of the unperturbed form.
At almost every point zero is the unique nearest translate and stays
nearest for a sufficiently small step. The step size may depend on
the point. Dominated convergence turns the resulting pointwise limit
into an integral limit, with ties excluded by a measure-zero proof.
-/

open MeasureTheory Filter Topology IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Matrix Pointwise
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

/-- At a definite optimizer, testing both sides of each direction makes
the Voronoi-cell moment the same for every trace-one positive form. -/
theorem cell_moment_eq (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (hr : Traced R)
    (opt : value e Q = fullValue e) :
    (∫ x in cell e Q, eval R x) = volume.real (cell e Q) * fullValue e := by
  have hc := cell_compact e hm hd hq
  have hi (A : Mat m) : IntegrableOn (eval A) (cell e Q) volume :=
    (eval_continuous A).continuousOn.integrableOn_compact hc
  obtain ⟨c,S,hc₁,hs,he⟩ := opposite_test hm hd hq hr
  have h₁ := cell_moment_le e hm hd hq hr opt
  have h₂ := cell_moment_le e hm hd hq hs opt
  have h₃ := congrArg (fun f : Vec m → ℝ => ∫ x in cell e Q, f x) (funext he)
  dsimp only at h₃
  rw [integral_const_mul, integral_sub ((hi Q).const_mul c) (hi R), integral_const_mul] at h₃
  have h₄ : (∫ x in cell e Q, eval R x) = ∫ x in cell e Q, eval Q x :=
    le_antisymm h₁ (by nlinarith [mul_nonneg (sub_nonneg.mpr hc₁.le) (sub_nonneg.mpr h₂)])
  rw [h₄, ← opt, ← cell_integral e hm hq.toTraced (cell_fundamental e hm hd hq)
    (cell_closed e Q).measurableSet]
  exact setIntegral_congr_fun (cell_closed e Q).measurableSet fun _ hx =>
    ((cell_iff e hq.toTraced).mp hx).symm

/-- Central symmetry gives zero first moment in every direction. -/
theorem cell_first_moment (hq : Traced Q) (v : Vec m) :
    (∫ x in cell e Q, v ⬝ᵥ x) = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure (Vec m))).setIntegral_preimage_emb
    measurableEmbedding_neg (fun x => v ⬝ᵥ x) (cell e Q)
  change (∫ x in -(cell e Q), v ⬝ᵥ -x) = _ at h
  rw [cell_symmetric e hq] at h
  simp only [dotProduct_neg, integral_neg] at h
  linarith

/-- Directional covariance identity of Lemma A.2. Dividing by the cell
volume gives `fullValue e` times squared Euclidean length. -/
theorem cell_second_moment (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q)
    (opt : value e Q = fullValue e) (v : Vec m) :
    (∫ x in cell e Q, (v ⬝ᵥ x)^2) =
      volume.real (cell e Q) * fullValue e * energy v := by
  by_cases hv : v = 0
  · simp [hv, energy]
  have h := cell_moment_eq e hm hd hq (character_traced hv) opt
  simp_rw [character_eval] at h
  rw [integral_div] at h
  exact (div_eq_iff (energy_pos hv).ne').mp h

end IPGeometry.Forms
