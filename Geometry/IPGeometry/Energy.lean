import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averaged energy covering on intervals and coordinate boxes

The one-dimensional case of Conjecture 2.1 in the Gaussian fiber draft for
the lattice ℤ, followed by the coordinate-box case for ℤⁿ. No sign
restriction is needed on the functions.

For a normalized function on an interval of width w with derivative energy E,
integrating `2 g(x) g'(t) ≤ g(x)^2 + g'(t)^2` from a to x and
over x gives `2 ≤ w (1 + E)`. The affine lower bound `2 w ≥ 3 - E`
allows the derivative budget to be shared among all the intervals.
-/

noncomputable section

open MeasureTheory Set Filter
open scoped NNReal Topology Interval

namespace IPGeometry

variable {K : ℝ≥0} {g : ℝ → ℝ} {a b : ℝ}

/-- Differentiate the integral of a translate in two ways. Lipschitz regularity
suffices because the derivative exists almost everywhere and the difference
quotients are uniformly bounded. -/
theorem lipschitz_ftc (hg : LipschitzWith K g) (a b : ℝ) :
    IntervalIntegrable (deriv g) volume a b ∧
      (∫ t in a..b, deriv g t) = g b - g a := by
  have hc := hg.continuous
  have hd : IntervalIntegrable (deriv g) volume a b ∧
      HasDerivAt (fun h : ℝ => ∫ t in a..b, g (t + h)) (∫ t in a..b, deriv g t) 0 := by
    refine intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_lip
      (F := fun h t : ℝ => g (t + h)) (F' := deriv g) (x₀ := 0)
      (bound := fun _ => (K : ℝ)) (a := a) (b := b) (μ := volume)
      zero_lt_one ?_ ?_ (aestronglyMeasurable_deriv g _) ?_ ?_ ?_
    · exact Eventually.of_forall fun h =>
        (hc.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · simpa using hc.intervalIntegrable a b (μ := volume)
    · refine Eventually.of_forall fun t _ => ?_
      rw [Real.nnabs_coe]
      have hl : LipschitzWith K (fun h : ℝ => g (t + h)) := by
        intro x y
        simpa only [edist_add_left] using hg (t + x) (t + y)
      exact hl.lipschitzOnWith
    · exact continuous_const.intervalIntegrable _ _
    · filter_upwards [hg.ae_differentiableAt_real] with t ht _
      exact HasDerivAt.comp_const_add t 0 (by rw [add_zero]; exact ht.hasDerivAt)
  let G (x : ℝ) := ∫ t in (0 : ℝ)..x, g t
  have hG (x : ℝ) : HasDerivAt (fun h : ℝ => G (x + h)) (g x) 0 := by
    apply HasDerivAt.comp_const_add
    rw [add_zero]
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.aestronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  have he : (fun h : ℝ => ∫ t in a..b, g (t + h)) = fun h => G (b + h) - G (a + h) := by
    funext h
    rw [intervalIntegral.integral_comp_add_right]
    exact (intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable 0 (b + h)) (hc.intervalIntegrable 0 (a + h))).symm
  rw [he] at hd
  exact ⟨hd.1, hd.2.unique ((hG b).sub (hG a))⟩

private theorem square_integrable (hg : LipschitzWith K g) (a b : ℝ) :
    IntervalIntegrable (fun t => deriv g t ^ 2) volume a b := by
  have hc : IntervalIntegrable (fun _ => (K : ℝ) ^ 2) volume a b :=
    continuous_const.intervalIntegrable _ _
  apply hc.mono_fun' ((measurable_deriv g).pow_const 2).aestronglyMeasurable
  refine Eventually.of_forall fun t => ?_
  change ‖deriv g t ^ 2‖ ≤ (K : ℝ) ^ 2
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz hg) _

private theorem restrict_square (hab : a ≤ b) (hs : Function.support g ⊆ Icc a b) :
    (∫ t in a..b, g t ^ 2) = ∫ t, g t ^ 2 := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_eq_integral_of_forall_compl_eq_zero
  intro t ht
  have h : g t = 0 := Function.notMem_support.mp (fun he => ht (hs he))
  simp [h]

private theorem left_zero (hg : Continuous g) (hs : Function.support g ⊆ Icc a b) :
    g a = 0 := by
  have hz : EqOn g (fun _ => 0) (Iio a) := by
    intro x hx
    exact Function.notMem_support.mp fun h => (not_lt_of_ge (hs h).1) hx
  exact hz.closure hg continuous_const (by simp [closure_Iio])

private theorem point_bound (hg : LipschitzWith K g) (ha : g a = 0)
    {x : ℝ} (hx : x ∈ Icc a b) :
    2 * g x ^ 2 ≤ (b - a) * g x ^ 2 + ∫ t in a..b, deriv g t ^ 2 := by
  have hftc := lipschitz_ftc hg a x
  have h₂ := square_integrable hg a x
  have h₀ : IntervalIntegrable (fun _ => g x ^ 2) volume a x :=
    continuous_const.intervalIntegrable _ _
  have h := intervalIntegral.integral_mono_on hx.1 (hftc.1.const_mul (2 * g x))
    (h₀.add h₂) (fun t _ => by nlinarith [sq_nonneg (g x - deriv g t)])
  rw [intervalIntegral.integral_const_mul, hftc.2, ha, sub_zero,
    intervalIntegral.integral_add h₀ h₂, intervalIntegral.integral_const, smul_eq_mul] at h
  have he := intervalIntegral.integral_mono_interval (le_refl a) hx.1 hx.2
    (Eventually.of_forall fun t => sq_nonneg (deriv g t)) (square_integrable hg a b)
  nlinarith only [h, he, mul_nonneg (sub_nonneg.mpr hx.2) (sq_nonneg (g x))]

/-- The unnormalized estimate used on individual slices. -/
private theorem energy_slice (hab : a ≤ b) (hg : LipschitzWith K g)
    (hs : Function.support g ⊆ Icc a b) :
    2 * (∫ x, g x ^ 2) ≤ (b - a) * (∫ x, g x ^ 2) +
      (b - a) * ∫ x, deriv g x ^ 2 := by
  let E := ∫ t in a..b, deriv g t ^ 2
  have hi : IntervalIntegrable (fun t => g t ^ 2) volume a b :=
    (hg.continuous.pow 2).intervalIntegrable _ _
  have he : IntervalIntegrable (fun _ => E) volume a b :=
    continuous_const.intervalIntegrable _ _
  have hz := left_zero hg.continuous hs
  have h := intervalIntegral.integral_mono_on hab (hi.const_mul 2)
    ((hi.const_mul (b - a)).add he) (fun _ hx => point_bound hg hz hx)
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
    (hi.const_mul (b - a)) he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const, smul_eq_mul] at h
  have hs' : Function.support (deriv g) ⊆ Icc a b :=
    support_deriv_subset.trans (closure_minimal hs isClosed_Icc)
  rw [← restrict_square hab hs, ← restrict_square hab hs']
  exact h

private theorem affine_width {w E : ℝ} (hE : 0 ≤ E) (h : 2 * 1 ≤ w * 1 + w * E) :
    3 - E ≤ 2 * w := by
  apply le_of_mul_le_mul_right _ (show 0 < 1 + E by linarith)
  nlinarith only [h, sq_nonneg (E - 1)]

/-- An affine lower bound on twice the interval length in terms of energy. -/
theorem energy_width (hab : a ≤ b) (hg : LipschitzWith K g)
    (hs : Function.support g ⊆ Icc a b) (hn : (∫ x, g x ^ 2) = 1) :
    3 - (∫ t, deriv g t ^ 2) ≤ 2 * (b - a) := by
  have h := energy_slice hab hg hs
  rw [hn] at h
  exact affine_width (integral_nonneg fun _ => sq_nonneg _) h

/-- Choose an integer translate and a common interpolation parameter for the
intervals. The translated target lies in twice their Minkowski average. -/
private theorem cover_of_width {q : ℕ} (hq : 0 < q) (a b : Fin q → ℝ)
    (hab : ∀ i, a i ≤ b i) (hw : (q : ℝ) ≤ ∑ i, (b i - a i)) (x : ℝ) :
    ∃ m : ℤ, ∃ y : Fin q → ℝ, (∀ i, y i ∈ Icc (a i) (b i)) ∧
      x = (m : ℝ) + (2 / (q : ℝ)) * ∑ i, y i := by
  let A := ∑ i, a i
  let W := ∑ i, (b i - a i)
  have hp : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  have hw' : (q : ℝ) ≤ W := hw
  have hw₀ : 0 < W := hp.trans_le hw'
  let r := x - (2 / (q : ℝ)) * A
  let m := ⌊r⌋
  let d := r - (m : ℝ)
  have hd : 0 ≤ d := sub_nonneg.mpr (Int.floor_le r)
  have hd' : d ≤ 1 := (sub_le_iff_le_add').mpr (Int.lt_floor_add_one r).le
  let t := d * (q : ℝ) / (2 * W)
  have ht : 0 ≤ t := div_nonneg (mul_nonneg hd hp.le) (by positivity)
  have ht' : t ≤ 1 := by
    apply (div_le_one (by positivity : 0 < 2 * W)).mpr
    nlinarith only [hw', hw₀, mul_le_mul_of_nonneg_right hd' hp.le]
  refine ⟨m, fun i => a i + t * (b i - a i), ?_, ?_⟩
  · intro i
    have hh := sub_nonneg.mpr (hab i)
    exact ⟨le_add_of_nonneg_right (mul_nonneg ht hh),
      by linarith [mul_le_mul_of_nonneg_right ht' hh]⟩
  · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change x = (m : ℝ) + (2 / (q : ℝ)) * (A + t * W)
    have htW : t * (2 * W) = d * (q : ℝ) := div_mul_cancel₀ _ (by positivity)
    have he : (2 / (q : ℝ)) * (t * W) = d := by
      field_simp
      linarith only [htW]
    rw [mul_add, he]
    unfold d r
    ring

/-- Averaged energy covering in dimension one. The last hypothesis is
the mean energy condition after multiplying by the positive family size.
The result gives actual summands in the intervals for every target. -/
theorem averaged_energy_cover {q : ℕ} (hq : 0 < q) (a b : Fin q → ℝ)
    (g : Fin q → ℝ → ℝ) (hab : ∀ i, a i ≤ b i)
    (hlip : ∀ i, ∃ K, LipschitzWith K (g i))
    (hs : ∀ i, Function.support (g i) ⊆ Icc (a i) (b i))
    (hnorm : ∀ i, (∫ x, g i x ^ 2) = 1)
    (henergy : (∑ i, ∫ x, deriv (g i) x ^ 2) ≤ (q : ℝ)) (x : ℝ) :
    ∃ m : ℤ, ∃ y : Fin q → ℝ, (∀ i, y i ∈ Icc (a i) (b i)) ∧
      x = (m : ℝ) + (2 / (q : ℝ)) * ∑ i, y i := by
  apply cover_of_width hq a b hab _ x
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    energy_width (hab i) (hlip i).choose_spec (hs i) (hnorm i)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
  linarith only [h, henergy]

/-! ## Nonseparable densities in coordinate boxes -/

variable {n : ℕ}

/-- Ordinary partial derivative, using the real coordinate on a line. -/
def partialAlong (f : (Fin n → ℝ) → ℝ) (i : Fin n) (x : Fin n → ℝ) : ℝ :=
  deriv (fun t : ℝ => f (Function.update x i t)) (x i)

private theorem line_lipschitz {f : (Fin n → ℝ) → ℝ} (hf : LipschitzWith K f)
    (i : Fin n) (x : Fin n → ℝ) :
    LipschitzWith K (fun t : ℝ => f (Function.update x i t)) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  refine le_trans (hf.dist_le_mul _ _) (mul_le_mul_of_nonneg_left ?_ K.coe_nonneg)
  apply (dist_pi_le_iff dist_nonneg).mpr
  intro j
  by_cases h : j = i
  · subst j
    simp
  · simp [Function.update_of_ne h]

private theorem integrable_partial_sq {f : (Fin n → ℝ) → ℝ}
    {a b : Fin n → ℝ} (hf : LipschitzWith K f) (hs : Function.support f ⊆ Icc a b)
    (i : Fin n) : Integrable (fun x => partialAlong f i x ^ 2) := by
  have hm : Measurable (partialAlong f i) := by
    let F := fun (x : Fin n → ℝ) (t : ℝ) => f (Function.update x i t)
    have hc : Continuous (Function.uncurry F) := hf.continuous.comp (continuous_update i)
    exact (measurable_deriv_with_param hc).comp
      (measurable_id.prodMk (continuous_apply i).measurable)
  have hsub : Function.support (fun x => partialAlong f i x ^ 2) ⊆ Icc a b := by
    intro x hx
    let u := fun t : ℝ => Function.update x i t
    have hu : Continuous u := continuous_const.update i continuous_id
    have hd : x i ∈ Function.support (deriv (f ∘ u)) := by
      by_contra h
      have h₀ : partialAlong f i x = 0 := Function.notMem_support.mp h
      exact hx (by simp [h₀])
    have hcl : tsupport (f ∘ u) ⊆ u ⁻¹' Icc a b :=
      closure_minimal (fun _ hy => hs hy) (isClosed_Icc.preimage hu)
    have hmem : Function.update x i (x i) ∈ Icc a b := hcl (support_deriv_subset hd)
    simpa using hmem
  apply (integrableOn_iff_integrable_of_support_subset hsub).mp
  refine Measure.integrableOn_of_bounded isCompact_Icc.measure_lt_top.ne
    (hm.pow_const 2).aestronglyMeasurable (M := (K : ℝ) ^ 2) ?_
  refine Eventually.of_forall fun x => ?_
  change ‖partialAlong f i x ^ 2‖ ≤ (K : ℝ) ^ 2
  rw [norm_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_deriv_le_of_lipschitz (line_lipschitz hf i x)) _

private def insert (i : Fin (n+1)) (t : ℝ) (y : Fin n → ℝ) : Fin (n+1) → ℝ :=
  i.insertNth (α := fun _ => ℝ) t y

private theorem fubini (i : Fin (n+1)) {f : (Fin (n+1) → ℝ) → ℝ}
    (hf : Integrable f) :
    Integrable (fun y => ∫ t, f (insert i t y)) ∧
      (∫ y, ∫ t, f (insert i t y)) = ∫ x, f x := by
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) i).symm
  have he : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ => ℝ) i).symm _
  have hi : Integrable (f ∘ e) (volume.prod volume) :=
    (he.integrable_comp_emb e.measurableEmbedding).mpr hf
  exact ⟨hi.integral_prod_right, (integral_prod_symm _ hi).symm.trans (he.integral_comp' f)⟩

/-- Slice along a coordinate and average over all parallel lines before
using the normalization of the density. No product decomposition is required. -/
theorem coordinate_energy_width {a b : Fin n → ℝ} {f : (Fin n → ℝ) → ℝ}
    (hab : a ≤ b) (hf : LipschitzWith K f) (hs : Function.support f ⊆ Icc a b)
    (hn : (∫ x, f x ^ 2) = 1) (i : Fin n) :
    3 - (∫ x, partialAlong f i x ^ 2) ≤ 2 * (b i - a i) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    have hi : Integrable (fun x => f x ^ 2) := by
      by_contra h
      exact one_ne_zero (hn.symm.trans (integral_undef h))
    obtain ⟨hm, hm'⟩ := fubini i hi
    obtain ⟨he, he'⟩ := fubini i (integrable_partial_sq hf hs i)
    have hline (y : Fin n → ℝ) :
        2 * (∫ t, f (insert i t y) ^ 2) ≤
        (b i - a i) * (∫ t, f (insert i t y) ^ 2) +
        (b i - a i) * ∫ t, partialAlong f i (insert i t y) ^ 2 := by
      let g := fun t => f (insert i t y)
      have hl : LipschitzWith K g := by
        simpa only [g, insert, Fin.update_insertNth] using line_lipschitz hf i (insert i 0 y)
      have hs' : Function.support g ⊆ Icc (a i) (b i) := by
        intro t ht
        have hm : insert i t y ∈ Icc a b := hs ht
        simpa only [insert, Fin.insertNth_apply_same] using
          (show insert i t y i ∈ Icc (a i) (b i) from ⟨hm.1 i, hm.2 i⟩)
      simpa only [g, partialAlong, insert, Fin.update_insertNth, Fin.insertNth_apply_same] using
        energy_slice (hab i) hl hs'
    have huv := integral_mono (hm.const_mul 2)
      ((hm.const_mul (b i - a i)).add (he.const_mul (b i - a i))) hline
    simp only [Pi.add_apply] at huv
    rw [integral_const_mul, integral_add (hm.const_mul (b i - a i)) (he.const_mul (b i - a i)),
      integral_const_mul, integral_const_mul, hm', he', hn] at huv
    exact affine_width (integral_nonneg fun _ => sq_nonneg _) huv

/-- Averaged energy covering for arbitrary coordinate boxes in every dimension.
The input functions can couple the coordinates. Only the diagonal entries
of the averaged energy bound are needed for the standard lattice. -/
theorem averaged_energy_box_cover {q : ℕ} (hq : 0 < q)
    (a b : Fin q → Fin n → ℝ) (g : Fin q → (Fin n → ℝ) → ℝ)
    (hab : ∀ i, a i ≤ b i) (hlip : ∀ i, ∃ C, LipschitzWith C (g i))
    (hs : ∀ i, Function.support (g i) ⊆ Icc (a i) (b i))
    (hnorm : ∀ i, (∫ x, g i x ^ 2) = 1)
    (henergy : ∀ j, (∑ i, ∫ x, partialAlong (g i) j x ^ 2) ≤ (q : ℝ))
    (x : Fin n → ℝ) :
    ∃ m : Fin n → ℤ, ∃ y : Fin q → Fin n → ℝ, (∀ i, y i ∈ Icc (a i) (b i)) ∧
      ∀ j, x j = (m j : ℝ) + (2 / (q : ℝ)) * ∑ i, y i j := by
  have hw (j : Fin n) : (q : ℝ) ≤ ∑ i, (b i j - a i j) := by
    have h := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      coordinate_energy_width (hab i) (hlip i).choose_spec (hs i) (hnorm i) j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum] at h
    linarith only [h, henergy j]
  choose m y hm hy using fun j => cover_of_width hq
    (fun i => a i j) (fun i => b i j) (fun i => hab i j) (hw j) (x j)
  exact ⟨m, fun i j => y j i, fun i => ⟨fun j => (hm j i).1, fun j => (hm j i).2⟩, hy⟩

end IPGeometry
