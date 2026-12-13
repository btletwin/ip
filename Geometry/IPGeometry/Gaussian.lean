import IP.Gaussian
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Gaussian integral of an interval and a coordinate box

This is the analytic justification for the executable Wills weights.
The product uses squared Euclidean distance, expressed as the sum of the
squared distances to each coordinate interval.
-/

open MeasureTheory Set Real
open scoped Real

noncomputable section

namespace IPGeometry

def intervalMass (a b : ℝ) :=
  ∫ z : ℝ, Real.exp (-π * Metric.infDist z (Icc a b) ^ 2)

private theorem distance_left {a b z : ℝ} (h : a ≤ b) (hz : z ≤ a) :
    Metric.infDist z (Icc a b) = |z-a| := by
  refine le_antisymm ?_ ?_
  · rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem (left_mem_Icc.mpr h)
  · rw [Metric.le_infDist (nonempty_Icc.mpr h)]
    intro y hy
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hz),
      abs_of_nonpos (sub_nonpos.mpr (hz.trans hy.1))]
    linarith [hy.1]

private theorem distance_right {a b z : ℝ} (h : a ≤ b) (hz : b ≤ z) :
    Metric.infDist z (Icc a b) = |z-b| := by
  refine le_antisymm ?_ ?_
  · rw [← Real.dist_eq]
    exact Metric.infDist_le_dist_of_mem (right_mem_Icc.mpr h)
  · rw [Metric.le_infDist (nonempty_Icc.mpr h)]
    intro y hy
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hz),
      abs_of_nonneg (sub_nonneg.mpr (hy.2.trans hz))]
    linarith [hy.2]

/-- The two translated tails reassemble into the full Gaussian. The
middle piece has constant density one, also when the interval is a point. -/
theorem interval_formula {a b : ℝ} (h : a ≤ b) :
    intervalMass a b = 1 + (b - a) := by
  let g := fun z : ℝ => Real.exp (-π * z ^ 2)
  let l := (Iic 0).indicator g
  let r := (Ioi 0).indicator g
  let m := (Ioc a b).indicator (fun _ : ℝ => (1 : ℝ))
  have hg : Integrable g := integrable_exp_neg_mul_sq Real.pi_pos
  have hl : Integrable l := hg.indicator measurableSet_Iic
  have hr : Integrable r := hg.indicator measurableSet_Ioi
  have hm : Integrable m := (integrable_indicator_iff measurableSet_Ioc).mpr
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top))
  have split : (fun z : ℝ => Real.exp (-π * Metric.infDist z (Icc a b) ^ 2)) =
      fun z => l (z-a) + r (z-b) + m z := by
    funext z
    rcases le_or_gt z a with hz | hz
    · have hmz : z ∉ Ioc a b := fun h' => hz.not_gt h'.1
      have hrz : z-b ∉ Ioi (0 : ℝ) := not_lt.mpr (sub_nonpos.mpr (hz.trans h))
      rw [distance_left h hz, sq_abs]
      simp only [l, r, m, g, indicator_of_mem (show z-a ∈ Iic (0:ℝ) from sub_nonpos.mpr hz),
        indicator_of_notMem hrz, indicator_of_notMem hmz, add_zero]
    · have hlz : z-a ∉ Iic (0 : ℝ) := not_le.mpr (sub_pos.mpr hz)
      rcases le_or_gt z b with hu | hu
      · have hrz : z-b ∉ Ioi (0 : ℝ) := not_lt.mpr (sub_nonpos.mpr hu)
        rw [Metric.infDist_zero_of_mem (show z ∈ Icc a b from ⟨hz.le,hu⟩)]
        simp [l, r, m, indicator_of_notMem hlz, indicator_of_notMem hrz,
          indicator_of_mem (show z ∈ Ioc a b from ⟨hz,hu⟩)]
      · have hmz : z ∉ Ioc a b := fun h' => hu.not_ge h'.2
        rw [distance_right h hu.le, sq_abs]
        simp only [l, r, m, g, indicator_of_notMem hlz,
          indicator_of_mem (show z-b ∈ Ioi (0:ℝ) from sub_pos.mpr hu),
          indicator_of_notMem hmz, zero_add, add_zero]
  have glue : (fun z => l z + r z) = g := by
    funext z
    rcases le_or_gt z 0 with hz | hz
    · simp [l, r, hz, not_lt.mpr hz]
    · simp [l, r, hz, not_le.mpr hz]
  have mid : (∫ z, m z) = b - a := by
    change (∫ z, (Ioc a b).indicator (1 : ℝ → ℝ) z) = _
    rw [integral_indicator_one measurableSet_Ioc, Real.volume_real_Ioc_of_le h]
  unfold intervalMass
  have hsum : Integrable (fun x => l (x-a) + r (x-b)) :=
    (hl.comp_sub_right a).add (hr.comp_sub_right b)
  rw [split, integral_add hsum hm,
    integral_add (hl.comp_sub_right a) (hr.comp_sub_right b),
    integral_sub_right_eq_self l a, integral_sub_right_eq_self r b, ← integral_add hl hr,
    glue, mid]
  unfold g
  rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]

theorem scaled_interval {t a b : ℝ} (ht : 0 ≤ t) (h : a ≤ b) :
    intervalMass (t*a) (t*b) = 1 + t * (b-a) := by
  rw [interval_formula (mul_le_mul_of_nonneg_left h ht), mul_sub]

/-- Differentiate in the logarithm of the scale. -/
theorem interval_log_derivative {a b t : ℝ} (h : a ≤ b) (ht : 0 ≤ t) :
    HasDerivAt (fun s => Real.log (intervalMass (Real.exp s * t * a) (Real.exp s * t * b)))
      (t * (b-a) / (1 + t * (b-a))) 0 := by
  have e (s : ℝ) := scaled_interval (mul_nonneg (Real.exp_pos s).le ht) h
  simp_rw [e]
  have h₁ := (((Real.hasDerivAt_exp 0).mul_const t).mul_const (b-a)).const_add 1
  have h₂ : 1 + Real.exp 0 * t * (b-a) ≠ 0 :=
    ne_of_gt (add_pos_of_pos_of_nonneg one_pos
      (mul_nonneg (mul_nonneg (Real.exp_pos _).le ht) (sub_nonneg.mpr h)))
  simpa using h₁.log h₂

def boxMass {n : ℕ} (a b : Fin n → ℝ) :=
  ∫ z : Fin n → ℝ, Real.exp (-π * ∑ i, Metric.infDist (z i) (Icc (a i) (b i)) ^ 2)

theorem box_formula {n : ℕ} {a b : Fin n → ℝ} (h : ∀ i, a i ≤ b i) :
    boxMass a b = ∏ i, (1 + (b i - a i)) := by
  let f := fun (i : Fin n) (x : ℝ) => Real.exp (-π * Metric.infDist x (Icc (a i) (b i)) ^ 2)
  have e (z : Fin n → ℝ) :
      Real.exp (-π * ∑ i, Metric.infDist (z i) (Icc (a i) (b i)) ^ 2) = ∏ i, f i (z i) := by
    rw [Finset.mul_sum, Real.exp_sum]
  unfold boxMass
  simp_rw [e]
  rw [integral_fin_nat_prod_volume_eq_prod (E := fun _ : Fin n => ℝ) f]
  exact Finset.prod_congr rfl (fun i _ => interval_formula (h i))

/-- Identify the discrete numerator in the solver with the actual integral. -/
theorem weight_eq_integral {n : ℕ} {q : ℕ} (hq : 0 < q) (w : Fin n → ℕ) :
    (IP.Gaussian.massProduct q (List.ofFn w) : ℝ) / (q:ℝ)^n =
      boxMass (fun _ => 0) (fun i => (w i : ℝ) / q) := by
  have prod (ws : List ℕ) :
      (IP.Gaussian.massProduct q ws : ℝ) = (ws.map fun v : ℕ => (q : ℝ) + v).prod := by
    induction ws with
    | nil => simp [IP.Gaussian.massProduct]
    | cons v vs ih => simp [IP.Gaussian.massProduct, IP.Gaussian.mass, ih]
  have qp : (q:ℝ)^n = ∏ _ : Fin n, (q:ℝ) := by simp
  rw [box_formula (fun i => by positivity), prod, List.map_ofFn, Fin.prod_ofFn, qp]
  simp only [Function.comp_apply, sub_zero]
  rw [← Finset.prod_div_distrib]
  apply Finset.prod_congr rfl
  intro i _
  rw [add_div, div_self (by positivity : (q : ℝ) ≠ 0)]

open IP.Gaussian

/-- The exact derivative used to schedule a dyadic stretch. -/
theorem slope_formula {q : ℕ} (hq : 0 < q) (w : ℕ) :
    HasDerivAt (fun s => Real.log (intervalMass 0 (Real.exp s * (1 / q) * w)))
      (IP.Gaussian.slope q w : ℝ) 0 := by
  have hs : (IP.Gaussian.slope q w : ℝ) = (1 / (q:ℝ)) * w / (1 + 1 / (q:ℝ) * w) := by
    unfold IP.Gaussian.slope IP.Gaussian.mass
    push_cast
    have h : (q:ℝ) ≠ 0 := by positivity
    field_simp
  rw [hs]
  simpa using interval_log_derivative (show (0 : ℝ) ≤ w from by positivity)
    (show 0 ≤ 1 / (q:ℝ) from by positivity)

/-- On every feasible branch the numerator evaluated by the solver is
the Gaussian integral of its scaled enclosing box, translated to the origin. -/
theorem solver_weight {n q B : ℕ} {p : IP.System n} {axes : List (Fin n)}
    {x : IP.Point n} (hq : 0 < q) (hp : Valid p axes x) (hb : Inside B axes x) :
    let ws := widths B p axes
    (weight q B p axes : ℝ) / (q : ℝ)^axes.length =
      boxMass (n := ws.length) (fun _ => 0) (fun i => (ws.get i : ℝ) / q) := by
  let ws := widths B p axes
  have e := weight_eq_integral hq ws.get
  rw [List.ofFn_get] at e
  have pos := weight_pos hq hp hb
  let live := (slabs B p axes).all fun s => decide (0 < s.mass)
  have hw : weight q B p axes = live.toNat * massProduct q ws := rfl
  rw [hw] at pos
  have ht : live.toNat = 1 := by cases h : live <;> simp [h] at pos ⊢
  have hen : ws.length = axes.length := by simp [ws, widths, slabs]
  rw [hw, ht, one_mul, ← hen]
  exact e

end IPGeometry
