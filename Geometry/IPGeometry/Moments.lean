import IPGeometry.Residual
import IPGeometry.Kernel
import IPGeometry.Price

/-!
# Directional moments for arbitrary convex fibers

A translated kernel majorizes an exponential tilt of the old kernel.
The opposite translations have the same integral. Together they give
dimension-independent moment bounds without regularity of the boundary.
-/

open MeasureTheory Real
open scoped Real

noncomputable section
namespace IPGeometry.Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (D : Body E)

/-- Pointwise estimate for a single tilt in a unit direction. -/
theorem tilt {v : E} (hv : ‖v‖ = 1) (x : E) (t : ℝ) :
    exp (2*π*t*D.residual v x) * kernel D.carrier x ≤
      exp (π*t^2) * kernel D.carrier (x - t • v) := by
  unfold kernel
  rw [← exp_add, ← exp_add, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (D.translate hv x t) pi_pos.le]

def envelope (v : E) (t : ℝ) (x : E) : ℝ :=
  exp (π*t^2) * (kernel D.carrier (x - t • v) + kernel D.carrier (x - (-t) • v))

theorem two_tilts {v : E} (hv : ‖v‖ = 1) (x : E) (t : ℝ) :
    (exp (2*π*t*D.residual v x) + exp (-(2*π*t*D.residual v x))) * kernel D.carrier x ≤
      D.envelope v t x := by
  have hm := D.tilt hv x (-t)
  rw [neg_sq, mul_neg, neg_mul] at hm
  rw [add_mul, envelope, mul_add]
  exact add_le_add (D.tilt hv x t) hm

theorem moment_dom {v : E} (hv : ‖v‖ = 1) (x : E) :
    (D.residual v x ^ 2 + D.residual v x ^ 4) * kernel D.carrier x ≤ D.envelope v 1 x := by
  have h := D.two_tilts hv x 1
  rw [mul_one] at h
  have e := price_moment_sharp (D.residual v x)
  rw [neg_mul, neg_mul] at e
  exact le_trans (mul_le_mul_of_nonneg_right e (exp_pos _).le) h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem int_kernel : Integrable (kernel D.carrier) :=
  kernel_integrable D.compact D.inhabited

theorem pos : 0 < wills D.carrier :=
  lt_of_lt_of_le zero_lt_one (wills_one_le D.compact D.inhabited)

theorem int_envelope (v : E) (t : ℝ) : Integrable (D.envelope v t) :=
  ((D.int_kernel.comp_sub_right (t • v)).add
    (D.int_kernel.comp_sub_right ((-t) • v))).const_mul _

theorem eval_envelope (v : E) (t : ℝ) :
    (∫ x, D.envelope v t x) = 2 * exp (π*t^2) * wills D.carrier := by
  unfold envelope
  rw [integral_const_mul, integral_add (D.int_kernel.comp_sub_right _)
    (D.int_kernel.comp_sub_right _), integral_sub_right_eq_self, integral_sub_right_eq_self]
  unfold wills
  ring

def moment (v : E) (k : ℕ) : ℝ :=
  ∫ x, D.residual v x ^ k * kernel D.carrier x

theorem int_moment {v : E} (hv : ‖v‖ = 1) {k : ℕ} (hk : k = 2 ∨ k = 4) :
    Integrable (fun x => D.residual v x ^ k * kernel D.carrier x) := by
  have hc : Continuous (kernel D.carrier) :=
    (continuous_const.mul ((Metric.continuous_infDist_pt _).pow 2)).rexp
  apply (D.int_envelope v 1).mono' (((D.continuous_residual v).pow k).mul hc).aestronglyMeasurable
  filter_upwards with x
  have h : 0 ≤ kernel D.carrier x := (exp_pos _).le
  apply le_trans _ (D.moment_dom hv x)
  rcases hk with rfl | rfl
  · rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) h)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) h
  · rw [Real.norm_of_nonneg (mul_nonneg (by positivity) h)]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _)) h

theorem moment_four {v : E} (hv : ‖v‖ = 1) :
    D.moment v 4 ≤ 2 * exp π * wills D.carrier := by
  have h := D.eval_envelope v 1
  rw [one_pow, mul_one] at h
  rw [← h, moment]
  apply integral_mono (D.int_moment hv (.inr rfl)) (D.int_envelope v 1)
  intro x
  exact le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (sq_nonneg _))
    (show 0 ≤ kernel D.carrier x from (exp_pos _).le)) (D.moment_dom hv x)


/-- The residual second moment is bounded by the variance of the centered
Gaussian on the line, independently of the fiber and of its dimension. -/
theorem moment_two {v : E} (hv : ‖v‖ = 1) :
    2 * π * D.moment v 2 ≤ wills D.carrier := by
  apply limit_moment D.pos
  intro t
  have hi := D.int_kernel.const_mul (2:ℝ)
  have hj := (D.int_moment hv (.inl rfl)).const_mul ((2*π*t)^2)
  have h : (∫ x, 2 * kernel D.carrier x +
      (2*π*t)^2 * (D.residual v x ^ 2 * kernel D.carrier x)) ≤ ∫ x, D.envelope v t x := by
    apply integral_mono (hi.add hj) (D.int_envelope v t)
    intro x
    apply le_trans _ (D.two_tilts hv x t)
    have h := mul_le_mul_of_nonneg_right (shift_coshsq (2*π*t*D.residual v x))
      (show 0 ≤ kernel D.carrier x from (exp_pos _).le)
    simpa only [add_mul, mul_pow, mul_assoc] using h
  rw [integral_add hi hj, integral_const_mul, integral_const_mul, D.eval_envelope] at h
  exact h

/-- Directional quadratic form of the matrix I − 2π E[RRᵀ]. -/
def M (v : E) : ℝ := 1 - 2*π*D.moment v 2 / wills D.carrier

theorem M_bounds {v : E} (hv : ‖v‖ = 1) : 0 ≤ D.M v ∧ D.M v ≤ 1 := by
  have hm : 0 ≤ D.moment v 2 := integral_nonneg fun x =>
    mul_nonneg (sq_nonneg _) (exp_pos _).le
  unfold M
  exact ⟨sub_nonneg.mpr ((div_le_one D.pos).mpr (D.moment_two hv)),
    sub_le_self _ (div_nonneg (by positivity) D.pos.le)⟩

end IPGeometry.Body
