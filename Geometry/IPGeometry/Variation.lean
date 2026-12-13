import IPGeometry.LogPrice
import IPGeometry.Moments
import IPGeometry.Deform

/-!
# A Gaussian stretch in an arbitrary convex fiber

Integrate the two pointwise residual estimates in the original coordinates.
The first-order terms agree. The fourth moment controls the upper error.
-/

open MeasureTheory Real
open scoped Real

noncomputable section
namespace IPGeometry.Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (D : Body E)

/-- The original Jacobian-free integral. -/
def pulled (v : E) (s : ℝ) := ∫ x, D.deformed v s x

theorem change_variables {v : E} (hv : ‖v‖ = 1) (s : ℝ) :
    wills (stretchMap v s '' D.carrier) = exp s * D.pulled v s :=
  stretch_integral hv s _

theorem pulled_pos {v : E} (hv : ‖v‖ = 1) (s : ℝ) : 0 < D.pulled v s := by
  have hc := D.compact.image (stretchMap v s).continuous_of_finiteDimensional
  have hp := wills_one_le hc (D.inhabited.image _)
  rw [D.change_variables hv] at hp
  exact pos_of_mul_pos_right (zero_lt_one.trans_le hp) (exp_pos _).le

theorem pulled_lower {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10) :
    wills D.carrier - 2*s*π*D.moment v 2 - s^2*(8*π*D.moment v 2) ≤ D.pulled v s := by
  have h₂ := D.int_moment hv (.inl rfl)
  have h₁ := D.int_kernel.sub' (h₂.const_mul (2*s*π))
  have h₃ := (h₂.const_mul (8*π)).const_mul (s^2)
  calc
    _ = ∫ x, (kernel D.carrier x - (2*s*π)*(D.residual v x^2 * kernel D.carrier x)) -
        s^2*((8*π)*(D.residual v x^2 * kernel D.carrier x)) := by
      rw [integral_sub h₁ h₃, integral_sub D.int_kernel (h₂.const_mul _),
        integral_const_mul, integral_const_mul, integral_const_mul]
      rfl
    _ ≤ _ := by
      apply integral_mono (h₁.sub h₃) (D.deformed_integrable hv s)
      intro x
      have h := D.deformed_lower hv hs hu x
      simp only [sub_mul, one_mul, mul_assoc, Pi.sub_apply] at h ⊢
      exact h

theorem pulled_upper {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    D.pulled v s ≤ wills D.carrier - 2*s*π*D.moment v 2 +
      s^2*(4*π*D.moment v 2 + 4*π^2*D.moment v 4) := by
  have h₂ := D.int_moment hv (.inl rfl)
  have h₄ := D.int_moment hv (.inr rfl)
  have h₁ := D.int_kernel.sub' (h₂.const_mul (2*s*π))
  have h₃ := (h₂.const_mul (4*π)).add'' (h₄.const_mul (4*π^2))
  calc
    _ ≤ ∫ x, (kernel D.carrier x - (2*s*π)*(D.residual v x^2 * kernel D.carrier x)) +
        s^2*((4*π)*(D.residual v x^2 * kernel D.carrier x) +
          (4*π^2)*(D.residual v x^4 * kernel D.carrier x)) := by
      apply integral_mono (D.deformed_integrable hv s) (h₁.add (h₃.const_mul _))
      intro x
      have h := D.deformed_upper hv hs x
      simp only [add_mul, sub_mul, one_mul, mul_assoc, Pi.add_apply] at h ⊢
      exact h
    _ = _ := by
      rw [integral_add h₁ (h₃.const_mul _), integral_sub D.int_kernel (h₂.const_mul _),
        integral_const_mul, integral_const_mul, integral_add (h₂.const_mul _) (h₄.const_mul _),
        integral_const_mul, integral_const_mul]
      rfl


/-- Exact logarithmic price with an explicit dimension-independent error. -/
theorem finite_stretch {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10) :
    |log (wills (stretchMap v s '' D.carrier) / wills D.carrier) - s * D.M v| ≤
      (10 + 8*π^2*exp π)*s^2 := by
  rw [D.change_variables hv]
  exact log_price hs hu D.pos (D.pulled_pos hv s)
    (show 0 ≤ D.moment v 2 from integral_nonneg fun x => mul_nonneg (sq_nonneg _) (exp_pos _).le)
    (D.moment_two hv) (D.moment_four hv) (D.pulled_lower hv hs hu) (D.pulled_upper hv hs)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem stretch_zero (v : E) : stretchMap v 0 '' D.carrier = D.carrier := by
  have he : ⇑(stretchMap v 0) = id := by
    funext x
    simp [stretchMap_apply]
  rw [he, Set.image_id]

/-- The right log derivative in every unit direction is the corresponding
quadratic form of the normalized residual matrix. -/
theorem log_derivative {v : E} (hv : ‖v‖ = 1) :
    HasDerivWithinAt (fun s => log (wills (stretchMap v s '' D.carrier)))
      (D.M v) (Set.Ici 0) 0 := by
  apply right_log_derivative (C := 10 + 8*π^2*exp π)
  intro s hs hu
  have h := D.finite_stretch hv hs hu
  have hp : 0 < wills (stretchMap v s '' D.carrier) := by
    rw [D.change_variables hv]
    exact mul_pos (exp_pos _) (D.pulled_pos hv s)
  rw [log_div hp.ne' D.pos.ne'] at h
  rw [D.stretch_zero]
  exact h

end IPGeometry.Body
