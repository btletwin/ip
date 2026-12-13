import IPGeometry.Variation

/-!
# Exact comparison under expansion

Iterate equal short stretches, then use the uniform quadratic error to
remove the accumulated error. This argument also applies to convex sets
with empty interior.
-/

open MeasureTheory Real
open scoped Real InnerProductSpace

noncomputable section
namespace IPGeometry

theorem stretch_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {v : E} (hv : ‖v‖ = 1) (s t : ℝ) (x : E) :
    stretchMap v s (stretchMap v t x) = stretchMap v (s+t) x := by
  rw [stretchMap_apply, stretchMap_apply, stretchMap_apply, inner_add_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, exp_add, add_assoc, ← add_smul]
  congr 2
  ring

/-- Arbitrarily fine subdivision removes a uniform quadratic loss. -/
private theorem subdivide (f : ℝ → ℝ) {C : ℝ} (_hC : 0 ≤ C)
    (h : ∀ x t : ℝ, 0 ≤ t → t ≤ 1/10 → f x ≤ f (t+x) + C*t^2)
    {s : ℝ} (hs : 0 ≤ s) : f 0 ≤ f s := by
  have iter (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/10) (k : ℕ) :
      f 0 ≤ f (k*t) + k*(C*t^2) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, add_mul, one_mul, add_comm ((k:ℝ)*t)]
      linarith only [ih, h (k*t) t ht hu]
  by_contra! hgt
  have hp := sub_pos.mpr hgt
  obtain ⟨k, hk⟩ := exists_nat_gt (max (10*s) (C*s^2/(f 0 - f s)))
  have ha := (max_lt_iff.mp hk).1
  have hb := (max_lt_iff.mp hk).2
  have hk' : 0 < (k:ℝ) := lt_of_le_of_lt (by positivity) ha
  have hu : s/k ≤ 1/10 := (div_le_iff₀ hk').mpr (by linarith only [ha])
  have hi := iter (s/k) (by positivity) hu k
  rw [mul_div_cancel₀ _ hk'.ne',
    show (k:ℝ) * (C * (s/k)^2) = C*s^2/k by field_simp] at hi
  have hc : C*s^2/k < f 0 - f s :=
    (div_lt_iff₀ hk').mpr (by rw [mul_comm (f 0 - f s)]; exact (div_lt_iff₀ hp).mp hb)
  linarith only [hc, hi]

namespace Body

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (D : Body E)

def expanded (v : E) (s : ℝ) : Body E :=
  ⟨stretchMap v s '' D.carrier,
   D.compact.image (stretchMap v s).continuous_of_finiteDimensional,
   D.convex.linear_image _, D.inhabited.image _⟩

theorem expansion {v : E} (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    wills D.carrier ≤ wills (stretchMap v s '' D.carrier) ∧
    wills (stretchMap v s '' D.carrier) ≤ exp s * wills D.carrier := by
  let f (t : ℝ) := log (wills (stretchMap v t '' D.carrier))
  have small (x t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1/10) :
      |f (t+x) - f x - t * (D.expanded v x).M v| ≤ (10+8*π^2*exp π)*t^2 := by
    have e : stretchMap v t '' (D.expanded v x).carrier =
        stretchMap v (t+x) '' D.carrier := by
      change stretchMap v t '' (stretchMap v x '' D.carrier) = _
      rw [Set.image_image]
      simp_rw [stretch_add hv]
    have h := (D.expanded v x).finite_stretch hv ht hu
    rw [e, log_div (show wills (stretchMap v (t+x) '' D.carrier) ≠ 0 from (D.expanded v (t+x)).pos.ne') (D.expanded v x).pos.ne'] at h
    exact h
  have hp : 0 < wills (stretchMap v s '' D.carrier) := (D.expanded v s).pos
  have h₀ : f 0 = log (wills D.carrier) := by unfold f; rw [D.stretch_zero]
  have hC : 0 ≤ 10+8*π^2*exp π := by positivity
  constructor
  · apply (log_le_log_iff D.pos hp).mp
    rw [← h₀]
    apply subdivide f hC _ hs
    intro x t ht hu
    have hm := mul_nonneg ht ((D.expanded v x).M_bounds hv).1
    linarith only [(abs_le.mp (small x t ht hu)).1, hm]
  · apply (log_le_log_iff hp (mul_pos (exp_pos _) D.pos)).mp
    rw [log_mul (exp_pos _).ne' D.pos.ne', log_exp, ← h₀]
    have aux : 0 - f 0 ≤ s - f s := by
      apply subdivide (fun x => x - f x) hC _ hs
      intro x t ht hu
      have hm := mul_le_mul_of_nonneg_left ((D.expanded v x).M_bounds hv).2 ht
      linarith only [(abs_le.mp (small x t ht hu)).2, hm]
    change f s ≤ _
    linarith only [aux]

end Body
end IPGeometry
