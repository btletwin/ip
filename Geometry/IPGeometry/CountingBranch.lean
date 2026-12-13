import IPGeometry.LocalCount
import IPGeometry.NestedExecution

/-!
# Charging a bottom-level block by local ball counts

The children have distinct projected lattice values in a convex body.
A count in each ball of radius 2√d suffices for the global branching
inequality. The factor four absorbs both the lost half of the volume
and dilation by two. The local ball estimate remains a geometric input.
-/

namespace IPGeometry.Nested

open IPGeometry.LocalCount IPGeometry.CoveringProblems

theorem Step.of_local_count {cfg : Params} {s : Finset ℕ} {d k : ℕ} {fs : IP.NestedCost.Flag}
    {U : Sections} {vs : List Sections} {A : Set (Space d)} {c : Space d}
    {X : Finset (Space d)} {C : ℝ}
    (hd : 0 < d) (h₀ : 0 ∈ s)
    (body : Body A) (mom : SecondMoment A c) (points : ∀ x ∈ X, x ∈ A)
    (assigned : vs.length ≤ X.card) (hC : 0 ≤ C) (base : 4*C ≤ (cfg.B.val : ℝ))
    (balls : LocalCount.Local X (Real.sqrt (4*d)) (C^d * U.val 0))
    (restriction : ∀ V ∈ vs, V.val 0 = 1 ∧ ∀ i ∈ s, i ≠ 0 → V.val i ≤ U.val i) :
    Step cfg s (k+d) fs k fs U vs := by
  refine Step.fixBlock hd h₀ ?_ restriction
  have h : (2:ℝ)^(d+1) ≤ 4^d := by
    rw [show (4:ℝ) = 2^2 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  refine (Nat.cast_le.mpr assigned).trans ((LocalCount.count hd body mom points balls).trans ?_)
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (U.nn 0)
  refine (mul_le_mul_of_nonneg_right h (pow_nonneg hC _)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) base d

end IPGeometry.Nested
