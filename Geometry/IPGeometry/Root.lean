import IPGeometry.Gaussian
import IPGeometry.Kernel

/-!
# Initial mass for a general hidden body

An orthonormal coordinate change preserves volume. The Gaussian kernel
of a compact set inside a box is bounded pointwise by the box kernel.
Use the same inverse scale as the executable solver.
-/

open MeasureTheory Real Set IP.Gaussian
open scoped Real InnerProductSpace
noncomputable section
namespace IPGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  {n : ℕ} (e : OrthonormalBasis (Fin n) ℝ E)

theorem wills_le_boxMass {K : Set E} (hc : IsCompact K) (hn : K.Nonempty)
    {a b : Fin n → ℝ} (hb : ∀ y ∈ K, ∀ i, ⟪e i,y⟫_ℝ ∈ Icc (a i) (b i)) :
    wills K ≤ boxMass a b := by
  let f (z : Fin n → ℝ) := exp (-π * ∑ i, Metric.infDist (z i) (Icc (a i) (b i)) ^ 2)
  let T := e.measurableEquiv.trans (EuclideanSpace.measurableEquiv (Fin n))
  have hT : MeasurePreserving T :=
    (EuclideanSpace.volume_preserving_measurableEquiv _).comp e.measurePreserving_measurableEquiv
  have hi : (∫ x, f (T x)) = boxMass a b := hT.integral_comp' f
  have hp : 0 < boxMass a b := by
    obtain ⟨y,hy⟩ := hn
    have hle (i) := ((hb y hy i).1.trans (hb y hy i).2)
    rw [box_formula hle]
    exact Finset.prod_pos fun i _ => add_pos_of_pos_of_nonneg one_pos (sub_nonneg.mpr (hle i))
  rw [← hi]
  apply integral_mono (kernel_integrable hc hn) (Integrable.of_integral_ne_zero (hi.symm ▸ hp.ne'))
  intro x
  obtain ⟨y,hy,he⟩ := hc.exists_infDist_eq_dist hn x
  rw [kernel, he, dist_eq_norm, ← e.sum_sq_inner_right (x-y)]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr pi_pos.le)
  apply Finset.sum_le_sum
  intro i _
  have he' : T x i = ⟪e i,x⟫_ℝ := e.repr_apply_apply x i
  rw [he', inner_sub_right, ← sq_abs (⟪e i,x⟫_ℝ - ⟪e i,y⟫_ℝ), ← Real.dist_eq]
  exact pow_le_pow_left₀ Metric.infDist_nonneg (Metric.infDist_le_dist_of_mem (hb y hy i)) 2

/-- At the root the visible projection is a point. The sole section has
mass in [1,2), including in dimension zero. -/
theorem root_mass {K : Set E} (hc : IsCompact K) (hn : K.Nonempty) (B : ℕ)
    (hb : ∀ y ∈ K, ∀ i, |⟪e i,y⟫_ℝ| ≤ (B:ℝ) / rootScale n B) :
    1 ≤ wills K ∧ wills K < 2 := by
  let q := rootScale n B
  let r := (B:ℝ) / q
  have hq : 0 < q := Nat.zero_lt_succ _
  have hr : 0 ≤ r := by unfold r; positivity
  have hle : wills K ≤ boxMass (n := n) (fun _ => -r) (fun _ => r) :=
    wills_le_boxMass e hc hn (fun y hy i => abs_le.mp (hb y hy i))
  refine ⟨wills_one_le hc hn, hle.trans_lt ?_⟩
  let w : Fin n → ℕ := fun _ => 2*B
  have h := IP.Gaussian.root_bound (List.ofFn w) B (by simp [w])
  rw [List.length_ofFn] at h
  have hw := weight_eq_integral hq w
  have he : boxMass (n := n) (fun _ => -r) (fun _ => r) =
      boxMass (fun _ => 0) (fun i => (w i : ℝ) / q) := by
    rw [box_formula (fun _ => neg_le_self hr), box_formula (fun i => by positivity)]
    apply Finset.prod_congr rfl
    intro i _
    simp only [r, w, Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [he, ← hw, div_lt_iff₀ (by positivity)]
  exact_mod_cast h

end IPGeometry
