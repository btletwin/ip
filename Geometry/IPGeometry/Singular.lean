import IPGeometry.ContinuousValue
import IPGeometry.TorusMeasure

/-!
# Singular forms on a fixed torus

The square root of a positive semidefinite form obeys the triangle
inequality, by passage from regularized metrics. The infimum over lattice
translates is therefore continuous even when no nearest translate exists.
A continuous test on a compact lattice torus has uniform residue averages
converging to its Haar integral. Applying this to the squared distance
identifies the value oracle for every trace-one form on the same torus.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace IPGeometry.Forms

open IPGeometry.Sampling IPGeometry.TorusGrid

variable {m : ℕ} {Q : Mat m}

/-- Passage to the boundary of the positive semidefinite cone. -/
theorem sqrt_triangle (hm : 0 < m) (hQ : Traced Q) (x y : Vec m) :
    √(eval Q (x+y)) ≤ √(eval Q x) + √(eval Q y) := by
  let R := fun n : ℕ => mix Q (uniform m) (1/((n+1:ℕ):ℝ))
  have lim (z : Vec m) : Tendsto (fun n => √(eval (R n) z)) atTop (𝓝 √(eval Q z)) := by
    apply Tendsto.sqrt
    simp only [R, eval_mix, Nat.cast_add, Nat.cast_one]
    have h := tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub h).mul_const (eval Q z)).add
      (h.mul_const (eval (uniform m) z))
  apply le_of_tendsto_of_tendsto (lim (x+y)) ((lim x).add (lim y))
  refine Eventually.of_forall fun n => ?_
  have hr : Regular (n+1) (R n) := regularize hQ hm (Nat.succ_pos n)
  obtain ⟨T, ht⟩ := realize hm (Nat.succ_pos n) hr
  simp only [← ht, Real.sqrt_sq (norm_nonneg _), map_add]
  exact norm_add_le _ _

/-- Only a candidate upper bound is used. Attainment can fail for a
singular form with an irrational null space. -/
theorem sqrt_distance_le (M : AddSubgroup (Vec m)) (hm : 0 < m) (hQ : Traced Q)
    (x y : Vec m) :
    √(distanceSq M Q x) ≤ √(distanceSq M Q y) + √(eval Q (x-y)) := by
  rw [← sub_le_iff_le_add]
  rcases le_total (√(distanceSq M Q x) - √(eval Q (x-y))) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  apply le_ciInf
  intro t
  have hu := Real.sqrt_le_sqrt (distanceSq_le hQ M x t)
  have htri := sqrt_triangle hm hQ (y-t.val) (x-y)
  rw [show y - t.val + (x-y) = x - t.val by abel] at htri
  exact (pow_le_pow_left₀ h (sub_le_iff_le_add.mpr (hu.trans htri)) 2).trans_eq
    (Real.sq_sqrt (hQ.positive _))

theorem continuous_distanceSq (M : AddSubgroup (Vec m)) (hm : 0 < m) (hQ : Traced Q) :
    Continuous (distanceSq M Q) := by
  have he : Continuous (eval Q) := by
    unfold eval
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  have hz : eval Q 0 = 0 := by simp [eval]
  have hc : Continuous fun x => √(distanceSq M Q x) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _)
      (g := fun x => √(eval Q (x-y))) (fun x => ?_) ?_
    · have h₁ := sqrt_distance_le M hm hQ x y
      have h₂ := sqrt_distance_le M hm hQ y x
      have heq : eval Q (y-x) = eval Q (x-y) := by
        rw [← neg_sub x y]
        simp only [eval, Pi.neg_apply, mul_neg, neg_mul, neg_neg]
      rw [heq] at h₂
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith only [h₁,h₂]
    · have h := (he.comp (continuous_id.sub (continuous_const (y := y)))).sqrt.tendsto y
      simpa only [Function.comp_def, id_eq, sub_self, hz, Real.sqrt_zero] using h
  simpa only [Real.sq_sqrt (distanceSq_nonneg hQ M _)] using hc.pow 2

variable (e : Module.Basis (Fin m) ℝ (Vec m))

/-- The objective as a function on the fixed torus, independent of
regularization or a choice of measurable fundamental cell. -/
def torusCost (Q : Mat m) (z : Vec m ⧸ lattice e) : ℝ :=
  distanceSq (lattice e) Q ((QuotientAddGroup.mk'_surjective (lattice e)) z).choose

theorem torusCost_mk (hQ : Traced Q) (x : Vec m) :
    torusCost e Q (QuotientAddGroup.mk' (lattice e) x) = distanceSq (lattice e) Q x := by
  have le (a b : Vec m) (he : (a : Vec m ⧸ lattice e) = b) :
      distanceSq (lattice e) Q a ≤ distanceSq (lattice e) Q b := by
    apply le_ciInf
    intro t
    have h := (lattice e).add_mem (QuotientAddGroup.eq_iff_sub_mem.mp he) t.property
    have ht := distanceSq_le hQ (lattice e) a ⟨_,h⟩
    change distanceSq (lattice e) Q a ≤ eval Q (a - (a-b+t.val)) at ht
    rwa [show a - (a-b+t.val) = b - t.val by abel] at ht
  have h := ((QuotientAddGroup.mk'_surjective (lattice e))
    (QuotientAddGroup.mk' (lattice e) x)).choose_spec
  exact le_antisymm (le _ _ h) (le _ _ h.symm)

theorem torusCost_continuous (hm : 0 < m) (hQ : Traced Q) :
    Continuous (torusCost e Q) := by
  apply (QuotientAddGroup.isQuotientMap_mk (lattice e)).continuous_iff.mpr
  have he : torusCost e Q ∘ QuotientAddGroup.mk = distanceSq (lattice e) Q :=
    funext (torusCost_mk e hQ)
  rw [he]
  exact continuous_distanceSq _ hm hQ


section Uniform

variable {G : Type*} [SeminormedAddCommGroup G] [CompactSpace G] [MeasurableSpace G]
    [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- Agreement of finite and Haar means up to the modulus of continuity
of the test at a covering radius of the grid. -/
theorem grid_continuous_bound (H : AddSubgroup G) [Fintype H] (g : G → ℝ)
    (hg : Continuous g) {δ ε : ℝ}
    (modulus : ∀ ⦃x y : G⦄, dist x y < δ → dist (g x) (g y) < ε)
    (net : ∀ z : G, ∃ t : H, ‖z - (t:G)‖ < δ) :
    |mean (fun q : H => g (q:G)) - ∫ z, g z ∂μ| ≤ ε := by
  let F := fun z => mean (fun q : H => g ((q:G)+z))
  let A := mean (fun q : H => g (q:G))
  have hi (q : H) (_ : q ∈ Finset.univ) : Integrable (fun z => g ((q:G)+z)) μ :=
    (hg.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have hF : Integrable F μ := (integrable_finset_sum Finset.univ hi).div_const _
  have hmean : (∫ z, F z ∂μ) = ∫ z, g z ∂μ := by
    unfold F mean
    rw [integral_div, integral_finset_sum _ hi]
    simp_rw [integral_add_left_eq_self g]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
      mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  have hp (z : G) : |F z - A| ≤ ε := by
    obtain ⟨t, ht⟩ := net z
    have he : A = mean (fun q : H => g ((q:G) + (t:G))) := by
      unfold A mean
      rw [translate]
    rw [he]
    unfold F mean
    rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_nonneg (Nat.cast_nonneg (Fintype.card H) : (0:ℝ) ≤ Fintype.card H)]
    apply (div_le_iff₀ (by positivity)).mpr
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hh (q : H) : |g ((q:G)+z) - g ((q:G)+(t:G))| ≤ ε := by
      rw [← Real.dist_eq]
      exact (modulus (by rw [dist_add_left, dist_eq_norm]; exact ht)).le
    refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
  have hlo := integral_mono (integrable_const (A-ε)) hF
    (fun z => by linarith only [(abs_le.mp (hp z)).1])
  have hhi := integral_mono hF (integrable_const (A+ε))
    (fun z => by linarith only [(abs_le.mp (hp z)).2])
  rw [integral_const, measureReal_univ_eq_one, one_smul, hmean] at hlo hhi
  change |A - ∫ z, g z ∂μ| ≤ ε
  rw [abs_le]
  constructor <;> linarith only [hlo,hhi]

end Uniform

section Torus

variable [MeasurableSpace (Vec m ⧸ lattice e)] [BorelSpace (Vec m ⧸ lattice e)]
    (μ : Measure (Vec m ⧸ lattice e)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

/-- The same residue rule converges for every continuous test, with
no assumption about strict positivity of a metric tensor. -/
theorem residue_tendsto (g : Vec m ⧸ lattice e → ℝ) (hg : Continuous g) :
    Tendsto (fun p => mean (fun c : Fin m → Fin p =>
      g (QuotientAddGroup.mk' (lattice e) (gridPoint e c)))) atTop (𝓝 (∫ z, g z ∂μ)) := by
  have hu : UniformContinuous g :=
    uniformContinuousOn_univ.mp (isCompact_univ.uniformContinuousOn_of_continuous hg.continuousOn)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ,hδ,hmod⟩ := Metric.uniformContinuous_iff.mp hu (ε/2) (half_pos hε)
  filter_upwards [eventually_gt_atTop (0:ℕ),
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (2*√(f μ)/δ))] with p hp ht
  letI := residueFintype e hp
  have hnet (z : Vec m ⧸ lattice e) :
      ∃ t : grid (Vec m ⧸ lattice e) p, ‖z - (t : Vec m ⧸ lattice e)‖ < δ := by
    obtain ⟨t,ht'⟩ := nearest hp z
    refine ⟨t, ht'.trans_lt ((div_lt_iff₀ (Nat.cast_pos.mpr hp)).mpr ?_)⟩
    exact (norm_le_two μ _).trans_lt (by rw [mul_comm δ]; exact (div_lt_iff₀ hδ).mp ht)
  have h := grid_continuous_bound μ _ g hg hmod hnet
  unfold mean at h
  rw [← residue_mean e hp (fun z => g (z : Vec m ⧸ lattice e))] at h
  simp only [residue_formula] at h
  rw [Real.dist_eq]
  exact h.trans_lt (half_lt_self hε)

theorem mean_tendsto_integral (hm : 0 < m) (hQ : Traced Q) :
    Tendsto (fun p => mean (observation e p Q)) atTop (𝓝 (∫ z, torusCost e Q z ∂μ)) := by
  have h := residue_tendsto e μ _ (torusCost_continuous e hm hQ)
  simp only [torusCost_mk e hQ] at h
  exact h

theorem value_eq_integral (hm : 0 < m) (hQ : Traced Q) :
    value e Q = ∫ z, torusCost e Q z ∂μ :=
  (mean_tendsto_integral e μ hm hQ).limUnder_eq

end Torus

/-- The grid limit exists for every positive semidefinite trace-one form. -/
theorem mean_tendsto (hm : 0 < m) (hQ : Traced Q) :
    Tendsto (fun p => mean (observation e p Q)) atTop (𝓝 (value e Q)) := by
  letI : MeasurableSpace (Vec m ⧸ lattice e) := borel _
  letI : BorelSpace (Vec m ⧸ lattice e) := ⟨rfl⟩
  rw [value_eq_integral e (haar e) hm hQ]
  exact mean_tendsto_integral e (haar e) hm hQ

end IPGeometry.Forms
