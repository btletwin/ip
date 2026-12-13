import IPGeometry.CoveringProblems

/-!
# Local to global counting for a convex body

In Lemma 3.2 of the nested draft, translate the part near the center
by every point being counted. The translates all lie in twice the body.
The multiplicity at a fixed target is bounded by one local ball count.
This argument applies to every finite set of points, without a generic
position requirement or an assumption on the boundary of the body.
-/

namespace IPGeometry.LocalCount

open MeasureTheory Set CoveringProblems
open scoped Pointwise

variable {n : ℕ} {A S : Set (Space n)} {X : Finset (Space n)} {M : ℝ}

/-- All balls of the given radius contain at most M of the points.
Quantifying over finite subsets avoids choosing a membership algorithm. -/
def Local (X : Finset (Space n)) (r M : ℝ) : Prop :=
  ∀ (z : Space n) (Y : Finset (Space n)), Y ⊆ X →
    (∀ p ∈ Y, dist z p ≤ r) → (Y.card : ℝ) ≤ M

theorem global_bound (body : Body A) (points : ∀ p ∈ X, p ∈ A)
    (compact : IsCompact S) (part : S ⊆ A)
    (half : volume.real A ≤ 2 * volume.real S)
    {r : ℝ} {c : Space n} (near : ∀ y ∈ S, dist y c ≤ r)
    (bound : Local X r M) : (X.card : ℝ) ≤ 2^(n+1)*M := by
  classical
  let f := S.indicator (fun _ => (1 : ℝ))
  let D := (2:ℝ) • A
  have hD : IsCompact D := body.1.smul _
  have hfi : Integrable f :=
    (integrable_indicator_iff compact.measurableSet).mpr
      (integrableOn_const compact.measure_lt_top.ne)
  have hgi : Integrable (D.indicator (fun _ => M)) :=
    (integrable_indicator_iff hD.measurableSet).mpr (integrableOn_const hD.measure_lt_top.ne)
  have hp (z : Space n) : (∑ p ∈ X, f (z-p)) ≤ D.indicator (fun _ => M) z := by
    let Y := X.filter fun p => z-p ∈ S
    have sub : Y ⊆ X := Finset.filter_subset _ _
    have he : ∑ p ∈ X, f (z-p) = (Y.card : ℝ) := by
      rw [← Finset.sum_subset sub (f := fun p => f (z-p)) (by
        intro p hp hn
        exact Set.indicator_of_notMem (fun h => hn (Finset.mem_filter.mpr ⟨hp,h⟩)) _)]
      have one : ∑ p ∈ Y, f (z-p) = ∑ _p ∈ Y, (1:ℝ) :=
        Finset.sum_congr rfl fun _ h => Set.indicator_of_mem (Finset.mem_filter.mp h).2 _
      rw [one, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [he]
    by_cases hz : z ∈ D
    · rw [Set.indicator_of_mem hz]
      apply bound (z-c) Y sub
      intro p h
      have hy := near (z-p) (Finset.mem_filter.mp h).2
      rwa [dist_eq_norm, sub_right_comm, ← dist_eq_norm]
    · rw [Set.indicator_of_notMem hz]
      have hy : Y = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro p hp
        obtain ⟨hx, hs⟩ := Finset.mem_filter.mp hp
        apply hz
        refine mem_smul_set.mpr ⟨_, body.2.1 (points p hx) (part hs)
          (show (0:ℝ) ≤ 1/2 by norm_num) (show (0:ℝ) ≤ 1/2 by norm_num)
          (by norm_num), ?_⟩
        rw [smul_add, smul_smul, smul_smul, show (2:ℝ)*(1/2) = 1 by norm_num,
          one_smul, one_smul, add_sub_cancel]
      simp [hy]
  have hsum : Integrable (fun z => ∑ p ∈ X, f (z-p)) :=
    integrable_finset_sum _ (fun p _ => hfi.comp_sub_right p)
  have h := integral_mono hsum hgi hp
  have hi : ∫ z, f z = volume.real S := integral_indicator_one compact.measurableSet
  rw [integral_finset_sum _ (fun p _ => hfi.comp_sub_right p),
    integral_indicator_const _ hD.measurableSet, smul_eq_mul] at h
  simp only [integral_sub_right_eq_self, hi, Finset.sum_const, nsmul_eq_mul] at h
  have hd : volume.real D = 2^n * volume.real A := by
    rw [measureReal_def, measureReal_def, Measure.addHaar_smul_of_nonneg volume
      (show (0:ℝ) ≤ 2 by norm_num) A, finrank_euclideanSpace_fin, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have ha : 0 < volume.real A := by
    apply ENNReal.toReal_pos _ body.1.measure_lt_top.ne
    intro hzero
    exact (isOpen_interior.measure_pos volume body.2.2).ne' (measure_mono_null interior_subset hzero)
  apply le_of_mul_le_mul_right _ ha
  calc
    _ ≤ (X.card : ℝ)*(2*volume.real S) := mul_le_mul_of_nonneg_left half (by positivity)
    _ = 2*((X.card : ℝ)*volume.real S) := by ring
    _ ≤ 2*(volume.real D*M) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by rw [hd, pow_succ]; ring


open scoped InnerProductSpace

/-- Upper covariance control, written with respect to unnormalized
Lebesgue measure. The center can be any point satisfying the estimate. -/
def SecondMoment (A : Set (Space n)) (c : Space n) : Prop :=
  ∀ v : Space n, (∫ x in A, ⟪v,x-c⟫_ℝ^2) ≤ 2*‖v‖^2 * volume.real A

theorem trace_bound {c : Space n} (body : Body A) (mom : SecondMoment A c) :
    (∫ x in A, ‖x-c‖^2) ≤ 2*n * volume.real A := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  have fi (i : Fin n) : IntegrableOn (fun x => ⟪e i,x-c⟫_ℝ^2) A :=
    ((continuous_const.inner (continuous_id.sub continuous_const)).pow 2).continuousOn.integrableOn_compact body.1
  simp_rw [← e.sum_sq_inner_right]
  rw [integral_finset_sum _ (fun i _ => fi i)]
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => mom (e i))).trans_eq ?_
  simp only [e.norm_eq_one, one_pow, mul_one, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

theorem half_volume {c : Space n} (hn : 0 < n) (body : Body A) (mom : SecondMoment A c) :
    volume.real A ≤ 2 * volume.real (A ∩ Metric.closedBall c (Real.sqrt (4*n))) := by
  let r := Real.sqrt (4*(n:ℝ))
  let S := Metric.closedBall c r
  have hs : MeasurableSet S := Metric.isClosed_closedBall.measurableSet
  have hi : IntegrableOn (fun x => ‖x-c‖^2) A :=
    ((continuous_id.sub continuous_const).norm.pow 2).continuousOn.integrableOn_compact body.1
  have hj : IntegrableOn (S.indicator (fun _ => 4*(n:ℝ))) A := by
    apply Integrable.integrableOn
    exact (integrable_indicator_iff hs).mpr (integrableOn_const (isCompact_closedBall c r).measure_lt_top.ne)
  have hh : (∫ _x in A, 4*(n:ℝ)) ≤
      ∫ x in A, ‖x-c‖^2 + S.indicator (fun _ => 4*(n:ℝ)) x := by
    apply setIntegral_mono_on (integrableOn_const body.1.measure_lt_top.ne)
      (hi.add hj) body.1.measurableSet
    intro x _
    simp only [Pi.add_apply]
    by_cases hx : x ∈ S
    · rw [Set.indicator_of_mem hx]
      exact le_add_of_nonneg_left (sq_nonneg _)
    · rw [Set.indicator_of_notMem hx, add_zero]
      have hlt : r < ‖x-c‖ := by
        simpa only [S, Metric.mem_closedBall, dist_eq_norm, not_le] using hx
      exact (Real.sq_sqrt (show (0 : ℝ) ≤ 4*n by positivity)).symm.trans_le
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) hlt.le 2)
  rw [setIntegral_const, integral_add hi hj, setIntegral_indicator hs, setIntegral_const,
    smul_eq_mul, smul_eq_mul] at hh
  change volume.real A ≤ 2 * volume.real (A ∩ S)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < n by positivity)
  linarith only [hh, trace_bound body mom]

/-- The last counting step of Lemma 3.2. The remaining geometric input
is the local ball count in the covariance coordinates. -/
theorem count {c : Space n} (hn : 0 < n) (body : Body A) (mom : SecondMoment A c)
    (points : ∀ p ∈ X, p ∈ A) (bound : Local X (Real.sqrt (4*n)) M) :
    (X.card : ℝ) ≤ 2^(n+1)*M :=
  global_bound body points (body.1.inter_right Metric.isClosed_closedBall)
    Set.inter_subset_left (half_volume hn body mom)
    (fun _ hy => Metric.mem_closedBall.mp hy.2) bound

end IPGeometry.LocalCount
