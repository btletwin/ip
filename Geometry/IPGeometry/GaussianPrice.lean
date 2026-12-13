import IPGeometry.GaussianMetric
import IPGeometry.Sections

/-!
# Section mass of the rounded Gaussian stretch

The integral comparison applies to the relative change of metric from
the exact stretch to its rounded realization. The Gram bounds imply a
Jacobian penalty of at most `exp (q²/2)`, independently of dimension.
-/

open MeasureTheory Real Set Metric
open scoped Real

noncomputable section
namespace IPGeometry.GaussianPrice

open Family GaussianTree Scales GaussianTest Forms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private theorem jacobian_le (T : E ≃ₗ[ℝ] E) {n : ℕ} (hn : 0 < n)
    (dim : Module.finrank ℝ E ≤ n) (q : ℝ)
    (upper : ∀ x, ‖T x‖^2 ≤ (1+q^2/n)*‖x‖^2) :
    |LinearMap.det (T : E →ₗ[ℝ] E)| ≤ exp (q^2/2) := by
  let c := exp (q^2/(2*n))
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : 0 < c := exp_pos _
  have he : 1+q^2/n ≤ c^2 := by
    rw [show c^2 = exp (q^2/n) by
      rw [sq, ← exp_add]
      congr 1
      ring]
    simpa only [add_comm] using add_one_le_exp (q^2/n)
  have incl : (T : E →ₗ[ℝ] E) '' closedBall 0 1 ⊆ closedBall 0 c := by
    rintro y ⟨x, hx, rfl⟩
    have hx' : ‖x‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hx
    have hsq := (upper x).trans (mul_le_mul_of_nonneg_right he (sq_nonneg _))
    rw [← mul_pow] at hsq
    apply mem_closedBall.mpr
    rw [dist_zero_right]
    exact (le_of_sq_le_sq hsq (mul_nonneg hc.le (norm_nonneg _))).trans
      (mul_le_of_le_one_right hc.le hx')
  have hvol := measureReal_mono (μ := (volume : Measure E)) incl measure_closedBall_lt_top.ne
  rw [Measure.addHaar_real_closedBall' volume 0 hc.le] at hvol
  have imageVol : volume.real ((T : E →ₗ[ℝ] E) '' closedBall 0 1) =
      |LinearMap.det (T : E →ₗ[ℝ] E)| * volume.real (closedBall (0 : E) 1) := by
    simp only [measureReal_def, Measure.addHaar_image_linearMap, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (abs_nonneg _)]
  rw [imageVol] at hvol
  have hb : 0 < volume.real (closedBall (0 : E) 1) := by
    apply ENNReal.toReal_pos
    · exact (measure_closedBall_pos volume 0 zero_lt_one).ne'
    · exact measure_closedBall_lt_top.ne
  apply (le_of_mul_le_mul_right hvol hb).trans
  rw [show c ^ Module.finrank ℝ E = exp ((Module.finrank ℝ E : ℝ) * (q^2/(2*n))) by
    rw [exp_nat_mul]]
  apply exp_le_exp.mpr
  have d : (Module.finrank ℝ E : ℝ) ≤ n := by exact_mod_cast dim
  calc
    _ ≤ (n : ℝ) * (q^2/(2*n)) :=
      mul_le_mul_of_nonneg_right d (by positivity)
    _ = _ := by field_simp

/-- A nonexpanding endomorphism cannot increase volume. -/
theorem jacobian_nonexpanding (T : E ≃ₗ[ℝ] E) (hT : ∀ x, ‖T x‖ ≤ ‖x‖) :
    |LinearMap.det (T : E →ₗ[ℝ] E)| ≤ 1 := by
  let n := Module.finrank ℝ E + 1
  have h := jacobian_le T (show 0 < n by dsimp [n]; omega)
    (show Module.finrank ℝ E ≤ n by dsimp [n]; omega) 0 (fun x => by
      simpa using pow_le_pow_left₀ (norm_nonneg _) (hT x) 2)
  simpa using h

def imageBody (T : E ≃ₗ[ℝ] E) (D : Body E) : Body E where
  carrier := T '' D.carrier
  compact := D.compact.image T.toContinuousLinearEquiv.continuous
  convex := D.convex.linear_image (T : E →ₗ[ℝ] E)
  inhabited := D.inhabited.image _

private theorem mass_image (T : E ≃ₗ[ℝ] E) (D : Body E) (lower : ∀ x, ‖x‖ ≤ ‖T x‖) :
    wills (imageBody T D).carrier ≤ |LinearMap.det (T : E →ₗ[ℝ] E)| * wills D.carrier := by
  let f := kernel (imageBody T D).carrier
  have point (z : E) : f (T z) ≤ kernel D.carrier z := by
    obtain ⟨_, ⟨x, hx, rfl⟩, hdist⟩ := (imageBody T D).compact.exists_infDist_eq_dist
      (imageBody T D).inhabited (T z)
    apply exp_le_exp.mpr
    apply mul_le_mul_of_nonpos_left _ (neg_nonpos.mpr pi_pos.le)
    apply pow_le_pow_left₀ Metric.infDist_nonneg _ 2
    rw [hdist, dist_eq_norm, ← map_sub]
    exact (Metric.infDist_le_dist_of_mem hx).trans ((dist_eq_norm z x).symm ▸ lower (z-x))
  let a := |LinearMap.det (T : E →ₗ[ℝ] E)|
  have hdet : LinearMap.det (T : E →ₗ[ℝ] E) ≠ 0 := LinearEquiv.coe_det T ▸ T.det.isUnit.ne_zero
  have ha : 0 < a := abs_pos.mpr hdet
  have hf : (∫ z, f z) = a * ∫ z, f (T z) := by
    have emb : MeasurableEmbedding (T : E →ₗ[ℝ] E) :=
      T.toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv.measurableEmbedding
    change (∫ z, f z) = a * ∫ z, f (((T : E →ₗ[ℝ] E)) z)
    rw [← emb.integral_map f]
    change _ = a * ∫ z, f z ∂Measure.map (T : E →ₗ[ℝ] E) volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv, smul_eq_mul,
      ← mul_assoc, mul_inv_cancel₀ ha.ne', one_mul]
  change (∫ z, f z) ≤ _
  rw [hf]
  exact mul_le_mul_of_nonneg_left (integral_mono_of_nonneg (Filter.Eventually.of_forall
    fun _ => (exp_pos _).le) D.int_kernel (Filter.Eventually.of_forall point)) ha.le

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y]
    [BorelSpace Y] [SecondCountableTopology E] {D : Y → Body E}
    (hD : IsCompact (graph D)) (μ : Measure Y) [IsFiniteMeasure μ] [NeZero μ]
    {S : Set (Measure Y)} {v : E}

include hD

/-- This bound is one-sided, as required for charging a recursive child.
It applies to the supremum over all lattice-normalized section measures. -/
theorem rounded_price (T : E ≃ₗ[ℝ] E) {n : ℕ} (hn : 0 < n)
    (dim : Module.finrank ℝ E ≤ n) (q : ℝ)
    (lower : ∀ x, ‖x‖ ≤ ‖T x‖) (upper : ∀ x, ‖T x‖^2 ≤ (1+q^2/n)*‖x‖^2)
    (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10)
    (gap : ∀ ν ∈ S, IsFiniteMeasure ν ∧ 4 * total D ν ≤ total D μ)
    (old : 0 < potential D μ S)
    (pos : 0 < potential (fun y => imageBody T (deform D v s y)) μ S) :
    log (potential (fun y => imageBody T (deform D v s y)) μ S / potential D μ S) ≤
      s * Family.M D μ v + (10+8*π^2*exp π)*s^2 + q^2/2 := by
  let F := deform D v s
  let R := fun y => imageBody T (F y)
  let J := exp (q^2/2)
  have hp := total_pos hD μ
  have finite (ν) (hν : ν ∈ insert μ S) : IsFiniteMeasure ν := by
    rcases hν with rfl | hν
    · infer_instance
    · exact (gap ν hν).1
  have bounded : BddAbove (total F '' insert μ S) := by
    refine ⟨exp s * total D μ, ?_⟩
    rintro _ ⟨ν, hν, rfl⟩
    letI := finite ν hν
    apply (total_expansion hD ν hv hs).2.trans
    apply mul_le_mul_of_nonneg_left _ (exp_pos s).le
    rcases hν with rfl | hν
    · exact le_rfl
    · linarith only [(gap ν hν).2, hp]
  have hF : 0 < potential F μ S :=
    hp.trans_le ((total_expansion hD μ hv hs).1.trans
      (le_csSup bounded ⟨μ, mem_insert _ _, rfl⟩))
  have round : potential R μ S ≤ J * potential F μ S := by
    apply csSup_le (show (total R '' insert μ S).Nonempty from ⟨_, μ, mem_insert _ _, rfl⟩)
    rintro _ ⟨ν, hν, rfl⟩
    letI := finite ν hν
    apply le_trans _ (mul_le_mul_of_nonneg_left (le_csSup bounded ⟨ν,hν,rfl⟩) (exp_pos _).le)
    rw [total, total, ← integral_const_mul]
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun y => (R y).pos.le)
      ((integrable_mass (stretched_graph hD v s) ν).const_mul J)
    apply Filter.Eventually.of_forall
    intro y
    exact (mass_image T (F y) lower).trans
      (mul_le_mul_of_nonneg_right (jacobian_le T hn dim q upper) (F y).pos.le)
  have hlog := log_le_log (div_pos pos old) (div_le_div_of_nonneg_right round old.le)
  rw [mul_div_assoc, log_mul (exp_pos _).ne' (div_pos hF old).ne', log_exp] at hlog
  have hideal := (abs_le.mp (potential_price hD μ hv hs hu gap)).2
  change log (potential R μ S / potential D μ S) ≤ _
  linarith only [hlog, hideal]

/-- A failed rational block test supplies the unit direction and its
slope. The rounded child then satisfies the actual Gaussian tree
recurrence. The section gap and dual-lattice profile changes are
separate geometric obligations of Lemma 4.2 and §3.2. -/
theorem stretch_transition {p : Parameters} {a b : State p} {i m : ℕ} {r : Report}
    {A G : PSD.Input m} (block : Vec m →ₗ[ℝ] E) (ha : PSD.symm A) (hg : PSD.symm G)
    (gram : ∀ x, eval (PSD.cast G) x = ‖block x‖^2) {d : ℚ}
    (dval : (d : ℝ) = delta (i+1))
    (error : ∀ x, |‖block x‖^2 * Family.M D μ (‖block x‖⁻¹ • block x) - eval (PSD.cast A) x| ≤
      (d : ℝ) / 8 * ‖block x‖^2)
    {w : Coordinates m} (hit : test A G d = some w)
    (T : E ≃ₗ[ℝ] E) (hn : 0 < p.n) (dim : Module.finrank ℝ E ≤ p.n)
    (lower : ∀ x, ‖x‖ ≤ ‖T x‖)
    (upper : ∀ x, ‖T x‖^2 ≤ (1+(p.c*delta p.J)^2/p.n)*‖x‖^2)
    (gap : ∀ ν ∈ S, IsFiniteMeasure ν ∧ 4 * total D ν ≤ total D μ)
    (nonempty : 1 ≤ potential D μ S) (scale : i < p.J)
    (hidden : a.hidden = b.hidden) (free : a.free = b.free)
    (mono : ∀ j < p.J, a.profile j ≤ b.profile j)
    (gain : a.profile i + step p.c p.J ≤ b.profile i)
    (size : 2 + (12+8*π^2*exp π)*p.c ≤ p.C₂)
    (next : let u := block (realVector w)
            r.phi = potential (fun y => imageBody T (deform D (‖u‖⁻¹ • u) (step p.c p.J) y)) μ S)
    (child : Recurrence b r) :
    Recurrence a (Report.node (potential D μ S) r) := by
  let q := p.c * delta p.J
  let s := step p.c p.J
  let u := block (realVector w)
  let v := ‖u‖⁻¹ • u
  have hd : (0 : ℚ) ≤ d := by exact_mod_cast (dval.symm ▸ (delta_pos (i+1)).le)
  have cert := unit_test_spec block (Family.M D μ) ha hg gram hd error
  rw [hit] at cert
  have hv : ‖v‖ = 1 := cert.1
  have hm : Family.M D μ v ≤ 2*delta (i+1) := dval ▸ cert.2.le
  have hq : 0 ≤ q := mul_nonneg p.small.le (delta_pos _).le
  have hb := step_bounds p.small p.small' p.J
  have hqs : q ≤ 2*s := by dsimp [q,s]; linarith only [hb.1]
  have hs : 0 ≤ s := by linarith only [hqs, hq]
  have hu : s ≤ 1/10 := by
    have he := delta_anti (show 1 ≤ p.J by omega)
    apply hb.2.trans
    apply (mul_le_of_le_one_left (delta_pos _).le p.small').trans
    exact he.trans (by norm_num [delta])
  have hnew : 0 < r.phi := zero_lt_one.trans_le child.one_le
  have hprice := rounded_price hD μ T hn dim q lower upper hv hs hu gap
    (zero_lt_one.trans_le nonempty) (next ▸ hnew)
  rw [← next] at hprice
  apply Recurrence.stretch nonempty scale hidden free (State.A_gain scale mono gain) _ child
  have hround : q^2 ≤ (2*s)^2 := pow_le_pow_left₀ hq hqs 2
  have hquadratic := quadratic_cost p.small p.small' (Nat.succ_le_of_lt scale)
    (show 0 ≤ 12+8*π^2*exp π by positivity)
  have hpaid := mul_le_mul_of_nonneg_right size (mul_nonneg hs (delta_pos (i+1)).le)
  have hslope := mul_le_mul_of_nonneg_left hm hs
  change log (r.phi / potential D μ S) ≤ p.C₂ * s * delta (i+1)
  change 2*s*delta (i+1) + _*s^2 ≤ _*s*delta (i+1) at hquadratic
  nlinarith only [hprice, hround, hquadratic, hpaid, hslope]

end IPGeometry.GaussianPrice
