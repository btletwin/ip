import IPGeometry.Deflation

/-!
# Every line of periods of an optimal cost is a null line

Normalize the form obtained from deflation and compare its grid
averages to those of the optimizer. The strict trace loss is impossible
because the optimum is positive. This argument also works at singular
forms, without differentiating a Voronoi integral.
-/

open Filter Topology Finset
open IPGeometry.Sampling IPGeometry.TorusGrid

noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m)) {Q R : Mat m}

theorem fullValue_pos (hm : 0 < m) : 0 < fullValue e :=
  (regular_positive e hm (by decide : 0 < 1) (uniform_regular hm (by decide))).trans_le
    (le_fullValue e hm (trace_uniform hm))

theorem value_cost_bound (hm : 0 < m) (hq : Traced Q) (hr : Traced R)
    {s : ℝ} (hp : 0 < s)
    (hc : ∀ x, distanceSq (lattice e) Q x ≤ s * eval R x) :
    value e Q ≤ s * value e R := by
  have bound (x : Vec m) : distanceSq (lattice e) Q x ≤ s*distanceSq (lattice e) R x := by
    rw [← div_le_iff₀' hp]
    apply le_ciInf
    intro y
    apply (div_le_iff₀' hp).mpr
    have hh := hc (x-y.val)
    rw [sub_eq_add_neg, distanceSq_shift hq x ((lattice e).neg_mem y.property)] at hh
    exact hh
  apply le_of_tendsto_of_tendsto (mean_tendsto e hm hq) ((mean_tendsto e hm hr).const_mul s)
  exact Eventually.of_forall fun p => by
    change mean (observation e p Q) ≤ s * mean (observation e p R)
    rw [mean,mean,← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right (sum_le_sum fun _ _ => bound _) (by positivity)

private theorem normalize (A : Mat m) (hs : ∀ i j, A i j = A j i)
    (ha : ∀ x, 0 ≤ eval A x) {s : ℝ} (ht : ∑ i, A i i = s) (hp : 0 < s) :
    ∃ R : Mat m, Traced R ∧ ∀ x, s * eval R x = eval A x := by
  let R : Mat m := fun i j => A i j / s
  have he (x : Vec m) : eval R x = eval A x / s := by
    simp only [eval,R,div_mul_eq_mul_div,sum_div]
  refine ⟨R,⟨fun i j => by simp only [R,hs i j],?_,?_⟩,?_⟩
  · simp only [R, ← sum_div,ht,div_self hp.ne']
  · intro x
    rw [he]
    exact div_nonneg (ha _) hp.le
  · intro x
    rw [he,mul_div_cancel₀ _ hp.ne']

/-- At an optimizer, the kernel equals the largest vector space in the
group of periods of the squared distance function. -/
theorem optimal_period_iff (hm : 0 < m) (hq : Traced Q) (opt : value e Q = fullValue e)
    (v : Vec m) :
    (∀ t : ℝ, distanceSq (lattice e) Q (t • v) = 0) ↔ action Q v = 0 := by
  rw [← eval_zero_iff hq]
  refine ⟨fun h => ?_, null_period hq _⟩
  by_contra hn
  have hv := lt_of_le_of_ne (hq.positive v) (Ne.symm hn)
  let s := ∑ i, deflate Q v i i
  obtain ⟨hs,hu⟩ := deflate_trace hq hv
  have le (x : Vec m) : distanceSq (lattice e) Q x ≤ eval (deflate Q v) x := by
    obtain ⟨t,ht⟩ := deflate_identity hq hv x
    have hb := distanceSq_self hq (lattice e) (x+t • v)
    rw [period hm hq x (h t)] at hb
    linarith only [ht,hb,distanceSq_self hq (lattice e) x]
  obtain ⟨R,hr,he⟩ := normalize (deflate Q v) (deflate_symm hq v)
    (fun x => (distanceSq_nonneg hq _ _).trans (le x)) rfl hs
  have hlow := value_cost_bound e hm hq hr hs fun x => (le x).trans_eq (he x).symm
  rw [opt] at hlow
  have hhigh : fullValue e ≤ s * fullValue e :=
    hlow.trans (mul_le_mul_of_nonneg_left (le_fullValue e hm hr) hs.le)
  exact (mul_lt_of_lt_one_left (fullValue_pos e hm) hu).not_ge hhigh

end IPGeometry.Forms
