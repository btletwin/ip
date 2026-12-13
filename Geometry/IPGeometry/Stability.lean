import IPGeometry.OptimizerRange
import IPGeometry.CharacterLower

/-!
# First variation at a strict nearest point

A definite form has a uniform lower bound on the energy sphere. This confines
all competing lattice points to a finite box as the form varies along a
segment. At a strict nearest point, every candidate in that box retains its
ordering against zero for sufficiently small positive perturbations.
-/

open Finset Filter IPGeometry.TorusGrid IPGeometry.DualMove
open scoped Topology
noncomputable section

namespace IPGeometry.Forms

variable {m d : ℕ} {Q R : Mat m} {x : Vec m}

/-- A positive definite trace-one form belongs to some regularized domain. -/
theorem regular_exists (hm : 0 < m) (hq : Traced Q) (hp : OptimizerRange.Definite Q) :
    ∃ d : ℕ, 0 < d ∧ Regular d Q := by
  let K := {z : Vec m | energy z = 1}
  have hc : IsCompact K := by
    have he : Continuous (energy (m := m)) :=
      continuous_finset_sum _ fun i _ => (continuous_apply i).pow 2
    refine (isCompact_Icc (a := fun _ => (-1:ℝ)) (b := fun _ => 1)).of_isClosed_subset
      (isClosed_eq he continuous_const) ?_
    intro z hz
    have coord (i : Fin m) : |z i| ≤ 1 := by
      have hs : z i ^ 2 ≤ energy z := single_le_sum
        (f := fun j => z j ^ 2) (fun _ _ => sq_nonneg _) (mem_univ i)
      rw [show energy z = 1 from hz] at hs
      simpa using Real.abs_le_sqrt hs
    exact ⟨fun i => (abs_le.mp (coord i)).1, fun i => (abs_le.mp (coord i)).2⟩
  have hne : K.Nonempty := by
    refine ⟨Pi.single (⟨0,hm⟩ : Fin m) 1, ?_⟩
    simp [K, energy, Pi.single_apply]
  have hf : Continuous (eval Q) :=
    continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  obtain ⟨v,hv,hmin⟩ := hc.exists_isMinOn hne hf.continuousOn
  have hvp := hp v (by intro h; simp [K, h, energy] at hv)
  obtain ⟨d, hlt⟩ := exists_nat_gt (1 / eval Q v)
  have hdp : (0:ℝ) < d := lt_trans (by positivity) hlt
  have hd : 0 < d := by exact_mod_cast hdp
  have hconst : 1 / ((d:ℝ)*m) ≤ eval Q v := by
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    rw [div_le_iff₀' (by positivity)]
    exact (div_lt_iff₀ hvp |>.mp hlt).le.trans
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hdp.le hm') hvp.le)
  refine ⟨d,hd,hq,fun z => ?_⟩
  rcases (show 0 ≤ energy z from sum_nonneg (fun _ _ => sq_nonneg _)).eq_or_lt with he|he
  · rw [← he,zero_div]
    exact hq.positive z
  let t := (Real.sqrt (energy z))⁻¹
  have ht : t^2 = (energy z)⁻¹ := by
    unfold t
    rw [inv_pow, Real.sq_sqrt he.le]
  have htK : t • z ∈ K := by
    change energy (t • z) = 1
    calc
      energy (t • z) = t^2 * energy z := by
        simp only [energy,Pi.smul_apply,smul_eq_mul,mul_pow,mul_sum]
      _ = 1 := by rw [ht,inv_mul_cancel₀ he.ne']
  have h := hconst.trans ((isMinOn_iff.mp hmin) _ htK)
  rw [eval_smul, ht, inv_mul_eq_div, le_div_iff₀ he, div_mul_eq_mul_div, one_mul] at h
  exact h

/-- Finite sublevel sets in the lattice, even for a target outside the cell. -/
theorem finite_competitors (e : Basis m) (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q)
    (x : Vec m) (c : ℝ) :
    {y : lattice e | eval Q (x-y.val) ≤ c}.Finite := by
  let r := Real.sqrt ((d:ℝ)*m * c)
  have hc : IsCompact {y : lattice e | y.val ∈ Set.Icc (fun i => x i - r) (fun i => x i + r)} :=
    (lattice_closed e).isClosedEmbedding_subtypeVal.isCompact_preimage
      (isCompact_Icc (a := fun i => x i - r) (b := fun i => x i + r))
  refine hc.finite_of_discrete.subset ?_
  intro y hy
  have hl := (div_le_iff₀' (by positivity : 0 < (d:ℝ)*m)).mp
    ((hq.lower (x-y.val)).trans hy)
  have coord (i : Fin m) : |x i - y.val i| ≤ r :=
    Real.abs_le_sqrt ((single_le_sum (f := fun j => (x-y.val) j ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ i)).trans hl)
  exact ⟨fun i => by linarith only [(abs_le.mp (coord i)).2],
    fun i => by linarith only [(abs_le.mp (coord i)).1]⟩

/-- Zero remains optimal for every sufficiently small positive perturbation. -/
theorem distanceSq_mix_eventually (e : Basis m) (hm : 0 < m) (hd : 0 < d)
    (hq : Regular d Q) (hr : Traced R)
    (hx : ∀ y ∈ lattice e, y ≠ 0 → eval Q x < eval Q (x-y)) :
    ∀ᶠ b : ℝ in 𝓝[>] 0, distanceSq (lattice e) (mix Q R b) x = eval (mix Q R b) x := by
  let c := 2*(eval Q x + eval R x + 1)
  let S := {y : lattice e | eval Q (x-y.val) ≤ c}
  have hS : S.Finite := finite_competitors e hm hd hq x c
  have hcomp : ∀ᶠ b : ℝ in 𝓝[>] 0, ∀ y ∈ S,
      eval (mix Q R b) x ≤ eval (mix Q R b) (x-y.val) := by
    rw [eventually_all_finite hS]
    intro y _
    rcases eq_or_ne y.val 0 with hy|hy
    · simp [hy]
    have hc (z : Vec m) : Continuous (fun b : ℝ => eval (mix Q R b) z) := by
      simp only [eval_mix]
      exact ((continuous_const.sub continuous_id).mul continuous_const).add
        (continuous_id.mul continuous_const)
    have h0 : eval (mix Q R 0) x < eval (mix Q R 0) (x-y.val) := by
      simpa [eval_mix] using hx y.val y.property hy
    have hlt : ∀ᶠ b : ℝ in 𝓝 0, eval (mix Q R b) x < eval (mix Q R b) (x-y.val) :=
      (isOpen_lt (hc x) (hc (x-y.val))).mem_nhds h0
    exact (hlt.filter_mono nhdsWithin_le_nhds).mono fun _ h => h.le
  have hsmall : ∀ᶠ b : ℝ in 𝓝[>] 0, b < 1/2 :=
    (eventually_lt_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hcomp, hsmall, eventually_mem_nhdsWithin] with b hcomp' hsmall' hb
  have hb₀ : 0 ≤ b := (show 0 < b from hb).le
  have hb₁ : b ≤ 1 := by linarith only [hsmall']
  refine le_antisymm (distanceSq_self (hq.toTraced.mix_traced hr hb₀ hb₁) _ _) (le_ciInf ?_)
  intro y
  rcases le_or_gt (eval Q (x-y.val)) c with hy|hy
  · exact hcomp' y hy
  rw [eval_mix, eval_mix]
  have hleft : (1-b)*eval Q x + b*eval R x ≤ eval Q x + eval R x :=
    add_le_add (mul_le_of_le_one_left (hq.positive x) (sub_le_self _ hb₀))
      (mul_le_of_le_one_left (hr.positive x) hb₁)
  have hright : (1/2)*eval Q (x-y.val) ≤
      (1-b)*eval Q (x-y.val) + b*eval R (x-y.val) :=
    (mul_le_mul_of_nonneg_right (by linarith only [hsmall'] : 1/2 ≤ 1-b)
      (hq.positive _)).trans (le_add_of_nonneg_right (mul_nonneg hb₀ (hr.positive _)))
  unfold c at hy
  exact hleft.trans ((by linarith only [hy] : eval Q x + eval R x ≤
    (1/2)*eval Q (x-y.val)).trans hright)

/-- A pointwise integrable majorant on a bounded cell. Ties are allowed. -/
theorem difference_quotient_bound (e : Basis m) (hq : Traced Q) (hr : Traced R)
    (hx : distanceSq (lattice e) Q x = eval Q x) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    |(distanceSq (lattice e) (mix Q R b) x - distanceSq (lattice e) Q x) / b| ≤
      eval Q x + eval R x := by
  have hl := distanceSq_concave (lattice e) x hq hr hb.le hu
  have hh := distanceSq_self (hq.mix_traced hr hb.le hu) (lattice e) x
  rw [eval_mix] at hh
  rw [hx] at hl ⊢
  rw [abs_le, le_div_iff₀ hb, div_le_iff₀ hb]
  constructor
  · linarith only [hl, mul_nonneg hb.le (hr.positive x),
      mul_nonneg hb.le (distanceSq_nonneg hr (lattice e) x)]
  · linarith only [hh, mul_nonneg hb.le (hq.positive x)]

/-- The one-sided derivative exists at every point with zero as its unique
closest lattice point. The difference quotient is eventually constant. -/
theorem difference_quotient_tendsto (e : Basis m) (hm : 0 < m) (hd : 0 < d)
    (hq : Regular d Q) (hr : Traced R)
    (hx : ∀ y ∈ lattice e, y ≠ 0 → eval Q x < eval Q (x-y)) :
    Tendsto (fun b : ℝ =>
      (distanceSq (lattice e) (mix Q R b) x - distanceSq (lattice e) Q x) / b)
      (𝓝[>] 0) (𝓝 (eval R x - eval Q x)) := by
  have he : distanceSq (lattice e) Q x = eval Q x := by
    refine le_antisymm (distanceSq_self hq.toTraced _ _) (le_ciInf ?_)
    intro y
    rcases eq_or_ne y.val 0 with hy|hy
    · simp [hy]
    exact (hx y.val y.property hy).le
  apply tendsto_const_nhds.congr'
  filter_upwards [distanceSq_mix_eventually e hm hd hq hr hx, eventually_mem_nhdsWithin]
    with b h hb
  have hne : b ≠ 0 := (show 0 < b from hb).ne'
  simp only [h, he, eval_mix]
  field_simp
  ring

end IPGeometry.Forms
