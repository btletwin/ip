import Mathlib.Analysis.Normed.Group.Quotient
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Haar and uniform grid averages for the torus value oracle

Appendix A.2 of *Integer Programming in Single-Exponential Time*.
Use the quotient seminorm, which is exactly distance to the subgroup.
Rather than select a measurable nearest point on all of the torus, take
the uniform finite grid and shift the entire grid by a Haar point. Each
shift admits a bijective pairing with the unshifted grid, while averaging
over the shifts gives the Haar integral exactly.
-/

noncomputable section
open MeasureTheory Real
namespace IPGeometry.TorusGrid

/-- The p-torsion in the torus, i.e. the grid (M/p)/M. -/
def grid (G : Type*) [AddCommGroup G] (p : ℕ) : AddSubgroup G :=
  (nsmulAddMonoidHom (α := G) p).ker

section Group

variable {G : Type*} [SeminormedAddCommGroup G]

/-- Supremum of the distance to the zero coset. -/
def radius (G : Type*) [SeminormedAddCommGroup G] := ⨆ z : G, ‖z‖

/-- Mean square norm on a shifted copy of H. -/
def shifted (H : AddSubgroup G) [Fintype H] (z : G) : ℝ :=
  (∑ x : H, ‖(x:G) + z‖^2) / Fintype.card H

theorem shifted_nonneg (H : AddSubgroup G) [Fintype H] (z : G) :
    0 ≤ shifted H z := by unfold shifted; positivity

/-- Uniformity of a translated grid, for an arbitrary real test. -/
theorem translate (H : AddSubgroup G) [Fintype H] (t : H) (g : G → ℝ) :
    (∑ x : H, g ((x:G) + (t:G))) = ∑ x : H, g (x:G) :=
  Equiv.sum_comp (Equiv.addRight t) (fun x : H => g (x:G))

theorem shifted_grid (H : AddSubgroup G) [Fintype H] (t : H) :
    shifted H (t:G) = shifted H 0 := by
  unfold shifted
  simp only [add_zero, translate H t (fun z => ‖z‖^2)]

private theorem rms_le {Ω : Type*} [Fintype Ω] [Nonempty Ω] (X Y : Ω → ℝ)
    {r : ℝ} (hr : 0 ≤ r) (h : ∀ i, 0 ≤ X i ∧ X i ≤ Y i + r) :
    √((∑ i, X i ^ 2) / (Fintype.card Ω : ℝ)) ≤
      √((∑ i, Y i ^ 2) / (Fintype.card Ω : ℝ)) + r := by
  let N := (Fintype.card Ω : ℝ)
  let y := √((∑ i, Y i ^ 2) / N)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hy : 0 ≤ y := sqrt_nonneg _
  have he : (∑ i, Y i ^ 2) = N * y^2 := by
    unfold y
    rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hN.ne']
  have hs : (∑ i, Y i) ≤ N*y := by
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Ω => (1:ℝ)) Y
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      he] at hh
    apply le_of_sq_le_sq _ (mul_nonneg hN.le hy)
    rw [mul_pow, sq N, mul_assoc]
    exact hh
  have ht := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    calc
      X i ^ 2 ≤ (Y i + r)^2 := pow_le_pow_left₀ (h i).1 (h i).2 2
      _ = Y i ^ 2 + (2*r)*Y i + r^2 := by ring
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he] at ht
  apply Real.sqrt_le_iff.mpr
  refine ⟨add_nonneg hy hr, (div_le_iff₀ hN).mpr ?_⟩
  change (∑ i, X i ^ 2) ≤ (y + r)^2 * N
  change (∑ i, X i ^ 2) ≤ N * y^2 + (2*r)*(∑ i, Y i) + N*r^2 at ht
  linarith only [ht, mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 2*r)]

theorem shifted_rms (H : AddSubgroup G) [Fintype H] (z w : G) :
    |√(shifted H z) - √(shifted H w)| ≤ ‖z-w‖ := by
  have ht (x y : G) : √(shifted H x) ≤ √(shifted H y) + ‖x-y‖ := by
    apply rms_le (fun a : H => ‖(a:G)+x‖) (fun a : H => ‖(a:G)+y‖) (norm_nonneg _)
    refine fun a => ⟨norm_nonneg _, ?_⟩
    have h := (abs_le.mp (abs_norm_sub_norm_le ((a:G)+x) ((a:G)+y))).2
    rw [add_sub_add_left_eq_sub] at h
    linarith only [h]
  have hw := ht w z
  rw [norm_sub_rev] at hw
  rw [abs_le]
  constructor <;> linarith only [ht z w, hw]

variable [MeasurableSpace G]

def f (μ : Measure G) : ℝ := ∫ x, ‖x‖^2 ∂μ

theorem f_nonneg (μ : Measure G) : 0 ≤ f μ :=
  integral_nonneg fun _ => sq_nonneg _

variable [CompactSpace G] [BorelSpace G] (μ : Measure G)
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

omit [μ.IsAddLeftInvariant] in
private theorem integrable_cont {g : G → ℝ} (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- The pointwise sample bound follows by integrating the squared
triangle inequality against a uniform translate. -/
theorem sq_le_four (z : G) : ‖z‖^2 ≤ 4*f μ := by
  have h1 : Integrable (fun x : G => ‖z+x‖^2) μ :=
    integrable_cont μ ((continuous_const.add continuous_id).norm.pow 2)
  have h2 : Integrable (fun x : G => ‖x‖^2) μ :=
    integrable_cont μ (continuous_norm.pow 2)
  have hpoint (x : G) : ‖z‖^2 ≤ 2*‖z+x‖^2 + 2*‖x‖^2 := by
    have h := norm_sub_le (z+x) x
    rw [add_sub_cancel_right] at h
    linarith only [pow_le_pow_left₀ (norm_nonneg z) h 2, sq_nonneg (‖z+x‖ - ‖x‖)]
  have h := integral_mono (integrable_const (μ := μ) (‖z‖^2))
    ((h1.const_mul 2).add (h2.const_mul 2)) hpoint
  simp only [Pi.add_apply] at h
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_add (h1.const_mul 2)
    (h2.const_mul 2), integral_const_mul, integral_const_mul,
    integral_add_left_eq_self (fun x : G => ‖x‖^2) z] at h
  unfold f
  linarith only [h]

theorem norm_le_two (z : G) : ‖z‖ ≤ 2 * √(f μ) := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (f_nonneg μ)]
  linarith only [sq_le_four μ z]

theorem radius_le_two : radius G ≤ 2 * √(f μ) := ciSup_le (norm_le_two μ)

/-- Averaging the shifted sample mean over shifts gives exactly Haar
expectation. No regularity of a rounding map is needed. -/
theorem shifted_integral (H : AddSubgroup G) [Fintype H] :
    (∫ z, shifted H z ∂μ) = f μ := by
  have hi (x : H) (_ : x ∈ Finset.univ) : Integrable (fun z => ‖(x:G)+z‖^2) μ :=
    integrable_cont μ ((continuous_const.add continuous_id).norm.pow 2)
  unfold shifted
  rw [integral_div, integral_finset_sum _ hi]
  simp_rw [integral_add_left_eq_self (fun x : G => ‖x‖^2)]
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm,
    mul_div_cancel_right₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
  rfl


/-- Each shift can use a different nearest grid translation. Uniformity
comes from a permutation of H, so there is no measurable selection step. -/
theorem grid_rms (H : AddSubgroup G) [Fintype H] {r : ℝ} (hr : 0 ≤ r)
    (net : ∀ z : G, ∃ t : H, ‖z - (t:G)‖ ≤ r) :
    |√(shifted H 0) - √(f μ)| ≤ r := by
  have hcomp (z : G) : |√(shifted H z) - √(shifted H 0)| ≤ r := by
    obtain ⟨t, ht⟩ := net z
    have hh := (shifted_rms H z t).trans ht
    rwa [shifted_grid] at hh
  have hi : Integrable (shifted H) μ := by
    apply integrable_cont μ
    exact (continuous_finset_sum _ fun _ _ =>
      (continuous_const.add continuous_id).norm.pow 2).div_const _
  rw [abs_le]
  constructor
  · have upper (z : G) : shifted H z ≤ (√(shifted H 0) + r)^2 := by
      apply (Real.sqrt_le_iff.mp _).2
      linarith only [(abs_le.mp (hcomp z)).2]
    have hh := integral_mono hi (integrable_const _) upper
    rw [shifted_integral, integral_const, measureReal_univ_eq_one, one_smul] at hh
    have h := Real.sqrt_le_iff.mpr ⟨add_nonneg (sqrt_nonneg _) hr, hh⟩
    linarith only [h]
  · have hpos := sqrt_nonneg (f μ)
    rcases le_total (√(shifted H 0)) r with h | h
    · linarith only [hpos,h]
    have lower (z : G) : (√(shifted H 0) - r)^2 ≤ shifted H z := by
      have hle : √(shifted H 0) - r ≤ √(shifted H z) := by
        linarith only [(abs_le.mp (hcomp z)).1]
      exact (pow_le_pow_left₀ (sub_nonneg.mpr h) hle 2).trans_eq
        (Real.sq_sqrt (shifted_nonneg _ _))
    have hh := integral_mono (integrable_const _) hi lower
    rw [shifted_integral, integral_const, measureReal_univ_eq_one, one_smul] at hh
    linarith only [Real.le_sqrt_of_sq_le hh]

end Group

section Quotient

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {M : AddSubgroup E} {p : ℕ}

/-- Small representatives of p·z, after division by p, differ from z by
a grid point. The finite minimum removes the arbitrarily small slack. -/
theorem nearest [Fintype (grid (E ⧸ M) p)] (hp : 0 < p) (z : E ⧸ M) :
    ∃ t : grid (E ⧸ M) p, ‖z - (t : E ⧸ M)‖ ≤ ‖p • z‖ / (p:ℝ) := by
  have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  obtain ⟨t, _, hmin⟩ := Finset.exists_min_image Finset.univ
    (fun t : grid (E ⧸ M) p => ‖z - (t : E ⧸ M)‖) Finset.univ_nonempty
  refine ⟨t, (le_div_iff₀ hp').mpr ?_⟩
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨x, hx, hnorm⟩ := QuotientAddGroup.exists_norm_mk_lt (p • z) hε
  let w := QuotientAddGroup.mk' M ((p:ℝ)⁻¹ • x)
  have hw : p • w = p • z := by
    unfold w
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hp'.ne', one_smul]
    exact hx
  have hq : z - w ∈ grid (E ⧸ M) p := by
    change p • (z - w) = 0
    rw [nsmul_sub, hw, sub_self]
  have h := hmin ⟨_, hq⟩ (Finset.mem_univ _)
  change ‖z - (t:E ⧸ M)‖ ≤ ‖z - (z - w)‖ at h
  rw [sub_sub_cancel] at h
  have hw' : ‖w‖ ≤ ‖(p:ℝ)⁻¹ • x‖ := QuotientAddGroup.norm_mk_le_norm
  rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hp', inv_mul_eq_div] at hw'
  exact ((le_div_iff₀ hp').mp (h.trans hw')).trans hnorm.le

variable [CompactSpace (E ⧸ M)] [MeasurableSpace (E ⧸ M)] [BorelSpace (E ⧸ M)]
    (μ : Measure (E ⧸ M)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    [Fintype (grid (E ⧸ M) p)]

/-- The relative root-mean-square error in Appendix A.2. -/
theorem rms (hp : 0 < p) :
    |√(shifted (grid (E ⧸ M) p) 0) - √(f μ)| ≤ 2 * √(f μ) / (p:ℝ) := by
  apply grid_rms μ _ (by positivity)
  intro z
  obtain ⟨q, hq⟩ := nearest hp z
  exact ⟨q, hq.trans (div_le_div_of_nonneg_right (norm_le_two μ _) (Nat.cast_nonneg _))⟩

/-- Grid mean square with an explicit relative error. This also applies
when the Haar value vanishes. -/
theorem relative {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hp : 20/b ≤ (p:ℝ)) :
    |((∑ z : grid (E ⧸ M) p, ‖(z : E ⧸ M)‖^2) / Fintype.card (grid (E ⧸ M) p)) - f μ| ≤
      b * f μ := by
  have hpos : 0 < (p:ℝ) := lt_of_lt_of_le (by positivity) hp
  let x := √(shifted (grid (E ⧸ M) p) 0)
  let y := √(f μ)
  have hy : 0 ≤ y := sqrt_nonneg _
  have hx : 0 ≤ x := sqrt_nonneg _
  have hxy : |x-y| ≤ b*y/10 := by
    refine (rms μ (Nat.cast_pos.mp hpos)).trans ((div_le_iff₀ hpos).mpr ?_)
    change 2*y ≤ b*y/10 * (p:ℝ)
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hb).mp hp) hy]
  have hsum : x+y ≤ 3*y := by
    linarith only [(abs_le.mp hxy).2, mul_le_mul_of_nonneg_right hb' hy, hy]
  have hy' : y^2 = f μ := Real.sq_sqrt (f_nonneg μ)
  have hx' : x^2 =
      (∑ z : grid (E ⧸ M) p, ‖(z : E ⧸ M)‖^2) / Fintype.card (grid (E ⧸ M) p) := by
    unfold x
    rw [Real.sq_sqrt (shifted_nonneg _ _)]
    simp [shifted]
  rw [← hx', ← hy', sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg hx hy), mul_comm (x+y)]
  exact (mul_le_mul hxy hsum (add_nonneg hx hy) (by positivity)).trans
    (by linarith only [mul_nonneg hb.le (sq_nonneg y)])

end Quotient


end IPGeometry.TorusGrid
