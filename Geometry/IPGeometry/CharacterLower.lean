import IPGeometry.ZeroCost
import IPGeometry.ValueBound

/-!
# A lower bound from one integral character

A nonzero linear functional taking integer values on the lattice has
a half-integer translate. Its trace-normalized rank-one form has large
cost at that translate. Averaging the squared triangle inequality on
the fixed torus bounds this cost by four times the mean, including
when the form is singular.
-/

open MeasureTheory Finset
open scoped Matrix
noncomputable section

namespace IPGeometry.Forms
open IPGeometry.TorusGrid

variable {m : ℕ} {Q : Mat m}

private theorem distanceSq_split (hm : 0 < m) (hq : Traced Q)
    (M : AddSubgroup (Vec m)) (x y : Vec m) :
    distanceSq M Q x ≤ 2 * distanceSq M Q (x+y) + 2 * distanceSq M Q y := by
  have ht := distanceSq_triangle hm hq M (x+y) (-y)
  rw [add_neg_cancel_right, distanceSq_neg hq] at ht
  have hs := pow_le_pow_left₀ (Real.sqrt_nonneg _) ht 2
  rw [Real.sq_sqrt (distanceSq_nonneg hq _ _)] at hs
  linarith only [hs,Real.sq_sqrt (distanceSq_nonneg hq M (x+y)),
    Real.sq_sqrt (distanceSq_nonneg hq M y),
    sq_nonneg (Real.sqrt (distanceSq M Q (x+y)) - Real.sqrt (distanceSq M Q y))]

/-- Fixed-torus pointwise bound for every positive semidefinite trace-one
form, with no lower eigenvalue constraint. -/
theorem distanceSq_le_four (e : Module.Basis (Fin m) ℝ (Vec m))
    (hm : 0 < m) (hq : Traced Q) (x : Vec m) :
    distanceSq (lattice e) Q x ≤ 4 * value e Q := by
  letI : MeasurableSpace (Vec m ⧸ lattice e) := borel _
  letI : BorelSpace (Vec m ⧸ lattice e) := ⟨rfl⟩
  let q := QuotientAddGroup.mk' (lattice e)
  let f := torusCost e Q
  have hc : Continuous f := torusCost_continuous e hm hq
  have h₁ : Integrable (fun z => f (q x + z)) (haar e) :=
    (hc.comp (continuous_const.add continuous_id)).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact
  have h₂ : Integrable f (haar e) := hc.integrable_of_hasCompactSupport
    (isClosed_tsupport _).isCompact
  have point (z : Vec m ⧸ lattice e) :
      distanceSq (lattice e) Q x ≤ 2*f (q x + z) + 2*f z := by
    obtain ⟨y,rfl⟩ := QuotientAddGroup.mk'_surjective (lattice e) z
    unfold f q
    rw [← map_add, torusCost_mk e hq, torusCost_mk e hq]
    exact distanceSq_split hm hq (lattice e) x y
  have h := integral_mono (integrable_const (μ := haar e) (distanceSq (lattice e) Q x))
    ((h₁.const_mul 2).add (h₂.const_mul 2)) point
  simp only [Pi.add_apply] at h
  rw [integral_const, measureReal_univ_eq_one, one_smul, integral_add (h₁.const_mul 2)
    (h₂.const_mul 2), integral_const_mul, integral_const_mul,
    integral_add_left_eq_self f (q x)] at h
  rw [value_eq_integral e (haar e) hm hq]
  unfold f at h
  linarith only [h]

def characterForm (x : Vec m) : Mat m := fun i j => x i * x j / energy x

theorem character_eval (x v : Vec m) :
    eval (characterForm x) v = (x ⬝ᵥ v)^2 / energy x := by
  rw [eval, dotProduct, sq, sum_mul]
  simp_rw [mul_sum, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by unfold characterForm; ring

theorem energy_pos {x : Vec m} (hx : x ≠ 0) : 0 < energy x := by
  have h : 0 ≤ energy x := sum_nonneg fun _ _ => sq_nonneg _
  refine lt_of_le_of_ne h ?_
  intro he
  apply hx
  funext i
  have hi : x i^2 ≤ energy x := single_le_sum (f := fun j => x j^2)
    (fun _ _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp (le_antisymm (hi.trans_eq he.symm) (sq_nonneg _))

theorem character_traced {x : Vec m} (hx : x ≠ 0) : Traced (characterForm x) := by
  have hp := energy_pos hx
  constructor
  · intro i j
    rw [characterForm,characterForm,mul_comm]
  · simp only [characterForm, ← sum_div, ← sq]
    exact div_self hp.ne'
  · intro v
    rw [character_eval]
    positivity

private theorem half_integer (z : ℤ) : (1/2:ℝ)^2 ≤ (1/2 - (z:ℝ))^2 := by
  rcases le_or_gt z 0 with hz | hz
  · have h : (z:ℝ) ≤ 0 := by exact_mod_cast hz
    nlinarith
  · have h : (1:ℝ) ≤ z := by exact_mod_cast (show 1 ≤ z by omega)
    nlinarith

theorem half_cost (M : AddSubgroup (Vec m)) {x : Vec m}
    (hx : x ≠ 0) (h : ∀ y ∈ M, ∃ z : ℤ, x ⬝ᵥ y = (z:ℝ)) :
    (1/2:ℝ)^2 / energy x ≤ distanceSq M (characterForm x) ((1/(2*energy x)) • x) := by
  have hp := energy_pos hx
  have he : x ⬝ᵥ ((1/(2*energy x)) • x) = 1/2 := by
    rw [dotProduct_smul, smul_eq_mul, show x ⬝ᵥ x = energy x by simp [dotProduct,energy,sq]]
    field_simp
  apply le_ciInf
  intro y
  obtain ⟨z,hz⟩ := h y.val y.property
  rw [character_eval, dotProduct_sub, he, hz]
  exact div_le_div_of_nonneg_right (half_integer z) hp.le

/-- A single nonzero dual vector bounds the lattice functional from
below, with the squared Euclidean length in the denominator. -/
theorem character_lower (e : Module.Basis (Fin m) ℝ (Vec m)) (hm : 0 < m)
    {x : Vec m} (hx : x ≠ 0)
    (h : ∀ y ∈ lattice e, ∃ z : ℤ, x ⬝ᵥ y = (z:ℝ)) :
    1/(16*energy x) ≤ fullValue e := by
  have ht := character_traced hx
  have he := (half_cost (lattice e) hx h).trans (distanceSq_le_four e hm ht _)
  have hp := energy_pos hx
  have heq : (1/2:ℝ)^2 / energy x = 4 * (1/(16*energy x)) := by field_simp; ring
  linarith only [heq, he, le_fullValue e hm ht]

end IPGeometry.Forms
