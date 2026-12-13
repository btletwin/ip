import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The transverse integral in nested-projections (4.1)

The variable in these integrals is the transverse coordinate of the
reference fiber. Under midpoint interpolation this coordinate is halved
in each of its r dimensions, accounting for the Jacobian 2⁻ʳ.
-/

open MeasureTheory
namespace IPGeometry.NestedCuts

/-- For one tested affine section of volume G, f and h are the volumes
of parallel sections of the reference and midpoint fibers. Their measure
includes transverse lattice normalization. The last field is the local
Brunn–Minkowski lower bound after taking the geometric mean. -/
structure TransverseSlices (G ref mid : ℝ) where
  rank : ℕ
  measure : Measure (Fin rank → ℝ)
  f : (Fin rank → ℝ) → ℝ
  h : (Fin rank → ℝ) → ℝ
  ref_integrable : Integrable f measure
  mid_integrable : Integrable h measure
  ref_total : (∫ z, f z ∂measure) = ref
  mid_total : (∫ z, h z ∂measure) ≤ (2:ℝ)^rank * mid
  nonneg : 0 ≤ G
  ref_nonneg : ∀ᵐ z ∂measure, 0 ≤ f z
  mid_nonneg : ∀ᵐ z ∂measure, 0 ≤ h z
  ref_cap : ∀ᵐ z ∂measure, (4:ℝ)^rank * f z ≤ ref
  midpoint_section : ∀ᵐ z ∂measure, G * f z ≤ (h z)^2

theorem TransverseSlices.bound {G ref mid : ℝ} (D : TransverseSlices G ref mid)
    (hp : 0 < ref) : G ≤ mid^2 / ref := by
  let J := (2:ℝ)^D.rank
  have hJ : 0 < J := by dsimp [J]; positivity
  have hJ₂ : J^2 = (4:ℝ)^D.rank := by
    rw [show J^2 = (2^D.rank:ℝ)*(2^D.rank:ℝ) by ring, ← mul_pow]; norm_num
  have pointwise : ∀ᵐ z ∂D.measure, (J*Real.sqrt G)*D.f z ≤ Real.sqrt ref * D.h z := by
    filter_upwards [D.ref_nonneg,D.mid_nonneg,D.ref_cap,D.midpoint_section] with z hf hh hcap hl
    have left : J*Real.sqrt (D.f z) ≤ Real.sqrt ref := by
      apply Real.le_sqrt_of_sq_le
      rwa [mul_pow,hJ₂,Real.sq_sqrt hf]
    have right : Real.sqrt G * Real.sqrt (D.f z) ≤ D.h z := by
      rw [← Real.sqrt_mul D.nonneg]
      exact (Real.sqrt_le_iff).mpr ⟨hh,hl⟩
    calc
      (J*Real.sqrt G)*D.f z = (J*Real.sqrt (D.f z))*(Real.sqrt G*Real.sqrt (D.f z)) := by
        calc
          _ = (J*Real.sqrt G)*(Real.sqrt (D.f z))^2 := by rw [Real.sq_sqrt hf]
          _ = _ := by ring
      _ ≤ _ := mul_le_mul left right (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
        (Real.sqrt_nonneg _)
  have h := integral_mono_ae (D.ref_integrable.const_mul _) (D.mid_integrable.const_mul _) pointwise
  rw [integral_const_mul,integral_const_mul,D.ref_total] at h
  have h' := h.trans (mul_le_mul_of_nonneg_left D.mid_total (Real.sqrt_nonneg _))
  have h₁ : Real.sqrt G * ref ≤ Real.sqrt ref * mid := by
    apply (mul_le_mul_iff_right₀ hJ).mp
    linarith only [h']
  have hf := Real.sqrt_pos.mpr hp
  have h₂ : Real.sqrt G * Real.sqrt ref ≤ mid := by
    apply (mul_le_mul_iff_left₀ hf).mp
    nlinarith only [h₁,
      show Real.sqrt G * (Real.sqrt ref)^2 = Real.sqrt G * ref by rw [Real.sq_sqrt hp.le]]
  have h₃ := pow_le_pow_left₀ (mul_nonneg (Real.sqrt_nonneg _) hf.le) h₂ 2
  rw [mul_pow,Real.sq_sqrt D.nonneg,Real.sq_sqrt hp.le] at h₃
  exact (le_div_iff₀ hp).mpr h₃

end IPGeometry.NestedCuts
