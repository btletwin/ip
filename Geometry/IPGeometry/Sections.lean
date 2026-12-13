import IPGeometry.Averaging
import IPGeometry.GaussianTree

/-!
# Passing from total mass to the section potential

A normalized section can be represented by its finite measure on the
visible projection, including the reciprocal lattice covolume. The family
of tested sections may be infinite. We prove the stretch transition for
its supremum given the proper-section gap immediately before stretching.
-/

open MeasureTheory Real Set
open scoped Real

noncomputable section
namespace IPGeometry
open Scales Family GaussianTree

variable {Y E : Type*} [TopologicalSpace Y] [T2Space Y]
    [MeasurableSpace Y] [BorelSpace Y] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]

/-- Include the full measure in addition to all proper sections. -/
def potential (D : Y → Body E) (μ : Measure Y) (S : Set (Measure Y)) :=
  sSup (total D '' insert μ S)

omit [TopologicalSpace Y] [T2Space Y] [BorelSpace Y]
  [SecondCountableTopology E] in
theorem potential_eq {D : Y → Body E} {μ : Measure Y} {S : Set (Measure Y)}
    (h : ∀ ν ∈ S, total D ν ≤ total D μ) :
    potential D μ S = total D μ := by
  apply IsGreatest.csSup_eq
  constructor
  · exact ⟨μ, mem_insert _ _, rfl⟩
  · rintro _ ⟨ν,hn,rfl⟩
    rcases hn with rfl | hv
    · exact le_rfl
    · exact h ν hv

variable {D : Y → Body E} (hD : IsCompact (graph D))
    (μ : Measure Y) [IsFiniteMeasure μ] {v : E}
include hD

theorem total_expansion (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) :
    total D μ ≤ total (deform D v s) μ ∧ total (deform D v s) μ ≤ exp s * total D μ := by
  have hw := integrable_mass hD μ
  have he := integrable_mass (stretched_graph hD v s) μ
  refine ⟨integral_mono hw he (fun y => ((D y).expansion hv hs).1), ?_⟩
  rw [total, total, ← integral_const_mul]
  exact integral_mono he (hw.const_mul _) (fun y => ((D y).expansion hv hs).2)

variable [NeZero μ] {S : Set (Measure Y)}

theorem potential_price (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/10)
    (gap : ∀ ν ∈ S, IsFiniteMeasure ν ∧ 4 * total D ν ≤ total D μ) :
    |log (potential (deform D v s) μ S / potential D μ S) - s*M D μ v| ≤
      (10 + 8*π^2*exp π)*s^2 := by
  have hp := total_pos hD μ
  have hb : exp s ≤ 2 := by
    have h₁ : 1/2 ≤ exp (-s) := by linarith only [add_one_le_exp (-s), hu]
    have h₂ := mul_le_mul_of_nonneg_left h₁ (exp_pos s).le
    rw [← exp_add, add_neg_cancel, exp_zero] at h₂
    linarith only [h₂]
  have h₀ : potential D μ S = total D μ :=
    potential_eq fun ν hν => by linarith only [(gap ν hν).2, hp]
  have h₁ : potential (deform D v s) μ S = total (deform D v s) μ := by
    apply potential_eq
    intro ν hν
    obtain ⟨hi, hg⟩ := gap ν hν
    have hn : 0 ≤ total D ν := integral_nonneg fun y => (D y).pos.le
    apply (total_expansion hD ν hv hs).2.trans
    apply le_trans _ (total_expansion hD μ hv hs).1
    linarith only [mul_le_mul_of_nonneg_right hb hn, hg, hp]
  rw [h₀, h₁]
  exact finite_stretch hD μ hv hs hu

/-- The growth premise of a stretch is discharged by the Gaussian
integrals themselves. The determinant gain and proper-section gap
belong to the lattice part of the argument. -/
theorem stretch_transition {p : Parameters} {a b : State p} {i : ℕ} {r : Report}
    (hv : ‖v‖ = 1) (gap : ∀ ν ∈ S, IsFiniteMeasure ν ∧ 4 * total D ν ≤ total D μ)
    (nonempty : 1 ≤ potential D μ S) (scale : i < p.J)
    (hidden : a.hidden = b.hidden) (free : a.free = b.free)
    (mono : ∀ j < p.J, a.profile j ≤ b.profile j)
    (gain : a.profile i + step p.c p.J ≤ b.profile i)
    (low : M D μ v ≤ 2 * delta (i+1))
    (size : 2 + (10+8*π^2*exp π)*p.c ≤ p.C₂)
    (next : r.phi = potential (deform D v (step p.c p.J)) μ S)
    (child : Recurrence b r) :
    Recurrence a (Report.node (potential D μ S) r) := by
  have hb := step_bounds p.small p.small' p.J
  have hs := (mul_nonneg (div_nonneg p.small.le (by norm_num)) (delta_pos _).le).trans hb.1
  have hu : step p.c p.J ≤ 1/10 := by
    have he := delta_anti (show 1 ≤ p.J by omega)
    apply hb.2.trans
    apply (mul_le_of_le_one_left (delta_pos _).le p.small').trans
    exact he.trans (by norm_num [delta])
  refine Recurrence.of_derivative nonempty scale hidden free mono gain low (by positivity)
    size ?_ child
  rw [next]
  exact potential_price hD μ hv hs hu gap

end IPGeometry
