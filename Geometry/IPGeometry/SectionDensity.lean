import IPGeometry.CellVariation
import IPGeometry.DensityLower

/-!
# Normalized determinant of a maximizing lattice section

Appendix A.2 of *Integer Programming by Nested Projections* uses slicing
after identifying the covariance of a maximizing Voronoi cell. The only
geometric input to the following upper estimate is a volume bound for
centered symmetric convex bodies with scalar covariance.
-/

open MeasureTheory IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Matrix Pointwise
noncomputable section
namespace IPGeometry.Density

/-- The homogeneous form of the symmetric slicing inequality: for a
uniform body of covariance σ²I, its volume radius is at least σ/C. -/
def SlicingBound (C : ℝ) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ (S : Set (Vec n)) (σ : ℝ), 0 < σ →
    IsCompact S → Convex ℝ S → -S = S → 0 < volume.real S →
    (∀ v : Vec n, (∫ x in S, v ⬝ᵥ x) = 0) →
    (∀ v : Vec n, (∫ x in S, (v ⬝ᵥ x)^2) = volume.real S * σ^2 * energy v) →
    σ^n ≤ C^n * volume.real S

/-- The covariance and exact covolume of a definite optimizer's Voronoi cell
turn the body inequality into the needed primal root-determinant bound. -/
theorem definite_upper {n : ℕ} (f : Basis n) (hn : 0 < n) {C : ℝ}
    (hC : 0 < C) (slicing : SlicingBound C) {R : Mat n}
    (hr : Traced R) (hdef : OptimizerRange.Definite R) (opt : value f R = fullValue f) :
    nd (dualBasis f) ≤ C / √(fullValue f) := by
  obtain ⟨d,hd,hreg⟩ := regular_exists hn hr hdef
  have hF := fullValue_pos f hn
  have hv := cell_volume_real f (cell_fundamental f hn hd hreg)
  have hvol := slicing n hn (cell f R) _ (Real.sqrt_pos.mpr hF)
    (cell_compact f hn hd hreg) (cell_convex f hr) (cell_symmetric f hr)
    (hv.symm ▸ detAbs_pos f) (cell_first_moment f hr) (fun v => by
      rw [Real.sq_sqrt hF.le]; exact cell_second_moment f hn hd hreg opt v)
  rw [hv] at hvol
  have hm := mul_le_mul_of_nonneg_right hvol (detAbs_pos (dualBasis f)).le
  rw [mul_assoc, detAbs_mul_dual, mul_one, ← nd_pow (dualBasis f) hn, ← mul_pow] at hm
  have h := le_of_pow_le_pow_left₀ hn.ne' hC.le hm
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hF)).mpr (by rwa [mul_comm])

/-- A nonzero primitive section attains the same optimal value and has
root determinant within an absolute factor of the infimum over all ranks,
conditional on the supplied slicing bound. `Section.primal` gives equality
with the ambient lattice intersected with the optimizer range. -/
theorem near_minimizing_section {m : ℕ} (e : Basis m) (hm : 0 < m) {C : ℝ}
    (hC : 0 < C) (slicing : SlicingBound C) :
    ∃ (n : ℕ) (_ : 0 < n) (_ : n ≤ m) (f : Basis n) (P : Vec m →ₗ[ℝ] Vec n)
      (Q : Mat m) (R : Mat n), Traced Q ∧ value e Q = fullValue e ∧
      OptimizerRange.Section e Q f P R ∧ nd (dualBasis f) ≤ C * ballConstant * tau e := by
  obtain ⟨n,hn,hsize,f,P,Q,R,hq,opt,hs,_⟩ := OptimizerRange.exists_section e hm
  refine ⟨n,hn,hsize,f,P,Q,R,hq,opt,hs,?_⟩
  have hf := Real.sqrt_pos.mpr (fullValue_pos e hm)
  have h := definite_upper f hn hC slicing hs.traced hs.positive hs.optimal
  rw [hs.same_value] at h
  calc
    nd (dualBasis f) ≤ C / √(fullValue e) := h
    _ = C * ballConstant * (1 / (ballConstant * √(fullValue e))) := by
      field_simp [ballConstant_pos.ne', hf.ne']
    _ ≤ C * ballConstant * tau e :=
      mul_le_mul_of_nonneg_left (tau_bound e hm) (mul_nonneg hC.le ballConstant_pos.le)

end IPGeometry.Density
