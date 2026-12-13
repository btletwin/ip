import IPGeometry.DualBasis
import IPGeometry.ProjectedBasis

/-!
# Covolumes, dual bases and lattice covers

The basis vectors form the rows of the coordinate matrix. We compute
covolume using a half-open fundamental parallelepiped. A countable union
of the translated pieces of a covering set fills this parallelepiped,
which bounds its volume even when the translates overlap.
-/

open IPGeometry.Forms IPGeometry.TorusGrid MeasureTheory
open scoped Matrix Pointwise
noncomputable section

namespace IPGeometry.DualMove

variable {m : ℕ} (e : Basis m)

def detAbs : ℝ := |(Matrix.of fun i j => e i j).det|

theorem detAbs_eq_volume :
    detAbs e = volume.real (ZSpan.fundamentalDomain e) :=
  (ZSpan.volume_real_fundamentalDomain e).symm

theorem detAbs_mul_dual : detAbs e * detAbs (dualBasis e) = 1 := by
  have h : Matrix.of e * (Matrix.of (dualBasis e))ᵀ = 1 := by
    ext i j
    rw [Matrix.one_eq_pi_single]
    exact (dualBasis_dual e).symm i j
  change |(Matrix.of e).det| * |(Matrix.of (dualBasis e)).det| = 1
  rw [← abs_mul, ← Matrix.det_transpose (Matrix.of (dualBasis e)),
    ← Matrix.det_mul, h, Matrix.det_one, abs_one]

theorem detAbs_pos : 0 < detAbs e := by
  refine lt_of_le_of_ne (abs_nonneg _) ?_
  intro h
  have h1 := detAbs_mul_dual e
  rw [← show 0 = detAbs e from h, zero_mul] at h1
  exact zero_ne_one h1

theorem detAbs_le_volume {S : Set (Vec m)}
    (hc : ∀ x, ∃ y ∈ lattice e, x - y ∈ S) :
    ENNReal.ofReal (detAbs e) ≤ volume S := by
  letI : Countable (lattice e) := (Set.countable_range (vector e)).to_subtype
  have hf : IsAddFundamentalDomain (lattice e) (ZSpan.fundamentalDomain e) volume := by
    have he : lattice e = (Submodule.span ℤ (Set.range e)).toAddSubgroup :=
      congrArg Submodule.toAddSubgroup (lattice_span e)
    rw [he]
    exact ZSpan.isAddFundamentalDomain' e volume
  have hs : ZSpan.fundamentalDomain e ⊆
      ⋃ y : lattice e, (y +ᵥ S) ∩ ZSpan.fundamentalDomain e := by
    intro x hx
    obtain ⟨y, hy, hs⟩ := hc x
    refine Set.mem_iUnion.mpr ⟨⟨y, hy⟩, ⟨?_, hx⟩⟩
    refine ⟨x - y, hs, ?_⟩
    exact add_sub_cancel y x
  rw [hf.measure_eq_tsum S]
  change ENNReal.ofReal |(Matrix.of e).det| ≤ _
  rw [← ZSpan.volume_fundamentalDomain e]
  exact (measure_mono hs).trans (measure_iUnion_le _)

end IPGeometry.DualMove
