import IPGeometry.SectionVolume
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Primal covolume along index-two moves

The dual update corresponds to adding a multiple of the pivot to each
primal basis vector. Its coordinate matrix is a rank-one perturbation
of the identity. The determinant lemma gives a factor of two, and the
integer embedding describes the inclusion of the resulting lattice.
-/

open IPGeometry.Forms IPGeometry.TorusGrid
open IP.LatticeSearch (Move moves move_valid)
open scoped Matrix
noncomputable section
namespace IPGeometry.DualMove

variable {m : ℕ} (e : Basis m) (a : Move m)

theorem dualBasis_family : dualBasis (family e a) = primal (dualBasis e) a :=
  (dual (dualBasis_dual e) a).eq_dualBasis.symm

theorem detAbs_primal (ha : a ∈ moves m) : detAbs (primal e a) = 2 * detAbs e := by
  let u : Vec m := fun i => (a.mask i : ℝ)
  let v : Vec m := Pi.single a.pivot 1
  have hdet : (1 + Matrix.vecMulVec u v).det = 2 := by
    rw [Matrix.vecMulVec_eq Unit, Matrix.det_one_add_replicateCol_mul_replicateRow]
    unfold u v
    rw [single_one_dotProduct, (move_valid ha).2, Int.cast_one, one_add_one_eq_two]
  have hmatrix : Matrix.of (primal e a) = (1 + Matrix.vecMulVec u v) * Matrix.of e := by
    rw [Matrix.add_mul, Matrix.one_mul, Matrix.vecMulVec_mul]
    unfold v
    rw [Matrix.single_one_vecMul]
    ext i j
    rw [Matrix.of_apply, primal_valid e ha]
    rfl
  change |(Matrix.of (primal e a)).det| = 2 * |(Matrix.of e).det|
  rw [hmatrix, Matrix.det_mul, hdet, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]

theorem primal_volume (ha : a ∈ moves m) :
    detAbs (dualBasis (family e a)) = 2 * detAbs (dualBasis e) := by
  rw [dualBasis_family, detAbs_primal _ _ ha]

theorem primal_inclusion (ha : a ∈ moves m) :
    lattice (dualBasis (family e a)) ≤ lattice (dualBasis e) := by
  rw [dualBasis_family]
  intro x hx
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp
    (show x ∈ (vector (primal (dualBasis e) a)).range from hx)
  exact AddMonoidHom.mem_range.mpr ⟨a.embed z, (primal_embed (dualBasis e) ha z).symm⟩

end IPGeometry.DualMove
