import IPGeometry.DensityLower
import IPGeometry.CellIsotropy
import IPGeometry.NormalizeCell
import IPGeometry.ScaleCover
import IPGeometry.SymmetricCover
import IPGeometry.StandardStable

/-!
# From a maximizing cell to the determinant upper bound

For a definite optimizer it suffices to cover by the integer translates
of one rescaled cell. We get a rank-dependent bound by rounding. The
stable covering statement implies a dimension-free version by testing
only the standard lattice and symmetric isotropic bodies.
-/

open MeasureTheory IPGeometry.Forms IPGeometry.DualMove IPGeometry.CoveringProblems
open IPGeometry.OptimizerRange
open scoped Real Pointwise Matrix
noncomputable section
namespace IPGeometry.Density

variable {m : ℕ} {Q : Mat m} {G : ℝ} (e : Basis m)

def normalized (Q : Mat m) : Set (Space m) :=
  (fun x : Vec m => WithLp.toLp 2 ((√(fullValue e))⁻¹ • x)) '' cell e Q

theorem normalized_symmetric (hq : Traced Q) :
    -(normalized e Q) = normalized e Q := by
  have step {x : Space m} (hx : x ∈ normalized e Q) : -x ∈ normalized e Q := by
    obtain ⟨y,hy,rfl⟩ := hx
    have hy' : -y ∈ cell e Q := by change y ∈ -(cell e Q); rwa [cell_symmetric e hq]
    exact ⟨-y,hy',by dsimp only; rw [smul_neg]; rfl⟩
  ext x
  change -x ∈ normalized e Q ↔ _
  exact ⟨fun hx => by simpa only [neg_neg] using step hx,step⟩

theorem normalized_isotropic (hm : 0 < m) (hq : Traced Q) (hp : Definite Q)
    (opt : value e Q = fullValue e) : Isotropic (normalized e Q) := by
  obtain ⟨d,hd,hr⟩ := regular_exists hm hq hp
  refine normalize_cell (Real.sqrt_pos.mpr (fullValue_pos e hm))
    (cell_compact e hm hd hr) (cell_convex e hq) (cell_interior e hm hd hr)
    (cell_centered e hq) ?_
  intro v
  rw [Real.sq_sqrt (fullValue_pos e hm).le]
  exact cell_isotropic e hm hq hp opt v

theorem of_cell_cover (hm : 0 < m) (hq : Traced Q) (hp : Definite Q)
    (hg : 0 < G) (h : standardLattice m + G • normalized e Q = Set.univ) :
    nd (dualBasis e) * √(fullValue e) ≤ G := by
  obtain ⟨d,hd,hr⟩ := regular_exists hm hq hp
  have hv := scale_cover (Real.sqrt_pos.mpr (fullValue_pos e hm)) hg
    (cell_compact e hm hd hr) h
  rw [cell_volume_real e (cell_fundamental e hm hd hr)] at hv
  apply le_of_pow_le_pow_left₀ hm.ne' hg.le
  rw [mul_pow, nd_pow _ hm, mul_comm]
  refine (mul_le_mul_of_nonneg_right hv (detAbs_pos _).le).trans_eq ?_
  rw [mul_assoc, detAbs_mul_dual, mul_one]

/-- No stable covering assumption. -/
theorem interior_bound (hm : 0 < m) (hi : Interior e) :
    nd (dualBasis e) * √(fullValue e) ≤ √(m:ℝ)/2 := by
  obtain ⟨Q,hq,opt,hp⟩ := hi
  exact of_cell_cover e hm hq hp (by positivity)
    ((normalized_isotropic e hm hq hp opt).rounding_cover hm (normalized_symmetric e hq))

/-- Only the standard-lattice case, restricted to centrally symmetric bodies. -/
def StandardBound (G : ℝ) : Prop :=
  ∀ n (D : Set (Space n)), Isotropic D → -D = D → standardLattice n + G • D = Set.univ

theorem standard_of_stable (h : Stable) : ∃ G : ℝ, 0 < G ∧ StandardBound G := by
  obtain ⟨g,hg,h⟩ := h
  exact ⟨g, by exact_mod_cast (show 0 < g from hg),
    fun n D hd _ => h n _ D (standard_stable n) hd⟩

theorem interior_of_standard (hm : 0 < m) (hi : Interior e) (hg : 0 < G)
    (cover : StandardBound G) : nd (dualBasis e) * √(fullValue e) ≤ G := by
  obtain ⟨Q,hq,opt,hp⟩ := hi
  exact of_cell_cover e hm hq hp hg
    (cover _ _ (normalized_isotropic e hm hq hp opt) (normalized_symmetric e hq))

end IPGeometry.Density
