import IPGeometry.BallVolume
import IPGeometry.SectionVolume
import IPGeometry.CharacterLower
import IPGeometry.SectionMap

/-!
# Lemma A.1, lower estimate by normalized determinant

The primal lattice is represented by its dual basis e. A sublattice of
any positive rank is expressed in orthonormal coordinates on its span.
The test uses the whole covering ball for the isotropic form and gives
an absolute constant without assuming that the infimum is attained.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid IPGeometry.SectionMap
open scoped Matrix
noncomputable section
namespace IPGeometry.Density

variable {m n : ℕ}

def nd (d : Basis m) : ℝ := (detAbs d) ^ ((m:ℝ)⁻¹)

/-- Normalized determinants of primal sublattices of every positive rank.
The map lift P preserves the ordinary Euclidean inner product. -/
def determinants (e : Basis m) : Set ℝ :=
  {r | ∃ (n : ℕ) (_ : 0 < n) (f : Basis n) (P : Vec m →ₗ[ℝ] Vec n),
    OrthonormalRows P ∧
    (∀ x ∈ lattice (dualBasis f), lift P x ∈ lattice (dualBasis e)) ∧
    r = nd (dualBasis f)}

def tau (e : Basis m) := sInf (determinants e)

theorem nd_pos (d : Basis m) : 0 < nd d :=
  Real.rpow_pos_of_pos (detAbs_pos d) _

theorem nd_pow (d : Basis m) (hm : 0 < m) : nd d ^ m = detAbs d :=
  Real.rpow_inv_natCast_pow (detAbs_pos d).le hm.ne'

theorem base_mem (e : Basis m) (hm : 0 < m) : nd (dualBasis e) ∈ determinants e := by
  refine ⟨m,hm,e,LinearMap.id,?_,?_,rfl⟩
  · intro i j
    by_cases hij : i = j <;> simp [Pi.single_apply, hij, eq_comm]
  · intro x hx
    have he : lift (LinearMap.id : Vec m →ₗ[ℝ] Vec m) x = x := by
      funext i
      simp [lift,Pi.single_apply]
    rwa [he]

theorem comparison (e : Basis m) (f : Basis n) (hm : 0 < m) (hn : 0 < n)
    (P : Vec m →ₗ[ℝ] Vec n) (hp : OrthonormalRows P)
    (h : ∀ x ∈ lattice (dualBasis f), lift P x ∈ lattice (dualBasis e)) :
    fullValue f ≤ fullValue e := by
  refine fullValue_mono_of_projection e f hm hn P hp ?_
  intro y hy
  change P y ∈ lattice f
  rw [← dualBasis_involutive f, mem_dualBasis_iff]
  intro x hx
  rw [dotProduct_comm,← adjoint]
  exact (mem_dualBasis_iff _ _).mp (h x hx) y hy

theorem covolume_bound (e : Basis m) (hm : 0 < m) :
    detAbs e ≤ (ballConstant * √(fullValue e))^m := by
  have hf := fullValue_pos e hm
  have hp := ballConstant_pos
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine le_trans (detAbs_le_volume e ?_) (ball_volume hf)
  intro x
  obtain ⟨y,hy⟩ := nearest_exists (lattice e) hm (by decide : 0 < 1) (lattice_closed e)
    (uniform_regular hm (by decide)) x
  refine ⟨y.val,y.property,?_⟩
  have h := (distanceSq_le_four e hm (trace_uniform hm) x).trans
    (mul_le_mul_of_nonneg_left (le_fullValue e hm (trace_uniform hm)) (by norm_num))
  rw [hy,eval_uniform,div_le_iff₀ (by positivity)] at h
  exact h.trans_eq (by ring)

theorem normalized_bound (e : Basis m) (hm : 0 < m) :
    1 ≤ ballConstant * √(fullValue e) * nd (dualBasis e) := by
  have hf := fullValue_pos e hm
  have hp := ballConstant_pos
  have hn := nd_pos (dualBasis e)
  apply le_of_pow_le_pow_left₀ hm.ne' (by positivity)
  rw [one_pow,mul_pow,nd_pow _ hm,← detAbs_mul_dual e]
  exact mul_le_mul_of_nonneg_right (covolume_bound e hm) (detAbs_pos _).le

theorem tau_bound (e : Basis m) (hm : 0 < m) :
    1 / (ballConstant * √(fullValue e)) ≤ tau e := by
  apply le_csInf (Set.nonempty_of_mem (base_mem e hm))
  rintro _ ⟨n,hn,f,P,hp,h,rfl⟩
  have hF := fullValue_pos e hm
  have hc := ballConstant_pos
  rw [div_le_iff₀' (by positivity)]
  exact (normalized_bound f hn).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.sqrt_le_sqrt (comparison e f hm hn P hp h)) hc.le) (nd_pos _).le)

theorem tau_pos (e : Basis m) (hm : 0 < m) : 0 < tau e :=
  lt_of_lt_of_le (one_div_pos.mpr (mul_pos ballConstant_pos
    (Real.sqrt_pos.mpr (fullValue_pos e hm)))) (tau_bound e hm)

theorem lower (e : Basis m) (hm : 0 < m) :
    (1 / ballConstant^2) / tau e ^ 2 ≤ fullValue e := by
  have ht := tau_pos e hm
  have hf := fullValue_pos e hm
  have hc := ballConstant_pos
  have h := (div_le_iff₀ (by positivity)).mp (tau_bound e hm)
  have hs := pow_le_pow_left₀ zero_le_one h 2
  rw [one_pow,mul_pow,mul_pow,Real.sq_sqrt hf.le] at hs
  rw [div_le_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  exact hs.trans_eq (by ring)

end IPGeometry.Density
