import IPGeometry.TorusGrid
import Mathlib.LinearAlgebra.Basis.Defs

/-!
# A finite grid in basis coordinates

For an arbitrary real basis the grid in the torus has precisely p^m
elements. Its elements are represented without repetition by the m-tuples
of residue digits. The compactness proof uses the closed unit cube.
-/

noncomputable section
namespace IPGeometry.TorusGrid

open Set

variable {m p : ℕ} {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (e : Module.Basis (Fin m) ℝ E)

/-- Integral combinations in the basis e. -/
def vector : (Fin m → ℤ) →+ E where
  toFun z := e.equivFun.symm (fun i => (z i : ℝ))
  map_zero' := by simp
  map_add' x y := by
    rw [← map_add]
    congr 1
    funext i
    simp

theorem vector_formula (z : Fin m → ℤ) :
    vector e z = ∑ i, (z i : ℝ) • e i :=
  e.equivFun_symm_apply _

theorem vector_injective : Function.Injective (vector e) := by
  intro z w h
  have he : (fun i => (z i : ℝ)) = fun i => (w i : ℝ) := e.equivFun.symm.injective h
  exact funext fun i => Int.cast_injective (congrFun he i)

def lattice : AddSubgroup E := (vector e).range

theorem mem_lattice {x : E} : x ∈ lattice e ↔ ∃ z : Fin m → ℤ, ∑ i, (z i : ℝ) • e i = x := by
  simp only [lattice, AddMonoidHom.mem_range, vector_formula]

theorem torus_compact : CompactSpace (E ⧸ lattice e) := by
  let Q := QuotientAddGroup.mk' (lattice e)
  let cube := Icc (0 : Fin m → ℝ) 1
  let φ := fun y : Fin m → ℝ => Q (e.equivFun.symm y)
  have hc : Continuous (fun y : Fin m → ℝ => e.equivFun.symm y) := by
    simp_rw [e.equivFun_symm_apply]
    exact continuous_finset_sum _ fun i _ => (continuous_apply i).smul continuous_const
  have hφ : Continuous φ := QuotientAddGroup.continuous_mk.comp hc
  have hall : φ '' cube = univ := by
    apply eq_univ_of_forall
    intro z
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (lattice e) z
    let k := fun i => ⌊e.equivFun x i⌋
    let y := fun i => e.equivFun x i - (k i : ℝ)
    have hy : y ∈ cube := by
      refine ⟨fun i => sub_nonneg.mpr (Int.floor_le _), fun i => ?_⟩
      exact (sub_le_iff_le_add').mpr (Int.lt_floor_add_one _).le
    have hm : Q (vector e k) = 0 :=
      (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨k, rfl⟩)
    have he : e.equivFun.symm y = x - vector e k := by
      change e.equivFun.symm (e.equivFun x - (fun i => (k i : ℝ))) = _
      rw [map_sub, e.equivFun.symm_apply_apply]
      rfl
    refine ⟨y, hy, ?_⟩
    unfold φ
    rw [he, map_sub, hm, sub_zero]
  exact ⟨hall ▸ (show IsCompact cube from isCompact_Icc).image hφ⟩

private theorem unscale (hp : 0 < p) (x : E) :
    p • ((p:ℝ)⁻¹ • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    mul_inv_cancel₀ (Nat.cast_pos.mpr hp).ne', one_smul]

private theorem rescale (hp : 0 < p) (x : E) :
    (p:ℝ)⁻¹ • (p • x) = x := by
  rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    inv_mul_cancel₀ (Nat.cast_pos.mpr hp).ne', one_smul]

private def digits (c : Fin m → Fin p) : Fin m → ℤ :=
  fun i => ((c i).val : ℤ)

/-- The grid point encoded by a tuple of residues. -/
def residue (hp : 0 < p) (c : Fin m → Fin p) : grid (E ⧸ lattice e) p := by
  refine ⟨QuotientAddGroup.mk' (lattice e) ((p:ℝ)⁻¹ • vector e (digits c)), ?_⟩
  change p • QuotientAddGroup.mk' (lattice e) _ = 0
  rw [← map_nsmul, unscale hp]
  exact (QuotientAddGroup.eq_zero_iff _).mpr (AddMonoidHom.mem_range.mpr ⟨_, rfl⟩)

theorem residue_formula (hp : 0 < p) (c : Fin m → Fin p) :
    (residue e hp c : E ⧸ lattice e) =
      QuotientAddGroup.mk' (lattice e) ((p:ℝ)⁻¹ • ∑ i, ((c i).val : ℝ) • e i) := by
  change QuotientAddGroup.mk' _ ((p:ℝ)⁻¹ • vector e (digits c)) = _
  simp [vector_formula, digits]

theorem residue_injective (hp : 0 < p) : Function.Injective (residue e hp) := by
  intro c d he
  have hq := congrArg Subtype.val he
  have hm : (p:ℝ)⁻¹ • vector e (digits c) - (p:ℝ)⁻¹ • vector e (digits d) ∈ lattice e :=
    QuotientAddGroup.eq_iff_sub_mem.mp hq
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp hm
  have hd : digits c - digits d = p • z := by
    apply vector_injective e
    rw [map_sub, map_nsmul, hz, nsmul_sub, unscale hp, unscale hp]
  funext i
  have h : ((c i).val : ℤ) - ((d i).val : ℤ) = (p:ℤ)*z i := by
    simpa [digits, nsmul_eq_mul] using congrFun hd i
  have hl := (c i).isLt
  have hr := (d i).isLt
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (show (p:ℤ) ∣ ((c i).val : ℤ) - ((d i).val : ℤ) from ⟨z i, h⟩) (by omega)
  exact Fin.ext (by omega)

theorem residue_surjective (hp : 0 < p) : Function.Surjective (residue e hp) := by
  rintro ⟨z, hz⟩
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (lattice e) z
  change p • QuotientAddGroup.mk' (lattice e) x = 0 at hz
  rw [← map_nsmul] at hz
  have hm : p • x ∈ lattice e := (QuotientAddGroup.eq_zero_iff _).mp hz
  obtain ⟨a, ha⟩ := AddMonoidHom.mem_range.mp hm
  have hp' : 0 < (p:ℤ) := by exact_mod_cast hp
  let c : Fin m → Fin p := fun i =>
    ⟨(a i % p).toNat, by have := Int.emod_lt_of_pos (a i) hp'; omega⟩
  let d : Fin m → ℤ := fun i => a i / p
  have hd : a = digits c + p • d := by
    funext i
    simp only [digits, c, d, Pi.add_apply, nsmul_eq_mul,
      Int.toNat_of_nonneg (Int.emod_nonneg _ hp'.ne')]
    exact (Int.emod_add_mul_ediv _ _).symm
  have he : x - (p:ℝ)⁻¹ • vector e (digits c) = vector e d := by
    rw [hd, map_add, map_nsmul] at ha
    have hx := congrArg ((p:ℝ)⁻¹ • ·) ha
    dsimp only at hx
    rw [smul_add, rescale hp, rescale hp] at hx
    exact sub_eq_iff_eq_add.mpr ((hx.symm).trans (add_comm _ _))
  refine ⟨c, Subtype.ext ?_⟩
  symm
  exact QuotientAddGroup.eq_iff_sub_mem.mpr (AddMonoidHom.mem_range.mpr ⟨d, he.symm⟩)

def residueEquiv (hp : 0 < p) : (Fin m → Fin p) ≃ grid (E ⧸ lattice e) p :=
  Equiv.ofBijective (residue e hp) ⟨residue_injective e hp, residue_surjective e hp⟩

def residueFintype (hp : 0 < p) : Fintype (grid (E ⧸ lattice e) p) :=
  Fintype.ofEquiv _ (residueEquiv e hp)

theorem grid_card [Fintype (grid (E ⧸ lattice e) p)] (hp : 0 < p) :
    Fintype.card (grid (E ⧸ lattice e) p) = p^m := by
  rw [← Fintype.card_congr (residueEquiv e hp), Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]


/-- Sampling a uniform residue tuple and then forming the grid point has
exactly the same expectation as sampling the subgroup uniformly. -/
theorem residue_mean [Fintype (grid (E ⧸ lattice e) p)] (hp : 0 < p)
    (g : grid (E ⧸ lattice e) p → ℝ) :
    (∑ c : Fin m → Fin p, g (residue e hp c)) / Fintype.card (Fin m → Fin p) =
    (∑ z, g z) / Fintype.card (grid (E ⧸ lattice e) p) := by
  rw [Fintype.card_congr (residueEquiv e hp)]
  exact congrArg (· / (Fintype.card (grid (E ⧸ lattice e) p) : ℝ))
    (Equiv.sum_comp (residueEquiv e hp) g)

open MeasureTheory

/-- Appendix A.2 in the original basis coordinates. Each integrand is an
actual squared infimum distance to the integer span of e. -/
theorem relative_residues [MeasurableSpace (E ⧸ lattice e)] [BorelSpace (E ⧸ lattice e)]
    (μ : Measure (E ⧸ lattice e)) [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hp : 20/b ≤ (p:ℝ)) :
    |(∑ c : Fin m → Fin p,
      Metric.infDist ((p:ℝ)⁻¹ • ∑ i, ((c i).val : ℝ) • e i) (lattice e : Set E) ^ 2) /
      Fintype.card (Fin m → Fin p) - f μ| ≤ b * f μ := by
  have hp' : 0 < p := Nat.cast_pos.mp (lt_of_lt_of_le (by positivity) hp)
  letI := residueFintype e hp'
  letI := torus_compact e
  have h := relative (p := p) μ hb hb' hp
  rw [← residue_mean e hp' (fun z => ‖(z : E ⧸ lattice e)‖^2)] at h
  simp only [residue_formula, QuotientAddGroup.mk'_apply, QuotientAddGroup.norm_mk] at h
  exact h

end IPGeometry.TorusGrid
