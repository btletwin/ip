import IPGeometry.DualMove
import Mathlib.Tactic.Abel

/-!
# The two cosets of an enlarged dual lattice

Each mask adjoins one half of the corresponding lattice vector.
Conversely every nonzero lattice vector is a positive power of two
times a point of the nontrivial coset of some enumerated move.
-/

open IPGeometry.Forms IPGeometry.TorusGrid
open IP.LatticeSearch (Move moves)

namespace IPGeometry.DualMove

variable {m : ℕ} (e : Basis m) (a : Move m)

theorem vector_direction : vector e (mask a) = direction e a :=
  vector_formula e (mask a)

theorem twice_half : (2 : ℤ) • ((1/2 : ℝ) • direction e a) = direction e a := by
  rw [← Int.cast_smul_eq_zsmul ℝ, smul_smul]
  norm_num

/-- Only the pivot coefficient contributes to the difference of vectors. -/
theorem vector_family (z : IP.Point m) :
    vector (family e a) z = vector e z - z a.pivot • ((1/2 : ℝ) • direction e a) := by
  rw [vector_formula, vector_formula]
  simp_rw [family_apply, smul_sub]
  rw [Finset.sum_sub_distrib]
  congr 1
  rw [Fintype.sum_eq_single a.pivot]
  · rw [Pi.single_eq_same, Int.cast_smul_eq_zsmul]
  · intro i hi
    rw [Pi.single_eq_of_ne hi, zero_div, zero_smul, smul_zero]

theorem shift_mem : (1/2 : ℝ) • direction e a ∈ lattice (family e a) := by
  change _ ∈ (vector (family e a)).range
  refine AddMonoidHom.mem_range.mpr ⟨mask a, ?_⟩
  rw [vector_family, pivot_one, one_zsmul, vector_direction, sub_eq_iff_eq_add, ← add_smul]
  norm_num

theorem shift_not_mem : (1/2 : ℝ) • direction e a ∉ lattice e := by
  intro h
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp (show _ ∈ (vector e).range from h)
  have he : (2 : ℤ) • z = mask a := by
    apply vector_injective e
    rw [map_zsmul, hz, twice_half, vector_direction]
  have hp := congrFun he a.pivot
  rw [Pi.smul_apply, smul_eq_mul, pivot_one] at hp
  omega

theorem lattice_le : lattice e ≤ lattice (family e a) := by
  intro x hx
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp (show x ∈ (vector e).range from hx)
  have hz : vector (family e a) z ∈ lattice (family e a) :=
    AddMonoidHom.mem_range.mpr ⟨z, rfl⟩
  rw [vector_family] at hz
  exact (sub_add_cancel _ _ : vector e z - z a.pivot • ((1/2 : ℝ) • direction e a) +
    z a.pivot • ((1/2 : ℝ) • direction e a) = vector e z) ▸
    (lattice (family e a)).add_mem hz (zsmul_mem (shift_mem e a) _)

private theorem even_mem (k : ℤ) :
    (2*k : ℤ) • ((1/2 : ℝ) • direction e a) ∈ lattice e := by
  rw [mul_comm, mul_smul, twice_half, ← vector_direction]
  exact zsmul_mem (AddMonoidHom.mem_range.mpr ⟨mask a, rfl⟩ : vector e (mask a) ∈ lattice e) k

theorem family_cases {x : Vec m} (hx : x ∈ lattice (family e a)) :
    x ∈ lattice e ∨ ∃ y ∈ lattice e, x = (1/2 : ℝ) • direction e a + y := by
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp
    (show x ∈ (vector (family e a)).range from hx)
  have hz : vector e z ∈ lattice e := AddMonoidHom.mem_range.mpr ⟨z, rfl⟩
  rw [vector_family]
  rcases (show z a.pivot = 2*(z a.pivot/2) ∨ z a.pivot+1 = 2*(z a.pivot/2+1)
    by omega) with h|h
  · rw [h]
    exact Or.inl ((lattice e).sub_mem hz (even_mem e a _))
  · refine Or.inr ⟨vector e z - (z a.pivot+1) • ((1/2 : ℝ) • direction e a), ?_, ?_⟩
    · rw [h]
      exact (lattice e).sub_mem hz (even_mem e a _)
    · rw [add_smul, one_smul]
      abel

theorem family_iff {x : Vec m} :
    x ∈ lattice (family e a) ↔
      x ∈ lattice e ∨ ∃ y ∈ lattice e, x = (1/2 : ℝ) • direction e a + y := by
  refine ⟨family_cases e a, ?_⟩
  rintro (hx|⟨y, hy, rfl⟩)
  · exact lattice_le e a hx
  · exact (lattice (family e a)).add_mem (shift_mem e a) (lattice_le e a hy)

/-- Divide out common factors of two until the parity vector has a
nonzero coordinate. Euclidean remainder gives binary digits even for
negative coordinates. -/
private theorem peel (z : IP.Point m) (i : Fin m) (hi : z i ≠ 0) :
    ∃ (r : ℕ) (a : Move m), a ∈ moves m ∧
      ∃ w : IP.Point m, ∀ j, z j = (2 : ℤ)^r * (a.mask j + 2*w j) := by
  by_cases h : ∃ j, z j % 2 = 1
  · have hb : IP.LatticeSearch.Binary (fun j => z j % 2) := by intro j; simp only; omega
    obtain ⟨b, hm, he⟩ := IP.LatticeSearch.moves_complete hb h
    refine ⟨0, b, hm, fun j => z j / 2, ?_⟩
    intro j
    simp only [he, pow_zero, one_mul]
    omega
  · have ht (j : Fin m) : z j = 2*(z j/2) := by
      have hj : z j % 2 ≠ 1 := fun hj => h ⟨j, hj⟩
      omega
    have h' : z i / 2 ≠ 0 := by have := ht i; omega
    obtain ⟨r, b, hm, w, hw⟩ := peel (fun j => z j / 2) i h'
    refine ⟨r+1, b, hm, w, fun j => ?_⟩
    exact (ht j).trans (by rw [hw j, pow_succ', mul_assoc])
termination_by (z i).natAbs
decreasing_by
  have := ht i
  omega

theorem coefficient_decomposition (z : IP.Point m) (hz : z ≠ 0) :
    ∃ (r : ℕ) (a : Move m), a ∈ moves m ∧
      ∃ w : IP.Point m, ∀ i, z i = (2 : ℤ)^r * (a.mask i + 2*w i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  exact peel z i hi

theorem vector_identity {r : ℕ} {a : Move m} {z w : IP.Point m} (ha : a ∈ moves m)
    (h : ∀ i, z i = (2 : ℤ)^r * (a.mask i + 2*w i)) :
    vector e z = ((2 : ℝ)^r * 2) • ((1/2 : ℝ) • direction e a + vector e w) := by
  have he : z = ((2 : ℤ)^r) • (mask a + (2 : ℤ) • w) := by
    funext i
    rw [Pi.smul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, mask_eq ha]
    exact h i
  rw [he, map_zsmul, map_add, map_zsmul, vector_direction]
  calc
    _ = ((2 : ℤ)^r) • ((2 : ℤ) • ((1/2 : ℝ) • direction e a + vector e w)) := by
      rw [smul_add (2 : ℤ), twice_half]
    _ = _ := by
      rw [← mul_smul, ← Int.cast_smul_eq_zsmul ℝ, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]

theorem vector_decomposition (z : IP.Point m) (hz : z ≠ 0) :
    ∃ (r : ℕ) (a : Move m), a ∈ moves m ∧ ∃ w : IP.Point m,
      vector e z = ((2 : ℝ)^r * 2) • ((1/2 : ℝ) • direction e a + vector e w) := by
  obtain ⟨r, b, hm, w, hw⟩ := coefficient_decomposition z hz
  exact ⟨r, b, hm, w, vector_identity e hm hw⟩

theorem vector_decomposition_of_nonzero (z : IP.Point m) (hz : ∃ i, z i ≠ 0) :
    ∃ (r : ℕ) (a : Move m), a ∈ moves m ∧ ∃ w : IP.Point m,
      vector e z = ((2 : ℝ)^r * 2) • ((1/2 : ℝ) • direction e a + vector e w) := by
  obtain ⟨i, hi⟩ := hz
  exact vector_decomposition e z (fun h => hi (congrFun h i))

end IPGeometry.DualMove
