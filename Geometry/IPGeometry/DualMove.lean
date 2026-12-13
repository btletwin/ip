import IPGeometry.RationalCost
import IP.LatticeSearch

/-!
# Rational dual bases for all index-two candidates

The primal coordinate change is the identity plus the outer product of
the pivot vector and the mask. Its inverse transpose changes just the
pivot column of the dual basis. Setting the pivot entry of the mask to
one makes the formulas total. Every admissible mask already has that entry.
-/

open IPGeometry.Forms IPGeometry.RationalCost
open IP.LatticeSearch (Move moves)
open scoped Matrix

namespace IPGeometry.DualMove

abbrev Basis (m : ℕ) := Module.Basis (Fin m) ℝ (Vec m)

variable {m : ℕ} (a : Move m)

/-- An admissible mask is unchanged by this operation. -/
def mask : IP.Point m := Function.update a.mask a.pivot 1

theorem pivot_one : mask a a.pivot = 1 := Function.update_self _ _ _

theorem mask_eq {a : Move m} (ha : a ∈ moves m) : mask a = a.mask :=
  Function.update_eq_self_iff.mpr (IP.LatticeSearch.move_valid ha).2.symm

/-- Compute rational columns directly, before casting to the ambient space. -/
def columns (A : Entries m) : Entries m :=
  Function.update A a.pivot (fun k =>
    A a.pivot k - (1/2 : ℚ) * ∑ i, (mask a i : ℚ)*A i k)

/-- Rational primal columns, using the same normalized pivot. -/
def primalUpdate (A : Entries m) (a : Move m) : Entries m :=
  fun i j => A i j + (mask a i : ℚ) * A a.pivot j

noncomputable section

private def shear (f : Vec m →ₗ[ℝ] ℝ) (w : Vec m) (hw : f w = 1) :
    Vec m ≃ₗ[ℝ] Vec m where
  toLinearMap := LinearMap.id + f.smulRight w
  invFun x := x - (f x / 2) • w
  left_inv x := by
    change x + f x • w - (f (x + f x • w) / 2) • w = x
    rw [map_add, map_smul, hw, smul_eq_mul, mul_one, add_self_div_two, add_sub_cancel_right]
  right_inv x := by
    change x - (f x / 2) • w + f (x - (f x / 2) • w) • w = x
    rw [map_sub, map_smul, hw, smul_eq_mul, mul_one, sub_half, sub_add_cancel]

variable (d e : Basis m)

/-- Pairing of the primal and dual columns is the identity matrix. -/
def Dual (d e : Basis m) : Prop :=
  ∀ i j, d i ⬝ᵥ e j = (Pi.single i 1 : Vec m) j

def primal (d : Basis m) (a : Move m) : Basis m :=
  d.map (shear (d.constr ℝ fun i => (mask a i : ℝ)) (d a.pivot)
    (by rw [Module.Basis.constr_basis, pivot_one, Int.cast_one]))

theorem primal_apply (i : Fin m) :
    primal d a i = d i + (mask a i : ℝ) • d a.pivot := by
  change d i + (d.constr ℝ fun j => (mask a j : ℝ)) (d i) • d a.pivot = _
  rw [Module.Basis.constr_basis]

theorem primal_valid {a : Move m} (ha : a ∈ moves m) (i : Fin m) :
    primal d a i = d i + (a.mask i : ℝ) • d a.pivot := by
  rw [primal_apply, mask_eq ha]

def direction (e : Basis m) (a : Move m) : Vec m := ∑ i, (mask a i : ℝ) • e i

private theorem direction_coord :
    (e.constr ℝ (Pi.single a.pivot 1 : Vec m)) (direction e a) = 1 := by
  rw [direction, map_sum, Fintype.sum_eq_single a.pivot]
  · rw [map_smul, Module.Basis.constr_basis, Pi.single_eq_same, pivot_one, Int.cast_one, one_smul]
  · intro i hi
    rw [map_smul, Module.Basis.constr_basis, Pi.single_eq_of_ne hi, smul_zero]

/-- A total basis family for the table of torus values. -/
def family (e : Basis m) (a : Move m) : Basis m :=
  e.map (shear (e.constr ℝ (Pi.single a.pivot 1 : Vec m)) (direction e a)
    (direction_coord a e)).symm

theorem family_apply (j : Fin m) :
    family e a j = e j - ((Pi.single a.pivot 1 : Vec m) j / 2) • direction e a := by
  change e j - ((e.constr ℝ (Pi.single a.pivot 1 : Vec m)) (e j) / 2) • direction e a = _
  rw [Module.Basis.constr_basis]

theorem family_pivot {a : Move m} (ha : a ∈ moves m) :
    family e a a.pivot = e a.pivot - (1/2 : ℝ) • ∑ i, (a.mask i : ℝ) • e i := by
  rw [family_apply, Pi.single_eq_same, direction, mask_eq ha]

theorem family_other {j : Fin m} (hj : j ≠ a.pivot) : family e a j = e j := by
  rw [family_apply, Pi.single_eq_of_ne hj, zero_div, zero_smul, sub_zero]

variable {d e}

theorem primalUpdate_cast {A : Entries m} (hd : ∀ i j, d i j = (A i j : ℝ))
    (a : Move m) (i j : Fin m) :
    primal d a i j = (primalUpdate A a i j : ℝ) := by
  rw [primal_apply]
  simp [primalUpdate, hd]

theorem primal_rational (hd : RationalBasis d) (a : Move m) :
    RationalBasis (primal d a) := by
  obtain ⟨A, hA⟩ := hd
  exact ⟨primalUpdate A a, primalUpdate_cast hA a⟩

theorem columns_cast {A : Entries m} (he : ∀ i j, e i j = (A i j : ℝ)) (j k : Fin m) :
    family e a j k = (columns a A j k : ℝ) := by
  rcases eq_or_ne j a.pivot with h|h
  · rw [h, family_apply, Pi.single_eq_same, columns, Function.update_self]
    simp [direction, Finset.sum_apply, he]
  · rw [family_other a e h, columns, Function.update_of_ne h, he]

theorem family_rational (he : RationalBasis e) (a : Move m) :
    RationalBasis (family e a) := by
  obtain ⟨A, hA⟩ := he
  exact ⟨columns a A, columns_cast a hA⟩

theorem pair_direction (h : Dual d e) (i : Fin m) :
    d i ⬝ᵥ direction e a = (mask a i : ℝ) := by
  rw [direction, dotProduct_sum, Fintype.sum_eq_single i]
  · rw [dotProduct_smul, h i i, Pi.single_eq_same, smul_eq_mul, mul_one]
  · intro j hj
    rw [dotProduct_smul, h i j, Pi.single_eq_of_ne hj, smul_zero]

theorem dual (h : Dual d e) (a : Move m) : Dual (primal d a) (family e a) := by
  intro i j
  rw [primal_apply, family_apply, add_dotProduct, smul_dotProduct, dotProduct_sub,
    dotProduct_sub, dotProduct_smul, dotProduct_smul, h i j, h a.pivot j,
    pair_direction a h i, pair_direction a h a.pivot, pivot_one, Int.cast_one]
  simp only [smul_eq_mul]
  ring

open IPGeometry.TorusGrid

/-- In primal lattice coordinates this map is exactly the integer
injection used by the parity-mask search. -/
theorem primal_embed (d : Basis m) {a : Move m} (ha : a ∈ moves m) (z : IP.Point m) :
    vector (primal d a) z = vector d (a.embed z) := by
  have hu : (∑ i, (IP.LatticeSearch.unit a.pivot i : ℝ) • d i) = d a.pivot := by
    rw [Fintype.sum_eq_single a.pivot]
    · simp [IP.LatticeSearch.unit]
    · intro i hi
      simp [IP.LatticeSearch.unit, hi]
  rw [vector_formula, vector_formula]
  simp only [primal_valid d ha, smul_add, Move.embed, Int.cast_add, Int.cast_mul, add_smul,
    Finset.sum_add_distrib]
  congr 1
  have hh : (∑ i, (z i : ℝ) * (a.mask i : ℝ)) = (IP.dot a.mask z : ℝ) := by
    rw [IP.LatticeSearch.dot_swap]
    simp [IP.dot, List.finRange, List.map_ofFn, List.sum_ofFn]
  simp_rw [← smul_smul, ← Finset.smul_sum, hu]
  rw [← hh, Finset.sum_smul]
  simp only [smul_smul]

theorem dual_coordinates (h : Dual d e) (x : Vec m) (i : Fin m) :
    d i ⬝ᵥ x = e.equivFun x i := by
  calc
    d i ⬝ᵥ x = d i ⬝ᵥ ∑ j, (e.equivFun x j) • e j := by
      rw [← e.equivFun_symm_apply, LinearEquiv.symm_apply_apply]
    _ = _ := by
      rw [dotProduct_sum, Fintype.sum_eq_single i]
      · rw [dotProduct_smul, h i i, Pi.single_eq_same, smul_eq_mul, mul_one]
      · intro j hj
        rw [dotProduct_smul, h i j, Pi.single_eq_of_ne hj, smul_zero]

/-- Membership in the generated dual lattice agrees with integrality
of the coordinate pairing against every primal lattice point. -/
theorem dual_lattice (h : Dual d e) (x : Vec m) :
    x ∈ lattice e ↔ ∀ y ∈ lattice d, ∃ z : ℤ, y ⬝ᵥ x = (z : ℝ) := by
  constructor
  · intro hx y hy
    obtain ⟨w, hw⟩ := AddMonoidHom.mem_range.mp (show x ∈ (vector e).range from hx)
    obtain ⟨u, rfl⟩ := (mem_lattice d).mp hy
    have hc : e.equivFun x = fun i => (w i : ℝ) := by
      rw [← hw]
      exact e.equivFun.apply_symm_apply _
    refine ⟨∑ i, u i * w i, ?_⟩
    simp [sum_dotProduct, dual_coordinates h, hc]
  · intro hx
    have hh (i : Fin m) : ∃ z : ℤ, e.equivFun x i = (z : ℝ) := by
      rw [← dual_coordinates h]
      exact hx (d i) ((mem_lattice d).mpr ⟨IP.LatticeSearch.unit i, by
        rw [Fintype.sum_eq_single i]
        · simp [IP.LatticeSearch.unit]
        · intro j hj
          simp [IP.LatticeSearch.unit, hj]⟩)
    choose z hz using hh
    apply (mem_lattice e).mpr
    refine ⟨z, ?_⟩
    simp_rw [← hz]
    rw [← e.equivFun_symm_apply, LinearEquiv.symm_apply_apply]

theorem family_lattice (h : Dual d e) (a : Move m) (x : Vec m) :
    x ∈ lattice (family e a) ↔
      ∀ y ∈ lattice (primal d a), ∃ z : ℤ, y ⬝ᵥ x = (z : ℝ) :=
  dual_lattice (dual h a) x

end
end IPGeometry.DualMove
