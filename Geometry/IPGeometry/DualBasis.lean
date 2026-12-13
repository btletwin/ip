import IPGeometry.DualMove
import IPGeometry.Inverse
import Mathlib.LinearAlgebra.Dual.Basis

/-!
# The lattice dual of an arbitrary real basis

Identify each coordinate functional with the vector of its values on
the standard basis. This gives integral characters exactly on the dual
lattice. For rational bases the entries agree with the computed inverse
coordinate table.
-/

open IPGeometry.Forms IPGeometry.RationalCost IPGeometry.TorusGrid
open scoped Matrix
noncomputable section

namespace IPGeometry.DualMove

variable {m : ℕ} {d e : Basis m}

theorem Dual.symm (h : Dual d e) : Dual e d := by
  intro i j
  rw [dotProduct_comm, h j i, Pi.single_comm]

def dualBasis (e : Basis m) : Basis m :=
  e.dualBasis.map (Pi.basisFun ℝ (Fin m)).dualBasis.equivFun

theorem dualBasis_entry (e : Basis m) (i j : Fin m) :
    dualBasis e i j = e.equivFun (Pi.single j 1) i := by
  rw [dualBasis, Module.Basis.map_apply, Module.Basis.dualBasis_equivFun,
    Pi.basisFun_apply, Module.Basis.dualBasis_apply, Module.Basis.equivFun_apply]

theorem dualBasis_dot (e : Basis m) (i : Fin m) (x : Vec m) :
    dualBasis e i ⬝ᵥ x = e.equivFun x i := by
  have hx : (∑ j, x j • (Pi.single j 1 : Vec m)) = x := by
    funext k
    rw [Finset.sum_apply, Fintype.sum_eq_single k]
    · simp
    · intro j hj
      simp [Pi.single_eq_of_ne (Ne.symm hj)]
  calc
    _ = e.equivFun (∑ j, x j • (Pi.single j 1 : Vec m)) i := by
      rw [dotProduct, map_sum, Finset.sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [dualBasis_entry, map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    _ = _ := by rw [hx]

theorem dualBasis_dual (e : Basis m) : Dual (dualBasis e) e := by
  intro i j
  rw [dualBasis_dot, Module.Basis.equivFun_self]
  simp [Pi.single_apply]

theorem Dual.eq_dualBasis (h : Dual d e) : d = dualBasis e := by
  apply DFunLike.ext
  intro i
  funext j
  rw [dualBasis_entry, ← dual_coordinates h, dotProduct_single_one]

@[simp] theorem dualBasis_involutive (e : Basis m) : dualBasis (dualBasis e) = e :=
  (dualBasis_dual e).symm.eq_dualBasis.symm

theorem mem_dualBasis_iff (e : Basis m) (x : Vec m) :
    x ∈ lattice (dualBasis e) ↔ ∀ y ∈ lattice e, ∃ z : ℤ, x ⬝ᵥ y = (z:ℝ) := by
  rw [dual_lattice (dualBasis_dual e).symm]
  constructor <;> intro h y hy <;> obtain ⟨z,hz⟩ := h y hy <;>
    exact ⟨z,(dotProduct_comm _ _).trans hz⟩

theorem dualBasis_cast {A : Entries m} (he : ∀ i j, e i j = (A i j : ℝ)) (i j : Fin m) :
    dualBasis e i j = (RationalCost.inverse A i j : ℝ) := by
  rw [dualBasis_entry, inverse_spec he]
  exact dotProduct_single_one (fun k => (RationalCost.inverse A i k:ℝ)) j

theorem dualBasis_rational (he : RationalBasis e) : RationalBasis (dualBasis e) := by
  obtain ⟨A,hA⟩ := he
  exact ⟨RationalCost.inverse A,dualBasis_cast hA⟩

end IPGeometry.DualMove
