import IPGeometry.RangeSpan
import IPGeometry.QuotientValue

/-!
# Identifying the primal section of a projected dual lattice

The transpose of an orthonormal row map embeds the target isometrically
as the annihilator of the kernel. Under exact projection of the dual
lattice, the embedded primal is exactly the section of the source primal.
-/

noncomputable section
open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid
open scoped Matrix
open Finset

namespace IPGeometry.SectionMap

variable {m n : ℕ} (P : Vec m →ₗ[ℝ] Vec n)

def lift : Vec n →ₗ[ℝ] Vec m where
  toFun x i := ∑ j, P (Pi.single i 1) j * x j
  map_add' x y := by ext; simp [mul_add,sum_add_distrib]
  map_smul' t x := by
    ext i
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem adjoint (x : Vec n) (y : Vec m) : lift P x ⬝ᵥ y = x ⬝ᵥ P y := by
  have he : P y = ∑ i, y i • P (Pi.single i 1) := by
    simp_rw [← map_smul,← map_sum]
    congr 1
    ext
    simp [sum_apply,Pi.single_apply]
  rw [he,dotProduct_sum]
  apply sum_congr rfl
  intro i _
  rw [dotProduct_smul,smul_eq_mul]
  change (∑ j, P (Pi.single i 1) j * x j)*y i = _
  rw [← show P (Pi.single i 1) ⬝ᵥ x = ∑ j, P (Pi.single i 1) j * x j from rfl,
    dotProduct_comm,mul_comm]

theorem retract (h : OrthonormalRows P) (x : Vec n) : P (lift P x) = x := by
  funext i
  have he := adjoint P (Pi.single i 1) (lift P x)
  have hrow (j : Fin n) : lift P (Pi.single j 1) = fun k => P (Pi.single k 1) j := by
    ext
    simp [lift, Pi.single_apply]
  have hi (j : Fin n) : P (lift P (Pi.single i 1)) j = (Pi.single i 1 : Vec n) j := by
    have hij := adjoint P (Pi.single j 1) (lift P (Pi.single i 1))
    rw [dotProduct_comm, hrow j] at hij
    conv_lhs at hij => rw [hrow i]
    have hh := h i j
    change (fun k => P (Pi.single k 1) i) ⬝ᵥ (fun k => P (Pi.single k 1) j) = _ at hh
    rw [hh] at hij
    simpa [dotProduct, Pi.single_apply] using hij.symm
  rw [dotProduct_comm,adjoint,show P (lift P (Pi.single i 1)) = Pi.single i 1 from funext hi] at he
  simpa [dotProduct,Pi.single_apply] using he.symm

theorem isometry (h : OrthonormalRows P) (x y : Vec n) :
    lift P x ⬝ᵥ lift P y = x ⬝ᵥ y := by
  rw [adjoint,retract P h]

theorem range_lift (h : OrthonormalRows P) :
    LinearMap.range (lift P) = RangeSpan.annihilator (LinearMap.ker P : Set (Vec m)) := by
  have hl : LinearMap.range (lift P) ≤ RangeSpan.annihilator (LinearMap.ker P : Set (Vec m)) := by
    rintro _ ⟨x,rfl⟩ y hy
    rw [adjoint,show P y = 0 from hy,dotProduct_zero]
  refine le_antisymm hl ?_
  intro x hx
  have hz : x - lift P (P x) ∈ LinearMap.ker P := by
    rw [LinearMap.mem_ker,map_sub,retract P h,sub_self]
  have ho := hl (LinearMap.mem_range_self (lift P) (P x)) _ hz
  refine ⟨P x, Eq.symm (sub_eq_zero.mp (dotProduct_self_eq_zero.mp ?_))⟩
  rw [sub_dotProduct,hx _ hz,ho,sub_self]

end IPGeometry.SectionMap
