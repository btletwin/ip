import IPGeometry.ZeroCost

/-!
# Removing a direction from a quadratic form

Minimizing Q(x+t v) over t removes the component along v. Blend the
result equally with Q, retaining at least half the original trace.
When every translation along v costs zero on the torus, this new form
has the same distance function with strictly smaller trace.
-/

open Finset
open scoped Matrix
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} {Q : Mat m}

def action (Q : Mat m) : Vec m →ₗ[ℝ] Vec m where
  toFun v j := ∑ i, Q i j * v i
  map_add' x y := by ext j; simp [mul_add,sum_add_distrib]
  map_smul' t x := by
    ext j
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem self_pair (Q : Mat m) (x : Vec m) : action Q x ⬝ᵥ x = eval Q x := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,dotProduct,sum_mul]
  exact sum_comm

theorem symmetric_pair (hq : Traced Q) (v x : Vec m) :
    action Q v ⬝ᵥ x = action Q x ⬝ᵥ v := by
  simp only [action,LinearMap.coe_mk,AddHom.coe_mk,dotProduct,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hq.symmetric i j]; ring

theorem eval_line (hq : Traced Q) (x v : Vec m) (t : ℝ) :
    eval Q (x+t • v) = eval Q x + 2*t*(action Q v ⬝ᵥ x) + t^2*eval Q v := by
  rw [← self_pair,map_add,map_smul,add_dotProduct,dotProduct_add,smul_dotProduct,
    dotProduct_add,dotProduct_smul,dotProduct_smul, self_pair,self_pair,
    symmetric_pair hq x v]
  simp only [smul_eq_mul]
  ring

theorem eval_zero_iff (hq : Traced Q) (v : Vec m) :
    eval Q v = 0 ↔ action Q v = 0 := by
  constructor
  · intro hv
    have hp (x : Vec m) : action Q v ⬝ᵥ x = 0 := by
      by_contra hn
      let t := -(eval Q x + 1) / (2*(action Q v ⬝ᵥ x))
      have he : 2*t*(action Q v ⬝ᵥ x) = -(eval Q x + 1) := by
        unfold t
        field_simp
      have h := hq.positive (x+t • v)
      rw [eval_line hq,he,hv] at h
      linarith
    funext i
    simpa [dotProduct,Pi.single_apply] using hp (Pi.single i 1)
  · intro hv
    rw [← self_pair,hv,zero_dotProduct]

def deflate (Q : Mat m) (v : Vec m) : Mat m :=
  fun i j => Q i j - (action Q v i * action Q v j)/(2*eval Q v)

theorem deflate_symm (hq : Traced Q) (v : Vec m) (i j : Fin m) :
    deflate Q v i j = deflate Q v j i := by
  rw [deflate,deflate,hq.symmetric i j,mul_comm (action Q v i)]

theorem eval_deflate (Q : Mat m) (v x : Vec m) :
    eval (deflate Q v) x = eval Q x - (action Q v ⬝ᵥ x)^2/(2*eval Q v) := by
  simp only [eval,deflate,sub_mul,sum_sub_distrib,dotProduct,sq,sum_mul,mul_sum,sum_div]
  congr 1
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem deflate_identity (hq : Traced Q) {v : Vec m} (hv : 0 < eval Q v) (x : Vec m) :
    ∃ t : ℝ, 2*eval (deflate Q v) x = eval Q x + eval Q (x+t • v) := by
  refine ⟨-(action Q v ⬝ᵥ x) / eval Q v,?_⟩
  rw [eval_deflate,eval_line hq]
  field_simp
  ring

theorem deflate_trace (hq : Traced Q) {v : Vec m} (hv : 0 < eval Q v) :
    0 < (∑ i, deflate Q v i i) ∧ (∑ i, deflate Q v i i) < 1 := by
  constructor
  · have h (i : Fin m) : Q i i ≤ 2*deflate Q v i i := by
      obtain ⟨t,he⟩ := deflate_identity hq hv (Pi.single i 1)
      have hl := (le_add_of_nonneg_right (hq.positive (Pi.single i 1 + t • v))
        (a := eval Q (Pi.single i 1))).trans_eq he.symm
      simpa [eval,Pi.single_apply] using hl
    have hh := sum_le_sum (s := univ) fun i _ => h i
    rw [hq.trace,← mul_sum] at hh
    linarith
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp (mt (eval_zero_iff hq v).mpr hv.ne')
    rw [← hq.trace]
    refine sum_lt_sum (fun j _ => sub_le_self _ (div_nonneg (mul_self_nonneg _) (by positivity)))
      ⟨i,mem_univ _,?_⟩
    change action Q v i ≠ 0 at hi
    exact sub_lt_self _ (div_pos (mul_self_pos.mpr hi) (by positivity))

end IPGeometry.Forms
