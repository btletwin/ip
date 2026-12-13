import IPGeometry.Forms
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Squared distance to a lattice in a variable quadratic form

The infimum makes sense even for singular forms. The basic comparison
and concavity arguments do not require uniqueness of nearest vectors.
-/

noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} {Q R : Mat m}

def distanceSq (M : AddSubgroup (Vec m)) (Q : Mat m) (x : Vec m) : ℝ :=
  ⨅ y : M, eval Q (x-y.val)

theorem distanceSq_le (h : Traced Q) (M : AddSubgroup (Vec m)) (x : Vec m) (y : M) :
    distanceSq M Q x ≤ eval Q (x-y.val) := by
  apply ciInf_le _ y
  exact ⟨0,by rintro _ ⟨z,rfl⟩; exact h.positive _⟩

theorem distanceSq_nonneg (h : Traced Q) (M : AddSubgroup (Vec m)) (x : Vec m) :
    0 ≤ distanceSq M Q x := le_ciInf fun _ => h.positive _

theorem distanceSq_compare (M : AddSubgroup (Vec m)) (x : Vec m)
    (hq : Traced Q) (_hr : Traced R) {a : ℝ} (ha : 0 < a)
    (h : ∀ v, eval Q v ≤ a * eval R v) :
    distanceSq M Q x ≤ a * distanceSq M R x := by
  rw [mul_comm, ← div_le_iff₀ ha]
  apply le_ciInf
  intro y
  rw [div_le_iff₀ ha, mul_comm]
  exact (distanceSq_le hq M x y).trans (h _)

theorem distanceSq_concave (M : AddSubgroup (Vec m)) (x : Vec m)
    (hq : Traced Q) (hr : Traced R) {b : ℝ} (hb : 0 ≤ b) (hb' : b ≤ 1) :
    (1-b)*distanceSq M Q x + b*distanceSq M R x ≤ distanceSq M (mix Q R b) x := by
  apply le_ciInf
  intro y
  rw [eval_mix]
  exact add_le_add (mul_le_mul_of_nonneg_left (distanceSq_le hq M x y) (sub_nonneg.mpr hb'))
    (mul_le_mul_of_nonneg_left (distanceSq_le hr M x y) hb)

theorem distanceSq_regularize (M : AddSubgroup (Vec m)) (x : Vec m)
    (hq : Traced Q) (hm : 0 < m) {d : ℕ} (hd : 0 < d) :
    (1-1/(d:ℝ))*distanceSq M Q x ≤ distanceSq M (mix Q (uniform m) (1/d)) x := by
  have dp : (0:ℝ) < d := by exact_mod_cast hd
  have hr : 1/(d:ℝ) ≤ 1 := (div_le_iff₀ dp).mpr (by rw [one_mul]; exact_mod_cast hd)
  exact (le_add_of_nonneg_right
    (mul_nonneg (by positivity : (0:ℝ) ≤ 1/d) (distanceSq_nonneg (trace_uniform hm) M x))).trans
      (distanceSq_concave M x hq (trace_uniform hm) (by positivity) hr)

end IPGeometry.Forms
