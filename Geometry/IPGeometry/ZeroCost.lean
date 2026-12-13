import IPGeometry.Singular
import IPGeometry.Attainment

/-!
# The periods of a semidefinite lattice cost

A zero-cost displacement preserves the cost at every point, including
when the infimum is not attained. This identifies exactly the lattice
enlargements that preserve a fixed form pointwise.
-/

noncomputable section
namespace IPGeometry.Forms

open IPGeometry.TorusGrid

variable {m : ℕ} {Q : Mat m} {M N : AddSubgroup (Vec m)}

theorem eval_smul (Q : Mat m) (t : ℝ) (x : Vec m) :
    eval Q (t • x) = t^2 * eval Q x := by
  simp only [eval,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem distanceSq_self (hq : Traced Q) (M : AddSubgroup (Vec m)) (x : Vec m) :
    distanceSq M Q x ≤ eval Q x := by
  simpa using distanceSq_le hq M x 0

theorem distanceSq_member (hq : Traced Q) {x : Vec m} (hx : x ∈ M) :
    distanceSq M Q x = 0 := by
  refine le_antisymm ((distanceSq_le hq M x ⟨x,hx⟩).trans ?_) (distanceSq_nonneg hq _ _)
  simp [eval]

theorem distanceSq_shift (hq : Traced Q) (x : Vec m) {z : Vec m} (hz : z ∈ M) :
    distanceSq M Q (x+z) = distanceSq M Q x := by
  have le (v w : Vec m) (hw : w ∈ M) :
      distanceSq M Q (v+w) ≤ distanceSq M Q v := by
    apply le_ciInf
    intro y
    have h := distanceSq_le hq M (v+w) ⟨y.val+w,M.add_mem y.property hw⟩
    simpa only [add_sub_add_right_eq_sub] using h
  exact le_antisymm (le x z hz) (by simpa using le (x+z) (-z) (M.neg_mem hz))

theorem distanceSq_neg (hq : Traced Q) (M : AddSubgroup (Vec m)) (x : Vec m) :
    distanceSq M Q (-x) = distanceSq M Q x := by
  have le (v : Vec m) : distanceSq M Q (-v) ≤ distanceSq M Q v := by
    apply le_ciInf
    intro y
    have h := distanceSq_le hq M (-v) (-y)
    change distanceSq M Q (-v) ≤ eval Q (-v - -y.val) at h
    rw [neg_sub_neg, ← neg_sub v y.val, ← neg_one_smul ℝ (v - y.val),
      eval_smul] at h
    simpa using h
  exact le_antisymm (le x) (by simpa using le (-x))

theorem distanceSq_triangle (hm : 0 < m) (hq : Traced Q)
    (M : AddSubgroup (Vec m)) (x y : Vec m) :
    √(distanceSq M Q (x+y)) ≤ √(distanceSq M Q x) + √(distanceSq M Q y) := by
  rw [add_comm (Real.sqrt _), ← sub_le_iff_le_add]
  rcases le_total (√(distanceSq M Q (x+y)) - √(distanceSq M Q x)) 0 with h | h
  · exact h.trans (Real.sqrt_nonneg _)
  apply Real.le_sqrt_of_sq_le
  apply le_ciInf
  intro z
  have ht := sqrt_distance_le M hm hq (x+y) (x+z.val)
  rw [distanceSq_shift hq x z.property, add_sub_add_left_eq_sub, add_comm (Real.sqrt _)] at ht
  exact (pow_le_pow_left₀ h (sub_le_iff_le_add.mpr ht) 2).trans_eq
    (Real.sq_sqrt (hq.positive _))

theorem period (hm : 0 < m) (hq : Traced Q) (x : Vec m)
    {z : Vec m} (hz : distanceSq M Q z = 0) :
    distanceSq M Q (x+z) = distanceSq M Q x := by
  have le (v w : Vec m) (hw : distanceSq M Q w = 0) :
      distanceSq M Q (v+w) ≤ distanceSq M Q v := by
    have ht := distanceSq_triangle hm hq M v w
    rw [hw,Real.sqrt_zero,add_zero] at ht
    exact (Real.sqrt_le_sqrt_iff (distanceSq_nonneg hq _ _)).mp ht
  exact le_antisymm (le _ _ hz) (by
    simpa using le (x+z) (-z) ((distanceSq_neg hq M z).trans hz))

/-- Exact criterion for passing from a lattice to an overgroup.
Only pointwise costs occur, without differentiability or a CVP oracle. -/
theorem enlargement_iff (hm : 0 < m) (hq : Traced Q) (h : M ≤ N) :
    (∀ x, distanceSq M Q x = distanceSq N Q x) ↔ ∀ z ∈ N, distanceSq M Q z = 0 := by
  constructor
  · intro he z hz
    rw [he, distanceSq_member hq hz]
  · intro he x
    refine le_antisymm (le_ciInf fun z => ?_) (le_ciInf fun y => ?_)
    · have hz := he (-z.val) (N.neg_mem z.property)
      exact (period hm hq x hz).symm.le.trans (distanceSq_self hq M (x-z.val))
    · exact distanceSq_le hq N x ⟨_,h y.property⟩

theorem null_period (hq : Traced Q) (M : AddSubgroup (Vec m)) {v : Vec m}
    (hv : eval Q v = 0) (t : ℝ) : distanceSq M Q (t • v) = 0 := by
  refine le_antisymm ((distanceSq_self hq M _).trans ?_) (distanceSq_nonneg hq _ _)
  simp [eval_smul,hv]

def periods (hm : 0 < m) (hq : Traced Q) (M : AddSubgroup (Vec m)) :
    AddSubgroup (Vec m) where
  carrier := {x | distanceSq M Q x = 0}
  zero_mem' := distanceSq_member hq M.zero_mem
  add_mem' := fun {x _} hx hy => (period hm hq x hy).trans hx
  neg_mem' := fun {x} hx => (distanceSq_neg hq M x).trans hx

theorem periods_closed (hm : 0 < m) (hq : Traced Q) (M : AddSubgroup (Vec m)) :
    IsClosed (periods hm hq M : Set (Vec m)) :=
  isClosed_eq (continuous_distanceSq _ hm hq) continuous_const

end IPGeometry.Forms
