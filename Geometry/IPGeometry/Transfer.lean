import IP.Transfer
import Mathlib.Algebra.Group.Pointwise.Set.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Rank-one envelopes on real fibers

We interpret the rational half-spaces computed by `IP.Transfer` over the
reals. Elimination combines rows with nonnegative rational multipliers,
so the two supporting planes remain valid at every real point. The
recovered rational fiber attains the largest real difference interval.
-/

open MeasureTheory
open scoped Pointwise
open IP.Transfer
open IP.Rational (Coeff)
noncomputable section

namespace IPGeometry.Transfer

abbrev Vec (n : ℕ) := Fin n → ℝ

variable {n k : ℕ}

def embed (w : Coeff n) : Vec n := fun i => w i

def point (y : ℝ) (x : Vec n) : Vec (n+1) := Fin.cases y x

def eval (a : Coeff n) (w : Vec n) : ℝ :=
  ((List.finRange n).map fun i => (a i : ℝ) * w i).sum

def Inside (p : IP.Rational.System n) (w : Vec n) : Prop :=
  ∀ r ∈ p, eval r.a w ≤ r.b

def fiber (p : IP.Rational.System (n+1)) (x : Vec n) : Set ℝ :=
  { y | Inside p (point y x) }

def radius (R : ℚ) (p : IP.Rational.System (n+1)) : ℝ := width R p

def reference (R : ℚ) (p : IP.Rational.System (n+1)) : Vec n :=
  embed (tail (witness R p))

private theorem eval_zero (w : Vec n) : eval (fun _ => 0) w = 0 := by
  unfold eval
  induction List.finRange n with
  | nil => simp
  | cons i is ih => rw [List.map_cons, List.sum_cons, ih]; simp

private theorem eval_point (a : Coeff (n+1)) (y : ℝ) (x : Vec n) :
    eval a (point y x) = (a 0 : ℝ) * y + eval (tail a) x := by
  simp [eval, List.finRange_succ, point, tail, Function.comp_def]

private theorem eval_cast (a w : Coeff n) :
    eval a (embed w) = (linear a w : ℝ) := by
  unfold eval linear
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    simp [embed]

private theorem inside_cast {p : IP.Rational.System n} {w : Coeff n} (h : Sat p w) :
    Inside p (embed w) := by
  intro r hr
  rw [eval_cast]
  exact Rat.cast_le.mpr (h r hr)

private theorem eval_cancel {a b : Coeff n} (h : ∀ w, linear a w + linear b w = 0)
    (w : Vec n) : eval a w + eval b w = 0 := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    have h₀ (z : ℚ) (x : Coeff n) :
        (a 0 : ℝ) * z + eval (tail a) (embed x) +
          ((b 0 : ℝ) * z + eval (tail b) (embed x)) = 0 := by
      have ht := h (cons z x)
      rw [linear_cons, linear_cons] at ht
      rw [eval_cast, eval_cast]
      exact_mod_cast ht
    have htail (x : Coeff n) : linear (tail a) x + linear (tail b) x = 0 := by
      have ht := h (cons 0 x)
      simpa [linear_cons] using ht
    have hz : (a 0 : ℝ) + (b 0 : ℝ) = 0 := by
      let x : Coeff n := fun _ => 0
      have h₁ := h₀ 1 x
      have h₂ := h₀ 0 x
      push_cast at h₁ h₂
      linarith
    let t : Vec n := fun i => w i.succ
    have he : w = point (w 0) t := by
      funext i
      exact Fin.cases (motive := fun i => w i = point (w 0) t i) rfl (fun _ => rfl) i
    have hh := ih htail t
    rw [he, eval_point, eval_point]
    linarith [congrArg (· * w 0) hz]

private theorem eval_mix (u v : ℚ) (a b : Coeff n) (w : Vec n) :
    eval (fun i => u*a i + v*b i) w = (u : ℝ)*eval a w + (v : ℝ)*eval b w := by
  unfold eval
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
      List.map_cons, List.sum_cons]
    push_cast
    ring

private theorem mix_valid {u v : ℚ} {r s : IP.Rational.Row n} {w : Vec n}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : eval r.a w ≤ r.b) (hs : eval s.a w ≤ s.b) :
    eval (fun i => u*r.a i + v*s.a i) w ≤ ((u*r.b + v*s.b : ℚ) : ℝ) := by
  rw [eval_mix]
  push_cast
  exact add_le_add (mul_le_mul_of_nonneg_left hr (by exact_mod_cast hu))
    (mul_le_mul_of_nonneg_left hs (by exact_mod_cast hv))

private def Certified (w : Vec (n+1)) (rs : Table n k) : Prop :=
  ∀ r ∈ rs, eval r.hi.a w ≤ r.hi.b ∧ eval r.lo.a w ≤ r.lo.b

private theorem valid_eliminate {w : Vec (n+1)} {rs : Table n (k+1)}
    (h : Certified w rs) : Certified w (eliminate rs) := by
  intro t ht
  rcases List.mem_append.mp ht with he | he
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp he
    exact h _ (List.mem_filter.mp hr).1
  · obtain ⟨r, hr, he⟩ := List.mem_flatMap.mp he
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    simp only [positive, negative, List.mem_filter, decide_eq_true_eq] at hr hs
    have hu : 0 ≤ -s.a 0 := neg_nonneg.mpr hs.2.le
    obtain ⟨hr₁, hr₂⟩ := h r hr.1
    obtain ⟨hs₁, hs₂⟩ := h s hs.1
    exact ⟨mix_valid hu hr.2.le hr₁ hs₁, mix_valid hu hr.2.le hr₂ hs₂⟩

private theorem valid_project {w : Vec (n+1)} {rs : Table n k}
    (h : Certified w rs) : Certified w (project rs) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih (valid_eliminate h)

private theorem valid_coupled {p : IP.Rational.System (n+1)} {w : Vec (n+1)}
    (hw : Inside p w) : Certified w (coupled p) := by
  intro r hr
  have h₀ : eval (fun _ => 0) w ≤ ((0 : ℚ) : ℝ) := by rw [eval_zero]; simp
  rcases List.mem_append.mp hr with he | he
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact ⟨hw s hs, h₀⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp he
    exact ⟨h₀, hw s hs⟩

variable {p : IP.Rational.System (n+1)} {R : ℚ}

private theorem best_mem (R : ℚ) (p : IP.Rational.System (n+1)) :
    best R p ∈ candidates R p := by
  unfold best
  generalize he : List.mergeSort (candidates R p) _ = xs
  have hm (r : Cut n 0) : r ∈ xs ↔ r ∈ candidates R p := by
    rw [← he, List.mem_mergeSort]
  have hne : xs ≠ [] := by
    intro hz
    have hlen := congrArg List.length (he.trans hz)
    simp [candidates] at hlen
  exact (hm _).mp (by cases xs <;> simp_all)

theorem real_supports {w : Vec (n+1)} (hw : Inside (body R p) w) :
    let r := best R p
    eval r.hi.a w ≤ r.hi.b ∧ eval r.lo.a w ≤ r.lo.b := by
  dsimp only
  rcases List.mem_cons.mp (best_mem R p) with he | he
  · rw [he]
    exact ⟨hw _ List.mem_cons_self, hw _ (.tail _ List.mem_cons_self)⟩
  · exact valid_project (valid_coupled hw) _ (List.mem_filter.mp he).1

theorem real_cancel (R : ℚ) (p : IP.Rational.System (n+1)) (w : Vec (n+1)) :
    let r := best R p
    eval r.hi.a w + eval r.lo.a w = 0 :=
  eval_cancel (fun z => (supports R p z).1) w

/-- Even on a lower-dimensional rational polyhedron, feasibility at a
real point gives an exact rational witness by back-substitution. -/
theorem real_feasible {w : Vec (n+1)} (hw : Inside p w) : ∃ x, Sat p x := by
  have ht : Fits (project (coupled p)) Fin.elim0 0 := by
    intro r hr
    obtain ⟨hu, hl⟩ := valid_project (valid_coupled hw) r hr
    have he : eval r.hi.a w + eval r.lo.a w = 0 := by
      apply eval_cancel
      intro x
      obtain ⟨z, hz⟩ := project_linked (coupled_linked p) x
      rw [(hz _ hr).1]
      simp [linear]
    have hh : (0 : ℝ) ≤ (r.hi.b : ℝ) + r.lo.b := by linarith
    simp only [Cut.holds, Cut.rhs, show linear r.a Fin.elim0 = 0 by simp [linear],
      mul_zero, zero_add]
    exact_mod_cast hh
  exact ⟨_, (coupled_iff.mp (recover_fits ht)).2⟩

private theorem positive_slope (R : ℚ) (p : IP.Rational.System (n+1)) :
    0 < ((best R p).slope : ℝ) := by exact_mod_cast best_positive R p

private theorem width_eq (R : ℚ) (p : IP.Rational.System (n+1)) :
    ((best R p).slope : ℝ) * radius R p = ((best R p).rhs : ℝ) := by
  unfold radius
  exact_mod_cast best_width R p

private theorem eval_step (R : ℚ) (p : IP.Rational.System (n+1))
    (x : Vec n) (y z : ℝ) :
    let r := best R p
    eval r.hi.a (point y x) - eval r.hi.a (point z x) = (r.slope : ℝ)*(y-z) := by
  dsimp only [Cut.slope]
  rw [eval_point, eval_point]
  ring

theorem difference_le {x : Vec n} {u v : ℝ}
    (hu : u ∈ fiber (body R p) x) (hv : v ∈ fiber (body R p) x) :
    u-v ≤ radius R p := by
  apply le_of_mul_le_mul_left _ (positive_slope R p)
  rw [width_eq, ← eval_step R p x u v, Cut.rhs, Rat.cast_add]
  linarith only [(real_supports hu).1, (real_supports hv).2, real_cancel R p (point v x)]

private theorem point_embed (x : Coeff n) (z : ℚ) :
    point (z : ℝ) (embed x) = embed (cons z x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

private theorem endpoints {w : Coeff (n+1)} (hw : Sat (body R p) w) :
    ∃ y : ℝ, y ∈ fiber (body R p) (reference R p) ∧
      y + radius R p ∈ fiber (body R p) (reference R p) := by
  have ha := attained hw
  refine ⟨(witness R p 0 : ℝ), ?_, ?_⟩
  · change Inside _ (point _ (embed _))
    rw [point_embed]
    have hc : cons (witness R p 0) (tail (witness R p)) = witness R p := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i <;> rfl
    rw [hc]
    exact inside_cast ha.2
  · change Inside _ (point _ (embed _))
    rw [radius, ← Rat.cast_add, point_embed]
    exact inside_cast ha.1

theorem real_usable_iff (R : ℚ) (p : IP.Rational.System (n+1)) :
    usable R p = true ↔ ∃ x u v, u ∈ fiber (body R p) x ∧ v ∈ fiber (body R p) x ∧ v < u := by
  simp only [usable, Bool.and_eq_true, feasible_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w, hw⟩, hp⟩
    obtain ⟨y, hy, hz⟩ := endpoints hw
    exact ⟨_, _, _, hz, hy, lt_add_of_pos_right _ (Rat.cast_pos.mpr hp)⟩
  · rintro ⟨x, u, v, hu, hv, h⟩
    exact ⟨real_feasible hu, Rat.cast_pos.mp ((sub_pos.mpr h).trans_le (difference_le hu hv))⟩

/-! ## Real difference intervals -/

private theorem between {x : Vec n} {u v y : ℝ} (hu : u ∈ fiber p x)
    (hv : v ∈ fiber p x) (hl : u ≤ y) (hr : y ≤ v) : y ∈ fiber p x := by
  intro r h
  have h₁ := hu r h
  have h₂ := hv r h
  rw [eval_point] at h₁ h₂ ⊢
  rcases le_total 0 (r.a 0 : ℝ) with hp | hn
  · linarith only [h₂, mul_le_mul_of_nonneg_left hr hp]
  · linarith only [h₁, mul_le_mul_of_nonpos_left hl hn]

private theorem diff_interval {x : Vec n} {W : ℝ}
    (bound : ∀ u ∈ fiber p x, ∀ v ∈ fiber p x, u - v ≤ W)
    (attain : ∃ y, y ∈ fiber p x ∧ y + W ∈ fiber p x) :
    fiber p x - fiber p x = Set.Icc (-W) W := by
  ext z
  rw [Set.mem_sub, Set.mem_Icc]
  constructor
  · rintro ⟨u, hu, v, hv, rfl⟩
    exact ⟨by linarith only [bound v hv u hu], bound u hu v hv⟩
  · rintro ⟨hl, hr⟩
    obtain ⟨y, hy, hy'⟩ := attain
    refine ⟨y + (W+z)/2, between hy hy' (by linarith) (by linarith),
      y + (W-z)/2, between hy hy' (by linarith) (by linarith), ?_⟩
    ring

/-- The computed reference point realizes the maximum real difference
interval, including both endpoints. -/
theorem reference_difference (h : usable R p = true) :
    let S := fiber (body R p) (reference R p)
    S - S = Set.Icc (-(radius R p)) (radius R p) := by
  obtain ⟨w, hw⟩ := (feasible_iff R p).mp (Bool.and_eq_true_iff.mp h).1
  exact diff_interval (fun _ hu _ hv => difference_le hu hv) (endpoints hw)

theorem radius_pos (h : usable R p = true) : 0 < radius R p :=
  Rat.cast_pos.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp h).2)

private theorem rhs_pos (h : usable R p = true) : 0 < ((best R p).rhs : ℝ) := by
  rw [← width_eq]
  exact mul_pos (positive_slope R p) (radius_pos h)

private theorem eval_normalize (r : IP.Rational.Row n) (c t : ℚ) (w : Vec n) :
    eval (IP.Transfer.normalize c t r).a w = (c : ℝ)⁻¹ * eval r.a w := by
  unfold eval
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    simp only [IP.Transfer.normalize, Rat.cast_mul, Rat.cast_inv]
    ring

/-- Each real input point has a full unit of normalized slack at both
computed planes. -/
theorem slack (h : usable R p = true) {w : Vec (n+1)} (hw : Inside (body R p) w) :
    ∀ r ∈ envelope R p, eval r.a w + 1 ≤ r.b := by
  have h₀ := inv_nonneg.mpr (rhs_pos h).le
  intro r hr
  simp only [envelope, strip, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · rw [eval_normalize]
    simp only [IP.Transfer.normalize, Rat.cast_add, Rat.cast_mul, Rat.cast_inv, Rat.cast_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (real_supports hw).1 h₀) _
  · rw [eval_normalize]
    simp only [IP.Transfer.normalize, Rat.cast_add, Rat.cast_mul, Rat.cast_inv, Rat.cast_one]
    exact add_le_add_right (mul_le_mul_of_nonneg_left (real_supports hw).2 h₀) _

private theorem normalize_iff {r : IP.Rational.Row n} {w : Vec n} {c : ℚ}
    (hc : 0 < (c : ℝ)) :
    eval (IP.Transfer.normalize c 2 r).a w ≤ (IP.Transfer.normalize c 2 r).b ↔
      eval r.a w ≤ (r.b : ℝ) + 2 * (c : ℝ) := by
  rw [eval_normalize]
  simp only [IP.Transfer.normalize, Rat.cast_add, Rat.cast_mul, Rat.cast_inv, Rat.cast_ofNat]
  rw [inv_mul_le_iff₀ hc, mul_add, mul_inv_cancel_left₀ hc.ne', mul_comm (c : ℝ) 2]

theorem relaxed_fiber (h : usable R p = true) (x : Vec n) :
    ∃ y, fiber (relax (envelope R p)) x = Set.Icc y (y + 5*radius R p) := by
  let r := best R p
  let y := (-(r.lo.b : ℝ) - 2*r.rhs - eval r.hi.a (point 0 x)) / r.slope
  have hd : 0 < (r.slope : ℝ) := positive_slope R p
  have hy : (r.slope : ℝ) * y = -(r.lo.b : ℝ) - 2*r.rhs - eval r.hi.a (point 0 x) := by
    exact mul_div_cancel₀ _ hd.ne'
  have he : (r.slope : ℝ) * radius R p = (r.rhs : ℝ) := width_eq R p
  have hs : (r.rhs : ℝ) = (r.hi.b : ℝ) + r.lo.b := Rat.cast_add _ _
  refine ⟨y, ?_⟩
  rw [relax_eq]
  ext z
  change Inside (strip R p 2) (point z x) ↔ _
  simp [Inside, strip, normalize_iff (rhs_pos h), Set.mem_Icc]
  have h₁ := eval_step R p x z 0
  have h₂ := real_cancel R p (point z x)
  rw [← mul_le_mul_iff_right₀ (b := y) (c := z) hd,
    ← mul_le_mul_iff_right₀ (b := z) (c := y + 5*radius R p) hd]
  dsimp only [r] at hy he hs ⊢
  constructor <;> rintro ⟨hu, hl⟩ <;> constructor <;> linarith

theorem relaxed_difference (h : usable R p = true) (x : Vec n) :
    let S := fiber (relax (envelope R p)) x
    S - S = Set.Icc (-(5*radius R p)) (5*radius R p) := by
  obtain ⟨y, hy⟩ := relaxed_fiber h x
  have hp := radius_pos h
  apply diff_interval
  · intro u hu v hv
    rw [hy, Set.mem_Icc] at hu hv
    linarith
  · rw [hy]
    exact ⟨y, Set.left_mem_Icc.mpr (by linarith), Set.right_mem_Icc.mpr (by linarith)⟩

/-- A symmetric reference body in the vertical direction. -/
def K₀ (R : ℚ) (p : IP.Rational.System (n+1)) : Set ℝ :=
  Set.Icc (-(radius R p)) (radius R p)

/-- Every relaxed difference fiber gives the same Minkowski sum. -/
theorem sum_eq (h : usable R p = true) (x : Vec n) :
    let S := fiber (relax (envelope R p)) x
    K₀ R p + (S - S) = Set.Icc (-(6*radius R p)) (6*radius R p) := by
  dsimp only
  rw [relaxed_difference h x]
  ext z
  rw [Set.mem_add, Set.mem_Icc]
  constructor
  · rintro ⟨k, ⟨hk₁, hk₂⟩, d, ⟨hd₁, hd₂⟩, rfl⟩
    constructor <;> linarith
  · rintro ⟨hl, hr⟩
    exact ⟨z/6, ⟨by linarith, by linarith⟩, z-z/6,
      ⟨by linarith, by linarith⟩, by ring⟩

theorem volume_pos (h : usable R p = true) : 0 < volume (K₀ R p) := by
  rw [K₀, Real.volume_Icc, ENNReal.ofReal_pos]
  linarith [radius_pos h]

/-- Equation (4.2) for rank one with explicit constant six. -/
theorem volume_identity (h : usable R p = true) (x : Vec n) :
    let S := fiber (relax (envelope R p)) x
    volume (K₀ R p + (S - S)) = 6 * volume (K₀ R p) := by
  dsimp only
  rw [sum_eq h x, K₀, Real.volume_Icc, Real.volume_Icc,
    show 6*radius R p - -(6*radius R p) = 6*(radius R p - -radius R p) by ring,
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6)]
  norm_num

/-- Real-space specification of the executable two-plane construction.
All successful outputs satisfy the volume identity over every real base. -/
theorem real_envelope_spec (R : ℚ) (p : IP.Rational.System (n+1)) :
    let S := fiber (body R p)
    let P := envelope R p
    let x₀ := reference R p
    let K := K₀ R p
    let D := fiber (relax P)
    P.length = 2 ∧
    (usable R p = true ↔ ∃ x u v, u ∈ S x ∧ v ∈ S x ∧ v < u) ∧
    (usable R p = true →
      0 < volume K ∧ K = S x₀ - S x₀ ∧
      (∀ w, Inside (body R p) w → ∀ r ∈ P, eval r.a w + 1 ≤ r.b) ∧
      (∀ x, volume (K + (D x - D x)) = 6 * volume K)) := by
  refine ⟨rfl, real_usable_iff R p, fun h => ?_⟩
  exact ⟨volume_pos h, (reference_difference h).symm, fun _ hw => slack h hw, volume_identity h⟩

end IPGeometry.Transfer
