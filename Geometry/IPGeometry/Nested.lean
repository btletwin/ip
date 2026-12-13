import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import IP.NestedScale

/-!
# Real section potentials and nested transfer prices

This module derives the local cost inequalities in §§2.2–2.3 of
*Integer Programming by Nested Projections*. The data are nonnegative
section bounds indexed by projection level. We form the finite product
of their actual real powers and analyze the branch and transfer estimates.
The theorems here concern numbers. Constructing the projected pieces with
these section bounds is the geometric part of the algorithm.
-/

open Real

namespace IPGeometry.Nested

/-- A level-indexed collection of section bounds, including the bottom
projection at level zero. -/
structure Sections where
  val : ℕ → ℝ
  nn : ∀ i, 0 ≤ val i

/-- Exponent `a_j` in (2.2). -/
noncomputable def a (j : ℕ) : ℝ := ((32 : ℝ)^j)⁻¹

theorem a_nonneg (j : ℕ) : 0 ≤ a j := by unfold a; positivity

theorem a_le_one (j : ℕ) : a j ≤ 1 := by
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num))

/-- Equation (2.2) on any finite set of levels. -/
noncomputable def Q (s : Finset ℕ) (U : Sections) : ℝ :=
  ∏ i ∈ s, U.val i ^ a i

variable {s : Finset ℕ} {j q d : ℕ} {U V : Sections}

theorem Q_nonneg (s : Finset ℕ) (U : Sections) : 0 ≤ Q s U :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (U.nn i) _

theorem Q_ge_one (hu : ∀ i ∈ s, 1 ≤ U.val i) : 1 ≤ Q s U :=
  by
    simpa using Finset.prod_le_prod (s := s) (f := fun _ => (1 : ℝ))
      (g := fun i => U.val i ^ a i) (fun _ _ => zero_le_one)
      (fun i hi => Real.one_le_rpow (hu i hi) (a_nonneg i))

/-- Root estimate from §2.1. Each side has width at most `2^L` and
all proper images initially have zero dimension. -/
theorem root_bound {L n h : ℕ} (hheight : L*n ≤ 32^h)
    (hproper : ∀ i < h, U.val i = 1)
    (htop : U.val h ≤ ((2 : ℝ)^L)^n) :
    Q (Finset.range (h+1)) U ≤ 2 := by
  have h₁ : Q (Finset.range h) U = 1 := by
    refine Finset.prod_eq_one ?_
    intro i hi
    rw [hproper i (Finset.mem_range.mp hi), Real.one_rpow]
  have h₂ : U.val h ≤ (2 : ℝ)^(32^h : ℕ) := by
    rw [← pow_mul] at htop
    exact htop.trans (pow_le_pow_right₀ (by norm_num) hheight)
  have h₃ := Real.rpow_le_rpow (U.nn h) h₂ (a_nonneg h)
  rw [a, show (32 : ℝ)^h = ((32^h : ℕ) : ℝ) by norm_num,
    Real.pow_rpow_inv_natCast (by norm_num) (by positivity)] at h₃
  unfold Q at h₁ ⊢
  rw [Finset.prod_range_succ, h₁, one_mul]
  simpa [a] using h₃

private theorem Q_le (hc : ∀ i ∈ s, V.val i ≤ U.val i) : Q s V ≤ Q s U :=
  Finset.prod_le_prod (fun i _ => Real.rpow_nonneg (V.nn i) _)
    (fun i hi => Real.rpow_le_rpow (V.nn i) (hc i hi) (a_nonneg i))

private theorem split (hj : j ∈ s) (U : Sections) :
    Q s U = U.val j ^ a j * Q (s.erase j) U := by
  unfold Q
  exact (Finset.mul_prod_erase _ _ hj).symm

/-- Cost of a collection of pieces, with multiplicity. -/
noncomputable def charge (s : Finset ℕ) (vs : List Sections) : ℝ :=
  (vs.map (Q s)).sum

private theorem charge_le {vs : List Sections} {L : ℝ}
    (h : ∀ V ∈ vs, Q s V ≤ L) : charge s vs ≤ vs.length * L := by
  induction vs with
  | nil => simp [charge]
  | cons V vs ih =>
    obtain ⟨hV, ht⟩ := List.forall_mem_cons.mp h
    have htail := ih ht
    simp only [charge, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one] at htail ⊢
    linarith

/-- Equation (2.3). The exponent one at the bottom cancels the projected
count when a branch fixes a block of any rank. -/
theorem branch {B : ℝ} {vs : List Sections} (h₀ : 0 ∈ s)
    (hcount : (vs.length : ℝ) ≤ B^d * U.val 0)
    (hchild : ∀ V ∈ vs, V.val 0 = 1 ∧ ∀ i ∈ s, i ≠ 0 → V.val i ≤ U.val i) :
    charge s vs ≤ B^d * Q s U := by
  have bound (V : Sections) (hv : V ∈ vs) : Q s V ≤ Q (s.erase 0) U := by
    rw [split h₀ V, (hchild V hv).1, Real.one_rpow, one_mul]
    exact Q_le fun i hi =>
      (hchild V hv).2 i (Finset.mem_erase.mp hi).2 (Finset.mem_erase.mp hi).1
  refine (charge_le bound).trans ?_
  rw [split h₀ U, show a 0 = 1 by simp [a], Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hcount (Q_nonneg _ _)

/-- Active levels `j-1` and `j` may change by factors `L` and `R`.
All other section factors can only decrease. -/
def Local (s : Finset ℕ) (j : ℕ) (U V : Sections) (L R : ℝ) : Prop :=
  V.val (j-1) ≤ L * U.val (j-1) ∧ V.val j ≤ R * U.val j ∧
  ∀ i ∈ s, i ≠ j → i ≠ j-1 → V.val i ≤ U.val i

theorem compare_Q {L R : ℝ} (hj : 0 < j) (hs : j ∈ s) (hp : j-1 ∈ s)
    (hl : 0 ≤ L) (hr : 0 ≤ R) (h : Local s j U V L R) :
    Q s V ≤ L ^ a (j-1) * R ^ a j * Q s U := by
  have hmem := Finset.mem_erase.mpr ⟨show j-1 ≠ j by omega, hp⟩
  have rest : Q ((s.erase j).erase (j-1)) V ≤ Q ((s.erase j).erase (j-1)) U := by
    apply Q_le
    intro i hi
    simp only [Finset.mem_erase] at hi
    exact h.2.2 i hi.2.2 hi.2.1 hi.1
  have h₁ := Real.rpow_le_rpow (V.nn _) h.1 (a_nonneg (j-1))
  have h₂ := Real.rpow_le_rpow (V.nn _) h.2.1 (a_nonneg j)
  rw [split hs V, split hmem V, split hs U, split hmem U]
  refine (mul_le_mul h₂ (mul_le_mul h₁ rest (Q_nonneg _ _)
    (Real.rpow_nonneg (mul_nonneg hl (U.nn _)) _))
      (mul_nonneg (Real.rpow_nonneg (V.nn _) _) (Q_nonneg _ _))
      (Real.rpow_nonneg (mul_nonneg hr (U.nn _)) _)).trans ?_
  rw [Real.mul_rpow hr (U.nn _), Real.mul_rpow hl (U.nn _)]
  exact le_of_eq (by ring)

/-! ## A central piece and a family of outer layers -/

noncomputable def scale (T : ℝ) (j : ℕ) : ℝ :=
  T * (j+1 : ℝ) * 32^j

noncomputable def central (H T : ℝ) (j : ℕ) : ℝ :=
  (H * 2^j * scale T j) ^ a (j-1)

noncomputable def tail (T c : ℝ) (j b : ℕ) : ℝ :=
  ((2:ℝ)^b) ^ a (j-1) * Real.exp (-c * T * (j+1 : ℝ) * 2^b)

variable {H T c : ℝ}

theorem central_nonneg (hH : 0 ≤ H) (hT : 0 ≤ T) (j : ℕ) :
    0 ≤ central H T j := by unfold central scale; positivity

theorem tail_nonneg (T c : ℝ) (j b : ℕ) : 0 ≤ tail T c j b := by
  unfold tail
  positivity

theorem central_bound (hj : 0 < j) (hs : j ∈ s) (hp : j-1 ∈ s)
    (hH : 0 ≤ H) (hT : 0 ≤ T)
    (h : Local s j U V ((H * 2^j * scale T j)^q) 1) :
    Q s V ≤ central H T j ^ q * Q s U := by
  have hn : 0 ≤ H * 2^j * scale T j := by unfold scale; positivity
  have he := compare_Q hj hs hp (pow_nonneg hn _) zero_le_one h
  rwa [Real.one_rpow, mul_one, ← Real.rpow_pow_comm hn] at he

/-- Formula (2.4) at scale `t = 2^b t_j`, for `b ≥ 1`. -/
def OuterPiece (s : Finset ℕ) (j q b : ℕ) (H T c : ℝ) (U V : Sections) : Prop :=
  let t := (2 : ℝ)^b * scale T j
  Local s j U V ((H * 2^j * t)^q) (Real.exp (-c * t * q))

theorem outer_bound {b : ℕ} (hj : 0 < j) (hs : j ∈ s) (hp : j-1 ∈ s)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (h : OuterPiece s j q b H T c U V) :
    Q s V ≤ central H T j ^ q * tail T c j b ^ q * Q s U := by
  have hn : 0 ≤ H * 2^j * scale T j := by unfold scale; positivity
  have hn' : 0 ≤ H * 2^j * (2^b * scale T j) := by unfold scale; positivity
  have he := compare_Q hj hs hp (pow_nonneg hn' q) (Real.exp_pos _).le h
  have hexp :
      (Real.exp (-c * (2^b * scale T j) * q)) ^ a j =
        Real.exp (-c * T * (j+1 : ℝ) * 2^b)^q := by
    rw [← Real.exp_mul, ← Real.exp_nat_mul]
    congr 1
    unfold a scale
    field_simp
  rw [hexp, ← Real.rpow_pow_comm hn',
    show H * 2^j * (2^b * scale T j) = H * 2^j * scale T j * 2^b by ring,
    Real.mul_rpow hn (by positivity), mul_pow] at he
  unfold central tail
  rw [mul_pow, ← mul_assoc]
  exact he

/-- Actual child weights at the successive scales. Index `i` in the sum
corresponds to exterior scale `b = i+1`. -/
noncomputable def children (s : Finset ℕ) (V : Sections) (vs : ℕ → List Sections) (m : ℕ) : ℝ :=
  Q s V + ∑ i ∈ Finset.range m, charge s (vs i)

/-- The ratio at the start of §2.3, prior to bounding the sum. -/
noncomputable def ratio (H T c : ℝ) (F j q m : ℕ) : ℝ :=
  central H T j ^ q *
    (1 + ∑ i ∈ Finset.range m, ((F : ℝ) * tail T c j (i+1)) ^ q)

/-- Numeric input (2.4) with one central piece and at most `F^q` pieces at
each exterior scale. -/
structure Cuts (s : Finset ℕ) (U V : Sections) (vs : ℕ → List Sections)
    (H T c : ℝ) (F j q m : ℕ) : Prop where
  center : Local s j U V ((H * 2^j * scale T j)^q) 1
  count : ∀ i < m, (vs i).length ≤ F^q
  outer : ∀ i < m, ∀ W ∈ vs i, OuterPiece s j q (i+1) H T c U W

variable {vs : ℕ → List Sections} {m F G : ℕ}

/-- Derive the finite scale ratio from the individual section inequalities. -/
theorem transfer_sum (hj : 0 < j) (hs : j ∈ s) (hp : j-1 ∈ s)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (h : Cuts s U V vs H T c F j q m) :
    children s V vs m ≤ ratio H T c F j q m * Q s U := by
  have h₀ := central_bound hj hs hp hH hT h.center
  have h₁ (i : ℕ) (hi : i ∈ Finset.range m) :
      charge s (vs i) ≤ ((F : ℝ) * tail T c j (i+1))^q * (central H T j^q * Q s U) := by
    have hi' := Finset.mem_range.mp hi
    have hlen : ((vs i).length : ℝ) ≤ (F : ℝ)^q := by exact_mod_cast h.count i hi'
    have hpiece := charge_le fun W hw =>
      outer_bound hj hs hp hH hT (h.outer i hi' W hw)
    refine hpiece.trans ((mul_le_mul_of_nonneg_right hlen ?_).trans ?_)
    · exact mul_nonneg (mul_nonneg (pow_nonneg (central_nonneg hH hT j) _)
        (pow_nonneg (tail_nonneg T c j _) _)) (Q_nonneg _ _)
    · exact le_of_eq (by rw [mul_pow]; ring)
  have ht := Finset.sum_le_sum h₁
  rw [← Finset.sum_mul] at ht
  exact (add_le_add h₀ ht).trans (le_of_eq (by unfold ratio; ring))

/-! ## Dyadic majorants

The following arguments translate the real powers and exponential into
the same dyadic prices as the finite rational accounting theorem. -/

private theorem central_growth (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hG : H*T ≤ G) :
    central H T j ^ (32^(j-1) : ℕ) ≤ ((G*2^j*(j+1)*32^j : ℕ) : ℝ) := by
  have hn : 0 ≤ H * 2^j * scale T j := by unfold scale; positivity
  rw [central, a, show (32 : ℝ)^(j-1) = ((32^(j-1) : ℕ) : ℝ) by norm_num,
    Real.rpow_inv_natCast_pow hn (by positivity)]
  unfold scale
  push_cast
  calc
    _ = H*T * 2^j * (j+1 : ℝ) * 32^j := by ring
    _ ≤ _ := by gcongr

/-- The rational central-price lemma also controls an irrational weight.
A strictly intermediate rational would violate the same integral power
bound. -/
theorem central_majorant (hj : 0 < j) (hH : 0 ≤ H) (hT : 0 ≤ T) (hG : H*T ≤ G) :
    central H T j ≤ 1 + 256*(G : ℝ)*(1/2)^j := by
  by_contra h
  obtain ⟨r, hr, hrc⟩ := exists_rat_btwn (lt_of_not_ge h)
  have hr₀ : 0 ≤ (r : ℝ) := (by positivity : (0 : ℝ) ≤ 1 + 256*(G : ℝ)*(1/2)^j).trans hr.le
  have bound := (pow_le_pow_left₀ hr₀ hrc.le _).trans (central_growth hH hT hG)
  have hrat : r^(32^(j-1)) ≤ ((G * 2^j * (j+1) * 32^j : ℕ) : ℚ) := by
    exact_mod_cast bound
  have hp := IP.NestedCost.central_price (G := G) hj hrat
  have hr' := (Rat.cast_le (K := ℝ)).mpr hp
  apply hr.not_ge
  simpa [IP.NestedCost.decay] using hr'

private theorem exp_tail (hc : 1 ≤ c*T) (k : ℕ) :
    Real.exp (-c * T * k) ≤ (1/2 : ℝ)^k := by
  have hhalf : Real.exp (-1) ≤ 1/2 := by
    rw [Real.exp_neg, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (by norm_num)]
    linarith [Real.add_one_le_exp 1]
  calc
    _ ≤ Real.exp (k * (-1 : ℝ)) := by
      apply Real.exp_monotone
      linarith [mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg (α := ℝ) k)]
    _ ≤ _ := by
      rw [Real.exp_nat_mul]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hhalf _

theorem outer_majorant (hc : 1 ≤ c*T) (F j b : ℕ) :
    (F : ℝ) * tail T c j (b+1) ≤ (F : ℝ) * (1/2)^j * (1/2)^(b+1) := by
  have h₂ := exp_tail hc ((j+1) * 2^(b+1))
  push_cast at h₂
  rw [← mul_assoc] at h₂
  have h₁ := Real.rpow_le_self_of_one_le
    (one_le_pow₀ (n := b+1) (show (1 : ℝ) ≤ 2 by norm_num)) (a_le_one (j-1))
  have hx := IP.NestedCost.outer_price (F := F) (j := j) (b := b) le_rfl
  have hr := (Rat.cast_le (K := ℝ)).mpr hx
  unfold IP.NestedCost.decay at hr
  push_cast at hr
  refine le_trans ?_ hr
  unfold tail
  rw [mul_assoc (F : ℝ)]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul h₁ h₂ (Real.exp_pos _).le (by positivity)) (by positivity)

private theorem geometric_sum (m : ℕ) :
    (∑ i ∈ Finset.range m, (1/2 : ℝ)^(i+1)) + (1/2)^m = 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith

theorem tail_sum (hc : 1 ≤ c*T) (hq : 0 < q) (F j m : ℕ) :
    (∑ i ∈ Finset.range m, ((F : ℝ) * tail T c j (i+1))^q) ≤
      ((F : ℝ) * (1/2)^j)^q := by
  let p := ((F : ℝ) * (1/2)^j)^q
  have hp : 0 ≤ p := by unfold p; positivity
  have term (i : ℕ) (_hi : i ∈ Finset.range m) :
      ((F : ℝ) * tail T c j (i+1))^q ≤ p * (1/2)^(i+1) := by
    refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (tail_nonneg _ _ _ _))
      (outer_majorant hc F j i) q).trans ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left
      (pow_le_of_le_one (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) hq.ne') hp
  refine (Finset.sum_le_sum term).trans ?_
  rw [← Finset.mul_sum]
  have hs : (∑ i ∈ Finset.range m, (1/2 : ℝ)^(i+1)) ≤ 1 := by
    linarith [geometric_sum m, pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) m]
  exact mul_le_of_le_one_right hp hs

private theorem price_majorant (F G j : ℕ) :
    (1 + 256*(G : ℝ)*(1/2)^j) * (1 + (F : ℝ)*(1/2)^j) ≤
      ((IP.NestedCost.scalePrice G F j).val : ℝ) := by
  unfold IP.NestedCost.scalePrice IP.NestedCost.coefficient IP.NestedCost.decay
  dsimp only
  push_cast
  have hx : (1/2 : ℝ)^j ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : 0 ≤ 256 * (G : ℝ) * F * (1/2)^j := by positivity
  linarith only [mul_le_mul_of_nonneg_left hx hp]

theorem ratio_le (hj : 0 < j) (hq : 0 < q) (hH : 0 ≤ H) (hT : 0 ≤ T)
    (hG : H*T ≤ G) (hc : 1 ≤ c*T) :
    ratio H T c F j q m ≤ ((IP.NestedCost.scalePrice G F j).val : ℝ)^q := by
  have ht := tail_sum hc hq F j m
  have hu := pow_add_pow_le (by norm_num : (0 : ℝ) ≤ 1)
    (by positivity : 0 ≤ (F : ℝ) * (1/2)^j) hq.ne'
  rw [one_pow] at hu
  refine (mul_le_mul_of_nonneg_left ((add_le_add_left ht 1).trans hu)
    (pow_nonneg (central_nonneg hH hT j) q)).trans ?_
  rw [← mul_pow]
  apply pow_le_pow_left₀ (mul_nonneg (central_nonneg hH hT j) (by positivity))
  exact (mul_le_mul_of_nonneg_right (central_majorant hj hH hT hG)
    (by positivity : 0 ≤ 1 + (F : ℝ)*(1/2)^j)).trans (price_majorant F G j)

/-- The individual inequalities of (2.4) imply the aggregate child price
used by the nested tree recurrence. Here `G` is a natural upper bound on
`H*T` and `c*T ≥ 1` suffices for the exterior estimate. -/
theorem transfer (hj : 0 < j) (hq : 0 < q) (hs : j ∈ s) (hp : j-1 ∈ s)
    (hH : 0 ≤ H) (hT : 0 ≤ T) (hG : H*T ≤ G) (hc : 1 ≤ c*T)
    (h : Cuts s U V vs H T c F j q m) :
    children s V vs m ≤ ((IP.NestedCost.scalePrice G F j).val : ℝ)^q * Q s U :=
  (transfer_sum hj hs hp hH hT h).trans
    (mul_le_mul_of_nonneg_right (ratio_le hj hq hH hT hG hc) (Q_nonneg _ _))

/-! ## All levels and all nodes

The next recurrence is on actual real section profiles. The local inputs
are (2.3)'s projected count and restriction inequalities, and (2.4) on
each individual piece. No aggregate weight or depth premise is used.
-/

open IP.NestedCost (Price Flag Move Transfer rank reserve scalePrice prices coefficient)

/-- Fixed numerical parameters across the recursion. -/
structure Params where
  B : Price
  H : ℝ
  T : ℝ
  c : ℝ
  G : ℕ
  F : ℕ
  hH : 0 ≤ H
  hT : 0 ≤ T
  hG : H*T ≤ G
  hc : 1 ≤ c*T

/-- One iteration, recording the child section profiles and gap changes. -/
inductive Step (p : Params) (s : Finset ℕ) :
    ℕ → Flag → ℕ → Flag → Sections → List Sections → Prop where
  | fixBlock {k d fs U vs} : 0 < d → 0 ∈ s →
      (vs.length : ℝ) ≤ (p.B.val : ℝ)^d * U.val 0 →
      (∀ V ∈ vs, V.val 0 = 1 ∧ ∀ i ∈ s, i ≠ 0 → V.val i ≤ U.val i) →
      Step p s (k+d) fs k fs U vs
  | moveBlock {k q j fs fs' U V vs m} : 0 < j → 0 < q → j ∈ s → j-1 ∈ s →
      Transfer q (scalePrice p.G p.F j) fs fs' →
      Cuts s U V vs p.H p.T p.c p.F j q m →
      Step p s k fs k fs' U (V :: (List.range m).flatMap vs)

private theorem group_charge (s : Finset ℕ) (V : Sections) (vs : ℕ → List Sections)
    (m : ℕ) : charge s (V :: (List.range m).flatMap vs) = children s V vs m := by
  suffices h : charge s ((List.range m).flatMap vs) =
      ∑ i ∈ Finset.range m, charge s (vs i) by
    exact congrArg (Q s V + ·) h
  induction m with
  | zero => simp [charge]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, List.range_succ]
    simp [charge, List.flatMap_append]

variable {p : Params} {k k' : ℕ} {fs fs' : Flag} {cs : List Sections}

theorem Step.price (h : Step p s k fs k' fs' U cs) :
    ∃ r : ℚ, Move p.B k fs k' fs' r ∧ charge s cs ≤ (r : ℝ) * Q s U := by
  cases h with
  | fixBlock hd h₀ hc hv =>
    refine ⟨_, .branch hd, ?_⟩
    rw [Rat.cast_pow]
    exact branch h₀ hc hv
  | moveBlock hj hq hs hp ht hc =>
    refine ⟨_, .transfer hq ht, ?_⟩
    rw [Rat.cast_pow, group_charge]
    exact transfer hj hq hs hp p.hH p.hT p.hG p.hc hc

/-- Finite derivation of the sum of node potentials. At a node each pair
in `kids` records one child profile and the total of its subtree. -/
inductive Run (p : Params) (s : Finset ℕ) : ℕ → Flag → Sections → ℝ → Prop where
  | leaf {k fs U} : Run p s k fs U (Q s U)
  | node {k fs k' fs' U} (kids : List (Sections × ℝ)) :
      Step p s k fs k' fs' U (kids.map Prod.fst) →
      (∀ x ∈ kids, Run p s k' fs' x.1 x.2) →
      Run p s k fs U (Q s U + (kids.map Prod.snd).sum)

private theorem child_cost {A : ℝ} (kids : List (Sections × ℝ))
    (h : ∀ x ∈ kids, x.2 ≤ A * Q s x.1) :
    (kids.map Prod.snd).sum ≤ A * charge s (kids.map Prod.fst) := by
  induction kids with
  | nil => simp [charge]
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.sum_cons]
    change _ ≤ A * (Q s x.1 + charge s (xs.map Prod.fst))
    rw [mul_add]
    exact add_le_add hx (ih ht)

private theorem reserve_lower (p : Params) (k : ℕ) (fs : Flag) :
    (1 : ℝ) ≤ reserve p.B k fs := by
  exact_mod_cast IP.NestedCost.reserve_ge p.B k fs

variable {cost : ℝ}

theorem Run.total_le (run : Run p s k fs U cost) :
    cost ≤ ((rank k fs : ℝ) + 1) * (reserve p.B k fs : ℝ) * Q s U := by
  induction run with
  | @leaf k fs U =>
    have h := one_le_mul_of_one_le_of_one_le (show (1:ℝ) ≤ (rank k fs : ℝ) + 1 by simp)
      (reserve_lower p k fs)
    exact le_mul_of_one_le_left (Q_nonneg _ _) h
  | @node k fs k' fs' U kids hstep _ ih =>
    obtain ⟨r, hm, hv⟩ := hstep.price
    have hdec : (rank k' fs' : ℝ) + 1 ≤ (rank k fs : ℝ) := by exact_mod_cast hm.decrease
    have hpay : (reserve p.B k' fs' : ℝ) * (r : ℝ) = reserve p.B k fs := by
      exact_mod_cast hm.paid
    have h₀ := Q_nonneg s U
    have h₁ := reserve_lower p k fs
    have h₂ := reserve_lower p k' fs'
    have h₃ := le_mul_of_one_le_left h₀ h₁
    have h₄ := (child_cost kids ih).trans (mul_le_mul_of_nonneg_left hv
      (mul_nonneg (by positivity) (zero_le_one.trans h₂)))
    rw [← mul_assoc, mul_assoc _ _ (r : ℝ), hpay] at h₄
    have h₅ := mul_le_mul_of_nonneg_right hdec (mul_nonneg (zero_le_one.trans h₁) h₀)
    linarith only [h₃, h₄, h₅]

/-- Full sum of the real section potentials, with a base independent
of flag height. The height is any choice satisfying the root scale rule.
This estimate counts potential, with no bit-operation cost model. -/
theorem tree_bound {n h L : ℕ}
    (run : Run p (Finset.range (h+1)) n
      (IP.NestedCost.root n (prices p.G p.F 1 h)) U cost)
    (hheight : L*n ≤ 32^h)
    (hproper : ∀ i < h, U.val i = 1)
    (htop : U.val h ≤ ((2 : ℝ)^L)^n) :
    cost ≤ ((((h+1)*n : ℕ) : ℝ) + 1) * 2 *
      ((p.B.val : ℝ) * 3^(coefficient p.G p.F))^n := by
  have htotal := run.total_le
  rw [IP.NestedCost.root_rank, IP.NestedCost.root_reserve,
    IP.NestedCost.prices_length,
    Rat.cast_mul, Rat.cast_pow, Rat.cast_pow] at htotal
  have hg := IP.NestedCost.prices_geometric p.G p.F 1 h
  rw [IP.NestedCost.decay, Rat.pow_one] at hg
  have he : (IP.NestedCost.product (prices p.G p.F 1 h) : ℝ) ≤
      (3 : ℝ)^coefficient p.G p.F := by exact_mod_cast IP.NestedCost.product_bound hg
  have hB : 0 ≤ (p.B.val : ℝ) := by exact_mod_cast IP.NestedCost.nonneg p.B.ge
  have hE : 0 ≤ (IP.NestedCost.product (prices p.G p.F 1 h) : ℝ) := by
    exact_mod_cast IP.NestedCost.nonneg (IP.NestedCost.product_ge _)
  refine htotal.trans ?_
  rw [mul_pow (p.B.val : ℝ), mul_right_comm _ (2 : ℝ)]
  have hQ := Q_nonneg (Finset.range (h+1)) U
  have hq := root_bound hheight hproper htop
  gcongr

/-! ## Height schedule -/

/-- Base-32 height from the dimension and a side-length bit bound. -/
def height (n L : ℕ) : ℕ := 1 + (n*L).log2 / 5

theorem height_spec (n L : ℕ) :
    L*n ≤ 32^height n L ∧ height n L + 1 ≤ n*L + 2 := by
  have hs := Nat.log2_le_self (n*L)
  unfold height
  constructor
  · rw [Nat.mul_comm L n, show 32 = 2^5 by decide, ← Nat.pow_mul]
    rcases Nat.eq_zero_or_pos (n*L) with hz | hp
    · rw [hz]
      exact Nat.zero_le _
    · exact Nat.le_of_lt ((Nat.log2_lt (Nat.ne_of_gt hp)).mp (by omega))
  · omega

/-- With the explicit height schedule the prefactor is polynomial in
dimension and side bit width. The base in the exponential term is fixed. -/
theorem scheduled_bound {n L : ℕ}
    (run : Run p (Finset.range (height n L + 1)) n
      (IP.NestedCost.root n (prices p.G p.F 1 (height n L))) U cost)
    (hproper : ∀ i < height n L, U.val i = 1)
    (htop : U.val (height n L) ≤ ((2 : ℝ)^L)^n) :
    cost ≤ ((((n*L+2)*n : ℕ) : ℝ) + 1) * 2 *
      ((p.B.val : ℝ) * 3^(coefficient p.G p.F))^n := by
  have hs := height_spec n L
  have hB : 0 ≤ (p.B.val : ℝ) := by exact_mod_cast IP.NestedCost.nonneg p.B.ge
  refine (tree_bound run hs.1 hproper htop).trans ?_
  gcongr
  omega

end IPGeometry.Nested
