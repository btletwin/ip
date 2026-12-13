import IPGeometry.RationalCost
import Mathlib.Data.Rat.Floor

/-!
# Finite rational search for a closest translation

The zero translation bounds the cost of every minimizer. Regularization
bounds the Euclidean lengths of its residuals, and an inverse matrix
transfers this bound to integer coefficients. The reference search
enumerates the full box, whose size can grow with the basis entries.
-/

open IPGeometry.Forms IPGeometry.TorusGrid Finset

namespace IPGeometry.RationalCost

variable {m d p N : ℕ} {e : Module.Basis (Fin m) ℝ (Vec m)} {Q : Mat m}
    {A B R : Entries m}

def magnitude (A : Entries m) : ℕ := ⌈∑ i, ∑ j, |A i j|⌉₊

/-- A single bound works for every denominator p and every observation. -/
def boxRadius (d : ℕ) (A B : Entries m) : ℕ :=
  magnitude B * ((d*m + 1) * magnitude A)

private theorem magnitude_bound (A : Entries m) :
    (∑ i, ∑ j, |(A i j : ℝ)|) ≤ (magnitude A : ℝ) := by
  have h := (Rat.cast_le (K := ℝ)).mpr (Nat.le_ceil (∑ i, ∑ j, |A i j|))
  simpa only [Rat.cast_sum, Rat.cast_abs, Rat.cast_natCast, magnitude] using h

private theorem grid_bound (he : ∀ i j, e i j = (A i j : ℝ))
    (c : Fin m → Fin p) (j : Fin m) : |gridPoint e c j| ≤ (magnitude A : ℝ) := by
  have hp : 0 < p := Nat.zero_lt_of_lt (c j).isLt
  have ha (i : Fin m) : (p:ℝ)⁻¹ * (c i).val ≤ 1 := by
    rw [← div_eq_inv_mul, div_le_iff₀ (by positivity), one_mul]
    exact_mod_cast (c i).isLt.le
  simp only [gridPoint, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, mul_sum, he]
  refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum fun i _ => ?_) (magnitude_bound A))
  rw [← mul_assoc, abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ (p:ℝ)⁻¹ * (c i).val)]
  exact (mul_le_of_le_one_left (abs_nonneg _) (ha i)).trans
    (single_le_sum (f := fun k => |(A i k:ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ j))

private theorem residual_bound (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ)) (hr : Regular d Q)
    (c : Fin m → Fin p) {u : Vec m}
    (hle : eval Q u ≤ eval Q (gridPoint e c)) (j : Fin m) :
    |u j| ≤ (d:ℝ)*m*magnitude A := by
  have hu : u j ^ 2 ≤ energy u :=
    single_le_sum (f := fun i => u i ^ 2) (fun _ _ => sq_nonneg _) (mem_univ j)
  have hg : energy (gridPoint e c) ≤ (m:ℝ) * (magnitude A:ℝ)^2 := by
    have h := sum_le_sum (s := univ) fun i _ =>
      pow_le_pow_left₀ (abs_nonneg _) (grid_bound he c i) 2
    simpa only [energy, sq_abs, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  have hc := (div_le_iff₀' (by positivity : 0 < (d:ℝ)*m)).mp
    ((hr.lower u).trans (hle.trans ((hr.toTraced.eval_le_energy _).trans hg)))
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  refine (hu.trans hc).trans ?_
  have hh : (m:ℝ) ≤ (d:ℝ)*m := le_mul_of_one_le_left (by positivity) (by exact_mod_cast hd)
  rw [mul_pow, sq ((d:ℝ)*m), mul_assoc ((d:ℝ)*m)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (sq_nonneg _)) (by positivity)

/-- Every vector doing at least as well as the zero lattice point is
in the computed box. This includes all tied minimizers. -/
theorem coefficient_bound (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ))
    (hB : ∀ x i, e.equivFun x i = ∑ j, (B i j : ℝ)*x j) (hr : Regular d Q)
    (c : Fin m → Fin p) (z : Fin m → ℤ)
    (hle : eval Q (gridPoint e c - vector e z) ≤ eval Q (gridPoint e c)) :
    ∀ i, (z i).natAbs ≤ boxRadius d A B := by
  let r : ℝ := ((d:ℝ)*m+1)*magnitude A
  have hvec (j : Fin m) : |vector e z j| ≤ r := by
    have hu := residual_bound hm hd he hr c hle j
    rw [Pi.sub_apply] at hu
    unfold r
    rw [abs_le]
    constructor <;> linarith only [abs_le.mp hu,abs_le.mp (grid_bound he c j)]
  have hr' : 0 ≤ r := by unfold r; positivity
  intro i
  have hrepr : (z i : ℝ) = ∑ j, (B i j : ℝ) * vector e z j := by
    rw [← hB]
    change (z i : ℝ) = e.equivFun (e.equivFun.symm (fun k => (z k:ℝ))) i
    rw [e.equivFun.apply_symm_apply]
  have hi : (∑ j, |(B i j:ℝ)|) ≤ (magnitude B:ℝ) :=
    (single_le_sum (f := fun k => ∑ j, |(B k j:ℝ)|)
      (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (mem_univ i)).trans (magnitude_bound B)
  have hb : |(z i:ℝ)| ≤ (magnitude B:ℝ) * r := by
    rw [hrepr]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right hi hr'))
    rw [sum_mul]
    exact sum_le_sum fun j _ => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hvec j) (abs_nonneg _)
  unfold r at hb
  rw [← Int.cast_abs, ← Int.cast_natAbs] at hb
  unfold boxRadius
  exact_mod_cast hb

theorem nearest_in_box (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ))
    (hB : ∀ x i, e.equivFun x i = ∑ j, (B i j : ℝ)*x j)
    (hq : ∀ i j, Q i j = (R i j : ℝ)) (hr : Regular d Q) (c : Fin m → Fin p) :
    ∃ z : Fin m → ℤ, (∀ i, (z i).natAbs ≤ boxRadius d A B) ∧
      (cost A R c z:ℝ) = distanceSq (lattice e) Q (gridPoint e c) := by
  obtain ⟨z,hz⟩ := nearest_cost hm hd he hq hr c
  refine ⟨z,coefficient_bound hm hd he hB hr c z ?_,hz⟩
  rw [← cost_cast he hq, hz]
  simpa using distanceSq_le hr.toTraced (lattice e) (gridPoint e c) 0

abbrev CoeffBox (m K : ℕ) := Fin m → Fin (2*K+1)

def decode {K : ℕ} (u : CoeffBox m K) (i : Fin m) : ℤ := (u i).val - (K:ℤ)

theorem box_count (m K : ℕ) : Fintype.card (CoeffBox m K) = (2*K+1)^m := by
  simp [CoeffBox]

theorem decode_iff {K : ℕ} (z : Fin m → ℤ) :
    (∃ u : CoeffBox m K, decode u = z) ↔ ∀ i, (z i).natAbs ≤ K := by
  constructor
  · rintro ⟨u,rfl⟩ i
    have := (u i).isLt
    unfold decode
    omega
  · intro h
    let u : CoeffBox m K := fun i => ⟨(z i + K).toNat, by have := h i; omega⟩
    refine ⟨u,?_⟩
    funext i
    have := h i
    change ((z i + K).toNat : ℤ) - K = z i
    omega

/-- Exhaustive rational search over the coefficient box. -/
def minimum (d : ℕ) (A B R : Entries m) (c : Fin m → Fin p) : ℚ :=
  (univ : Finset (CoeffBox m (boxRadius d A B))).inf' univ_nonempty
    (fun u => cost A R c (decode u))

theorem minimum_spec (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ))
    (hB : ∀ x i, e.equivFun x i = ∑ j, (B i j : ℝ)*x j)
    (hq : ∀ i j, Q i j = (R i j : ℝ)) (hr : Regular d Q) (c : Fin m → Fin p) :
    (minimum d A B R c:ℝ) = distanceSq (lattice e) Q (gridPoint e c) := by
  apply le_antisymm
  · obtain ⟨z,hb,hz⟩ := nearest_in_box hm hd he hB hq hr c
    obtain ⟨u,rfl⟩ := (decode_iff z).mpr hb
    rw [← hz, Rat.cast_le]
    exact inf'_le (fun w => cost A R c (decode w)) (mem_univ u)
  · obtain ⟨u,_,hu⟩ := exists_mem_eq_inf'
      (show (univ : Finset (CoeffBox m (boxRadius d A B))).Nonempty from univ_nonempty)
      (fun w => cost A R c (decode w))
    rw [minimum, hu, cost_cast he hq]
    exact distanceSq_le hr.toTraced (lattice e) (gridPoint e c)
      ⟨vector e (decode u),AddMonoidHom.mem_range.mpr ⟨_,rfl⟩⟩

def empiricalCost (d : ℕ) (A B R : Entries m) (ω : Fin N → Fin m → Fin p) : ℚ :=
  (∑ k, minimum d A B R (ω k)) / N

theorem empiricalCost_spec (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ))
    (hB : ∀ x i, e.equivFun x i = ∑ j, (B i j : ℝ)*x j)
    (hq : ∀ i j, Q i j = (R i j : ℝ)) (hr : Regular d Q) (ω : Fin N → Fin m → Fin p) :
    (empiricalCost d A B R ω:ℝ) = empirical (lattice e) (fun k => gridPoint e (ω k)) Q := by
  simp only [empiricalCost,Rat.cast_div,Rat.cast_natCast,Rat.cast_sum,
    minimum_spec hm hd he hB hq hr,empirical,Sampling.sample]

end IPGeometry.RationalCost
