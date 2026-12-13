import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Simultaneous estimates on a finite grid

One sample is a uniform element of a finite type. A length-N sample is
a uniform function from Fin N to that type, allowing repetitions. The
conclusion bounds the number of failed sample strings. The proof uses the
product expansion of a finite sum, so independence of the tests on the
same sample string is unnecessary.
-/

open Finset Real
open scoped Classical

namespace IPGeometry.Sampling

variable {Ω I : Type*} [Fintype Ω] [Fintype I] {N : ℕ}

/-- The exact number of draws for reciprocal accuracy d, a family of
at most 2^w tests, and a joint failure budget of 2^(-k). -/
def draws (d w k : ℕ) := 64 * d^2 * (w+k+1)

noncomputable def mean (X : Ω → ℝ) : ℝ :=
  (∑ s, X s) / Fintype.card Ω

noncomputable def sample (X : Ω → ℝ) (ω : Fin N → Ω) : ℝ :=
  (∑ j, X (ω j)) / N

noncomputable def selected (E : Ω → Prop) := univ.filter E

theorem mem_selected {E : Ω → Prop} {x : Ω} : x ∈ selected E ↔ E x :=
  ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨mem_univ _,h⟩⟩

/-- Count tape failures without making membership computational. -/
def Rare (Ω : Type*) [Fintype Ω] (k : ℕ) (bad : Ω → Prop) : Prop :=
  (selected bad).card * 2^k ≤ Fintype.card Ω

private theorem centered_exp {X : Ω → ℝ} (h : ∑ s, X s = 0)
    (bounded : ∀ s, |X s| ≤ 4) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) :
    ∑ s, Real.exp (b/32 * X s) ≤ (Fintype.card Ω : ℝ) * Real.exp (b^2/64) := by
  have point (s : Ω) : Real.exp (b/32 * X s) ≤ Real.exp (b^2/64) + b/32 * X s := by
    have hs : |b/32 * X s| ≤ b/8 := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < b/32)]
      linarith only [mul_le_mul_of_nonneg_left (bounded s) (by positivity : 0 ≤ b/32)]
    have ht := sq_le_sq.mpr (hs.trans (le_abs_self _))
    have he := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le
      (hs.trans (by linarith : b/8 ≤ 1)))).2
    linarith only [he, ht, Real.add_one_le_exp (b^2/64)]
  refine (sum_le_sum (s := univ) fun s _ => point s).trans_eq ?_
  rw [sum_add_distrib, ← mul_sum, h, mul_zero, add_zero, sum_const, card_univ, nsmul_eq_mul]

private theorem experiment {X : Ω → ℝ} (h : ∑ s, X s = 0)
    (bounded : ∀ s, |X s| ≤ 4) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1) (N : ℕ) :
    ∑ ω : Fin N → Ω, Real.exp (b/32 * (∑ j, X (ω j)) - N * (b^2/64)) ≤
      (Fintype.card (Fin N → Ω) : ℝ) := by
  simp only [Real.exp_sub, ← sum_div, mul_sum, Real.exp_sum]
  rw [← Fintype.sum_pow (fun s => Real.exp (b/32 * X s)) N, div_le_iff₀ (Real.exp_pos _)]
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (centered_exp h bounded hb hu) _

/-- If some centered test exceeds b on the sample average, the
corresponding exponential is large. Summing over tests also pays
for the possibility of selecting the test after seeing the samples. -/
theorem simultaneous_upper (X : I → Ω → ℝ) (h : ∀ i, ∑ s, X i s = 0)
    (bounded : ∀ i s, |X i s| ≤ 4) {b : ℝ} (hb : 0 < b) (hu : b ≤ 1)
    {w k : ℕ} (size : Fintype.card I ≤ 2^w) (enough : ((w+k:ℕ) : ℝ) ≤ N * (b^2/64)) :
    Rare (Fin N → Ω) k (fun ω => ∃ i, N*b ≤ ∑ j, X i (ω j)) := by
  let event (ω : Fin N → Ω) : Prop := ∃ i, N*b ≤ ∑ j, X i (ω j)
  let bad := selected event
  let Z (i : I) (ω : Fin N → Ω) :=
    Real.exp (b/32 * (∑ j, X i (ω j)) - N*(b^2/64))
  have pos (i : I) (ω : Fin N → Ω) : 0 ≤ Z i ω := (Real.exp_pos _).le
  have point (ω) (hω : ω ∈ bad) : (2:ℝ)^(w+k) ≤ ∑ i, Z i ω := by
    obtain ⟨i,hi⟩ := mem_selected.mp hω
    refine le_trans ?_ (single_le_sum (f := fun l => Z l ω) (fun l _ => pos l ω) (mem_univ i))
    calc
      _ ≤ Real.exp 1 ^ (w+k) := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.add_one_le_exp 1]) _
      _ ≤ Z i ω := by
        rw [← Real.exp_nat_mul]
        apply Real.exp_le_exp.mpr
        linarith only [enough, mul_le_mul_of_nonneg_left hi hb.le]
  have total : (bad.card : ℝ) * 2^(w+k) ≤ (2:ℝ)^w * Fintype.card (Fin N → Ω) := by
    calc
      _ = ∑ _ω ∈ bad, (2:ℝ)^(w+k) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ ω ∈ bad, ∑ i, Z i ω := sum_le_sum point
      _ ≤ ∑ ω, ∑ i, Z i ω :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun ω _ _ => sum_nonneg fun i _ => pos i ω)
      _ = ∑ i, ∑ ω, Z i ω := sum_comm
      _ ≤ ∑ _i : I, (Fintype.card (Fin N → Ω) : ℝ) :=
        sum_le_sum fun i _ => experiment (h i) (bounded i) hb hu N
      _ ≤ _ := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast size) (by positivity)
  rw [pow_add, mul_left_comm] at total
  have done := le_of_mul_le_mul_left total (by positivity)
  change bad.card * 2^k ≤ Fintype.card (Fin N → Ω)
  exact_mod_cast done

theorem Rare.mono {k : ℕ} {E F : Ω → Prop} (h : Rare Ω k E) (sub : ∀ s, F s → E s) :
    Rare Ω k F := by
  apply le_trans _ h
  apply Nat.mul_le_mul_right
  apply card_le_card
  intro s hs
  exact mem_selected.mpr (sub _ (mem_selected.mp hs))

theorem draws_pos {d : ℕ} (hd : 0 < d) (w k : ℕ) : 0 < draws d w k := by
  unfold draws
  positivity

/-- Applying the one-sided estimate to both signs gives simultaneous
two-sided control. The same samples are used by every test. -/
theorem simultaneous (X : I → Ω → ℝ) (h : ∀ i, ∑ s, X i s = 0)
    (bounded : ∀ i s, |X i s| ≤ 4)
    {d w k : ℕ} (hd : 0 < d) (size : Fintype.card I ≤ 2^w) :
    Rare (Fin (draws d w k) → Ω) k (fun ω => ∃ i, 1/(d:ℝ) < |sample (X i) ω|) := by
  let Y : I × Bool → Ω → ℝ := fun p => match p.2 with
    | false => X p.1
    | true => fun s => -X p.1 s
  have hy (p : I × Bool) : ∑ s, Y p s = 0 := by
    rcases p with ⟨i, _ | _⟩ <;> simp [Y, sum_neg_distrib, h]
  have bd (p : I × Bool) (s) : |Y p s| ≤ 4 := by
    rcases p with ⟨i, _ | _⟩ <;> simpa [Y] using bounded i s
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have hw : Fintype.card (I × Bool) ≤ 2^(w+1) := by
    rw [Fintype.card_prod, Fintype.card_bool, pow_succ]
    exact Nat.mul_le_mul_right 2 size
  have hu : 1/(d:ℝ) ≤ 1 := (div_le_iff₀ hp).mpr (by rw [one_mul]; exact_mod_cast hd)
  have enough : ((w+1+k:ℕ) : ℝ) ≤ draws d w k * ((1/(d:ℝ))^2/64) := by
    unfold draws
    push_cast
    apply le_of_eq
    field_simp
    ring
  refine (simultaneous_upper Y hy bd (by positivity) hu hw enough).mono ?_
  rintro ω ⟨i,hi⟩
  have hn : (0:ℝ) < draws d w k := by exact_mod_cast draws_pos hd w k
  rw [sample, abs_div, abs_of_pos hn, lt_div_iff₀ hn, mul_comm] at hi
  rcases lt_abs.mp hi with hi | hi
  · exact ⟨(i,false), hi.le⟩
  · refine ⟨(i,true), ?_⟩
    simp only [Y, sum_neg_distrib]
    linarith

end IPGeometry.Sampling
