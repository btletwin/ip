import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Outward dyadic rounding of the Gram form

The executable coefficients are integral multiples of the chosen mesh.
We bound the error on every real vector. Applying the theorem only to
vectors in the hidden space allows the Gram form to be singular elsewhere.
-/

namespace IPGeometry.Rounding

variable {n : ℕ}

noncomputable def mesh (k : ℕ) : ℝ := 1 / 2^k

def numerator (k : ℕ) (a : ℚ) : ℤ := ⌊a * 2^k⌋

def approx (k : ℕ) (a : ℚ) : ℚ := (numerator k a : ℚ) / 2^k

theorem approx_spec (k : ℕ) (a : ℚ) :
    |(approx k a : ℝ) - a| ≤ mesh k := by
  have h₁ : (numerator k a : ℝ) ≤ (a:ℝ) * 2^k := by
    have h : (numerator k a : ℚ) ≤ a * 2^k := Int.floor_le _
    exact_mod_cast h
  have h₂ : (a:ℝ) * 2^k < (numerator k a : ℝ) + 1 := by
    have h : a * 2^k < (numerator k a : ℚ) + 1 := Int.lt_floor_add_one _
    exact_mod_cast h
  have hp : 0 < (2:ℝ)^k := by positivity
  rw [approx, mesh, abs_le]
  push_cast
  constructor
  · rw [le_sub_iff_add_le, ← neg_div, le_div_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [h₂]
  · rw [sub_le_iff_le_add, div_le_iff₀ hp, add_mul, div_mul_cancel₀ _ hp.ne']
    linarith only [h₁]

noncomputable def energy (x : Fin n → ℝ) := ∑ i, x i ^ 2

noncomputable def form (G : Fin n → Fin n → ℚ) (x : Fin n → ℝ) :=
  ∑ i, ∑ j, (G i j : ℝ) * x i * x j

def quantize (k : ℕ) (G : Fin n → Fin n → ℚ) (i j : Fin n) := approx k (G i j)

/-- The multiple of the identity is stored separately. -/
noncomputable def outward (k : ℕ) (G : Fin n → Fin n → ℚ) (x : Fin n → ℝ) :=
  form (quantize k G) x + n * mesh k * energy x

theorem error (k : ℕ) (G : Fin n → Fin n → ℚ) (x : Fin n → ℝ) :
    |form (quantize k G) x - form G x| ≤ n * mesh k * energy x := by
  have hp : 0 ≤ mesh k := by unfold mesh; positivity
  have h (i j : Fin n) :
      |(quantize k G i j : ℝ) * x i * x j - (G i j : ℝ) * x i * x j| ≤
        mesh k / 2 * (x i ^ 2 + x j ^ 2) := by
    rw [← sub_mul, ← sub_mul, abs_mul, abs_mul, mul_assoc]
    refine (mul_le_mul_of_nonneg_right (approx_spec k (G i j)) (by positivity :
      0 ≤ |x i| * |x j|)).trans ?_
    have hh := sq_nonneg (|x i| - |x j|)
    rw [sub_sq, sq_abs, sq_abs] at hh
    linarith only [mul_le_mul_of_nonneg_left hh hp]
  have aux : ∑ i : Fin n, ∑ j : Fin n, mesh k / 2 * (x i ^ 2 + x j ^ 2) =
      (n : ℝ) * mesh k * energy x := by
    simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, energy]
    ring
  rw [← aux, form, form, ← Finset.sum_sub_distrib]
  apply le_trans (Finset.abs_sum_le_sum_abs _ _)
  apply Finset.sum_le_sum
  intro i _
  rw [← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => h i j)

/-- Directional form of G₁ ≤ G' ≤ (1 + q²/n) G₁, with the mesh from §6.2. -/
theorem sandwich (k : ℕ) (G : Fin n → Fin n → ℚ) (x : Fin n → ℝ)
    {q σ : ℝ} (hn : 0 < n) (hmin : σ^2 * energy x ≤ form G x)
    (hgrid : mesh k ≤ q^2 * σ^2 / (4 * (n:ℝ)^2)) :
    form G x ≤ outward k G x ∧ outward k G x ≤ (1 + q^2 / n) * form G x := by
  obtain ⟨lo,hi⟩ := abs_le.mp (error k G x)
  have he : 0 ≤ energy x := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hp : 0 < (n:ℝ) := by positivity
  have hu := mul_le_mul_of_nonneg_right ((le_div_iff₀ (by positivity)).mp hgrid) he
  have hv := mul_le_mul_of_nonneg_left hmin (sq_nonneg q)
  have hm := mul_nonneg (show 0 ≤ mesh k by unfold mesh; positivity)
    (mul_nonneg (sq_nonneg (n:ℝ)) he)
  unfold outward
  refine ⟨by linarith only [lo], ?_⟩
  rw [add_mul, one_mul, div_mul_eq_mul_div, ← sub_le_iff_le_add', le_div_iff₀ hp]
  linarith only [hu, hv, hm, mul_le_mul_of_nonneg_right hi hp.le]

end IPGeometry.Rounding
