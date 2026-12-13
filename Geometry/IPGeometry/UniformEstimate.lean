import IPGeometry.FiniteEstimate
import IPGeometry.FormNet

/-!
# Uniform estimates of the shared lattice objective

The probability is taken over one string of independent uniform samples.
The universal quantifier over regularized forms is inside the success event.
All tests may therefore reuse the same string, even with adaptive choices.
-/

namespace IPGeometry.Forms

open Finset IPGeometry.Sampling

variable {m d : ℕ} {Ω : Type*} [Fintype Ω] [Nonempty Ω]

/-- The cost of any fixed residual is a linear function of the form.
A nearest residual at R bounds the objective for Q from above, also at ties. -/
structure Costs (X : Domain m d → Ω → ℝ) (F : Domain m d → ℝ) : Prop where
  grid : ∀ Q, Grid (X Q) (F Q) (1/d)
  compareGrid : ∀ Q R, (∀ v, eval Q.val v ≤ (1+1/(d:ℝ))*eval R.val v) →
    ∀ z, X Q z ≤ (1+1/(d:ℝ))*X R z
  compareHaar : ∀ Q R, (∀ v, eval Q.val v ≤ (1+1/(d:ℝ))*eval R.val v) →
    F Q ≤ (1+1/(d:ℝ))*F R

private theorem transfer {b t u x y : ℝ} (hb : 0 ≤ b) (hu : b ≤ 1/4)
    (ht : 0 ≤ t) (hx : x ≤ (1+b)*y) (hy : y ≤ (1+b)*x)
    (ht' : t ≤ (1+b)*u) (hu' : u ≤ (1+b)*t)
    (h : |y-u| ≤ 2*b*u) : |x-t| ≤ 6*b*t := by
  have pp : 0 < 1+b := by positivity
  have low : (1-6*b)*(1+b)^2 ≤ 1-2*b := by
    linarith only [hb, sq_nonneg b, show 0 ≤ b^3 by positivity]
  have high : (1+b)^2*(1+2*b) ≤ 1+6*b := by
    have hh : 2*b^2 + 5*b ≤ 2 := by nlinarith
    linarith only [mul_le_mul_of_nonneg_left hh hb]
  have h₁ : (1-6*b)*t ≤ x := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos pp)
    calc
      _ = ((1-6*b)*(1+b)^2)*t := by ring
      _ ≤ (1-2*b)*t := mul_le_mul_of_nonneg_right low ht
      _ ≤ (1-2*b)*((1+b)*u) :=
        mul_le_mul_of_nonneg_left ht' (by linarith)
      _ = (1+b)*((1-2*b)*u) := by ring
      _ ≤ (1+b)*y := mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp h).1]) pp.le
      _ ≤ (1+b)*((1+b)*x) := mul_le_mul_of_nonneg_left hy pp.le
      _ = _ := by ring
  have h₂ : x ≤ (1+6*b)*t := by
    calc
      _ ≤ (1+b)*y := hx
      _ ≤ (1+b)*((1+2*b)*u) :=
        mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp h).2]) pp.le
      _ ≤ (1+b)*((1+2*b)*((1+b)*t)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu' (by positivity)) pp.le
      _ = ((1+b)^2*(1+2*b))*t := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right high ht
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂]

theorem uniform_estimate {X : Domain m d → Ω → ℝ} {F : Domain m d → ℝ}
    (hm : 0 < m) (hd : 4 ≤ d) (cost : Costs X F) (k : ℕ) :
    Rare (Fin (draws d (bits m d) k) → Ω) k (fun ω =>
      ∃ Q, 6*(1/(d:ℝ))*F Q < |sample (X Q) ω - F Q|) := by
  have dp : 0 < d := by omega
  have reps (i : Code m d) : ∃ R : Domain m d, ∀ Q, code Q = i → code R = i := by
    by_cases hi : ∃ Q, code Q = i
    · obtain ⟨Q,hq⟩ := hi
      exact ⟨Q,fun _ _ => hq⟩
    · exact ⟨⟨_,regularize (trace_uniform hm) hm dp⟩, fun Q h => False.elim (hi ⟨Q,h⟩)⟩
  choose rep hrep using reps
  refine (finite_estimate (k := k) (X := X ∘ rep) (F := F ∘ rep) dp
    (code_card m d) (fun i => cost.grid (rep i))).mono ?_
  rintro ω ⟨Q,hfail⟩
  have cmp (P R : Domain m d) (hc : code P = code R) :
      sample (X P) ω ≤ (1+1/(d:ℝ))*sample (X R) ω := by
    rw [sample,sample, ← mul_div_assoc, mul_sum]
    exact div_le_div_of_nonneg_right
      (sum_le_sum fun j _ => cost.compareGrid P R (compare hm dp hc) (ω j)) (by positivity)
  have hr := hrep (code Q) Q rfl
  refine ⟨code Q,lt_of_not_ge fun hc => hfail.not_ge ?_⟩
  exact transfer (by positivity) (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd))
    (cost.grid Q).nonneg (cmp _ _ hr.symm) (cmp _ _ hr)
    (cost.compareHaar _ _ (compare hm dp hr.symm))
    (cost.compareHaar _ _ (compare hm dp hr)) hc

end IPGeometry.Forms
