import IPGeometry.Sampling

/-!
# From grid concentration to uniform relative error

Only finitely many representative forms are tested. On every sample
where they pass, all nearby forms pass as well. The pointwise and
integrated comparisons are used in the same direction.
-/

open Finset
noncomputable section
namespace IPGeometry.Sampling

variable {Ω I : Type*} [Fintype Ω] [Nonempty Ω] [Fintype I] {d w k N : ℕ}

/-- Both approximation and sampling error are measured relative to
the continuous objective F, including when its value is zero. -/
structure Grid (X : Ω → ℝ) (F b : ℝ) : Prop where
  range : ∀ x, 0 ≤ X x ∧ X x ≤ 4*F
  bias : |mean X - F| ≤ b*F

variable {X : Ω → ℝ} {F b : ℝ}

def normalized (X : Ω → ℝ) (F : ℝ) (s : Ω) := (X s - mean X) / F

theorem Grid.nonneg (g : Grid X F b) : 0 ≤ F := by
  obtain ⟨s⟩ := (inferInstance : Nonempty Ω)
  linarith only [(g.range s).1, (g.range s).2]

theorem centered (X : Ω → ℝ) (F : ℝ) : ∑ s, normalized X F s = 0 := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := by positivity
  simp only [normalized, ← sum_div, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, mean,
    mul_div_cancel_left₀ _ h, sub_self, zero_div]

theorem Grid.bounded (g : Grid X F b) (s : Ω) : |normalized X F s| ≤ 4 := by
  rcases g.nonneg.eq_or_lt with he | hf
  · simp [normalized, ← he]
  have m₀ : 0 ≤ mean X := div_nonneg (sum_nonneg fun t _ => (g.range t).1) (by positivity)
  have m₁ : mean X ≤ 4*F := by
    apply (div_le_iff₀ (by positivity : (0:ℝ) < Fintype.card Ω)).mpr
    refine (sum_le_sum (s := univ) fun t _ => (g.range t).2).trans_eq ?_
    rw [sum_const, card_univ, nsmul_eq_mul, mul_comm]
  rw [normalized, abs_div, abs_of_pos hf, div_le_iff₀ hf, abs_le]
  constructor <;> linarith only [m₀,m₁,(g.range s).1,(g.range s).2]

theorem Grid.estimate {ω : Fin N → Ω} (g : Grid X F b) (hn : 0 < N)
    (sampled : |sample (normalized X F) ω| ≤ b) :
    |sample X ω - F| ≤ 2*b*F := by
  rcases g.nonneg.eq_or_lt with he | hf
  · have hz : X = fun _ => 0 := by
      ext s
      linarith only [he,(g.range s).1,(g.range s).2]
    simp [sample, hz, ← he]
  have eq : sample (normalized X F) ω = (sample X ω - mean X) / F := by
    simp only [sample, normalized, ← sum_div, sum_sub_distrib, sum_const, card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hp : (N : ℝ) ≠ 0 := by positivity
    field_simp
  rw [eq, abs_div, abs_of_pos hf, div_le_iff₀ hf] at sampled
  exact (abs_sub_le (sample X ω) (mean X) F).trans
    ((add_le_add sampled g.bias).trans_eq (by ring))

theorem finite_estimate {X : I → Ω → ℝ} {F : I → ℝ}
    (hd : 0 < d) (size : Fintype.card I ≤ 2^w)
    (grid : ∀ i, Grid (X i) (F i) (1/d)) :
    Rare (Fin (draws d w k) → Ω) k
      (fun ω => ∃ i, 2*(1/d)*F i < |sample (X i) ω - F i|) := by
  refine (simultaneous (fun i => normalized (X i) (F i))
    (fun i => centered _ _) (fun i => (grid i).bounded) hd size).mono ?_
  rintro ω ⟨i,hi⟩
  exact ⟨i, lt_of_not_ge fun h => (not_lt_of_ge ((grid i).estimate (draws_pos hd w k) h)) hi⟩

end IPGeometry.Sampling
