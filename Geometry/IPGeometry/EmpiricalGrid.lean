import IPGeometry.Empirical

/-!
# A finite rational search space for the empirical optimization

Round each entry down on a common grid. Restore trace one by putting
the sum of the diagonal rounding errors in the first diagonal entry.
The resulting Frobenius error fits in the contracted region of Appendix
A.2. A maximizer among regular grid forms therefore suffices.

The grid is much larger than the domain used in an efficient separation
method. Its cardinality below counts candidates. It does not include
the work of testing positive semidefiniteness or finding closest vectors.
-/

open Finset

namespace IPGeometry.Forms.EmpiricalGrid

def denominator (m d : ℕ) := 8*d*m^4
def count (m d : ℕ) := 2*denominator m d + m + 1
abbrev Code (m d : ℕ) := Fin m → Fin m → Fin (count m d)

def candidates (m d : ℕ) : Finset (Code m d) := univ

theorem cardinality (m d : ℕ) : Fintype.card (Code m d) = (count m d)^(m^2) := by
  simp only [Code, Fintype.card_fun, Fintype.card_fin, sq, pow_mul]

theorem candidate_count (m d : ℕ) : (candidates m d).card = (count m d)^(m^2) := by
  rw [candidates, card_univ, cardinality]

variable {m d N : ℕ}

/-- Decode a candidate using a single signed integer and the common
denominator at every position. -/
def rational (u : Code m d) (i j : Fin m) : ℚ :=
  mkRat ((u i j).val - (denominator m d : ℤ)) (denominator m d)

theorem denominator_pos (hm : 0 < m) (hd : 0 < d) : 0 < denominator m d := by
  unfold denominator
  positivity

theorem rational_size (hm : 0 < m) (hd : 0 < d) (u : Code m d) (i j : Fin m) :
    (rational u i j).num.natAbs ≤ denominator m d + m ∧
    (rational u i j).den ≤ denominator m d := by
  have hp := denominator_pos hm hd
  have hl := (u i j).isLt
  unfold count at hl
  have ha : ((u i j).val - (denominator m d : ℤ)).natAbs ≤ denominator m d + m := by omega
  let z : ℤ := (u i j).val - (denominator m d : ℤ)
  have he : rational u i j = (z:ℚ) / (denominator m d : ℚ) := Rat.mkRat_eq_div _ _
  obtain ⟨c,hz,hp'⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den z
    (show (denominator m d : ℤ) ≠ 0 by positivity)
  rw [Int.cast_natCast, ← he] at hz hp'
  have hc : 0 < c.natAbs := by
    have : c ≠ 0 := by intro h; rw [h,zero_mul] at hp'; omega
    omega
  rw [rational, Rat.den_mkRat, if_neg hp.ne']
  refine ⟨?_, Nat.div_le_self _ _⟩
  change (rational u i j).num.natAbs ≤ _
  change z.natAbs ≤ _ at ha
  rw [hz, Int.natAbs_mul] at ha
  exact (Nat.le_mul_of_pos_left _ hc).trans ha

noncomputable section

def form (u : Code m d) : Mat m := fun i j => rational u i j

private theorem form_entry (hm : 0 < m) (hd : 0 < d) (u : Code m d) (i j : Fin m) :
    form u i j * denominator m d = ((u i j).val:ℝ) - denominator m d := by
  have hp := denominator_pos hm hd
  rw [form, rational, Rat.mkRat_eq_div, Rat.cast_div, Rat.cast_natCast,
    Rat.cast_intCast, Int.cast_sub, Int.cast_natCast, Int.cast_natCast, div_mul_cancel₀ _ (by positivity)]

private def floorEntry (A : Mat m) (d : ℕ) (i j : Fin m) : ℕ :=
  ⌊(A i j + 1) * denominator m d⌋₊

private theorem floor_spec {A : Mat m} (ha : Traced A) (d : ℕ) (i j : Fin m) :
    (floorEntry A d i j:ℝ) ≤ (A i j + 1)*denominator m d ∧
    (A i j + 1)*denominator m d ≤ (floorEntry A d i j:ℝ) + 1 := by
  have h := (abs_le.mp (ha.entries i j)).1
  exact ⟨Nat.floor_le (mul_nonneg (by linarith) (by positivity)),(Nat.lt_floor_add_one _).le⟩

private theorem diagonal {A : Mat m} (ha : Traced A) (d : ℕ) :
    (∑ i, floorEntry A d i i) ≤ (m+1)*denominator m d ∧
    (m+1)*denominator m d ≤ (∑ i, floorEntry A d i i) + m := by
  have h₁ := sum_le_sum (s := univ) fun i _ => (floor_spec ha d i i).1
  have h₂ := sum_le_sum (s := univ) fun i _ => (floor_spec ha d i i).2
  simp only [← sum_mul, sum_add_distrib, ha.trace, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← Nat.cast_sum, add_comm (1:ℝ)] at h₁ h₂
  exact_mod_cast And.intro h₁ h₂

/-- Rounding keeps symmetry and restores the trace exactly. This
statement only uses that the center is a trace-one positive form. -/
theorem rounding {A : Mat m} (hm : 0 < m) (hd : 0 < d) (ha : Traced A) :
    ∃ u : Code m d, (∀ i j, form u i j = form u j i) ∧ (∑ i, form u i i) = 1 ∧
      ∀ i j, |form u i j - A i j| ≤ ((m:ℝ)+1) / denominator m d := by
  let P := denominator m d
  have hp : 0 < (P:ℝ) := by exact_mod_cast denominator_pos hm hd
  let g := (m+1)*P - ∑ i, floorEntry A d i i
  obtain ⟨h₁,h₂⟩ := diagonal ha d
  have hg : g ≤ m := by unfold g P; omega
  let o : Fin m := ⟨0,hm⟩
  let fix : Fin m → Fin m → ℕ := Pi.single o (Pi.single o g)
  have fix_le (i j) : fix i j ≤ m := by
    by_cases hi : i = o
    · by_cases hj : j = o
      · simpa [fix,hi,hj] using hg
      · simp [fix,hi,Pi.single_eq_of_ne hj]
    · simp [fix,Pi.single_eq_of_ne hi]
  have fix_symm (i j) : fix i j = fix j i := by
    by_cases hi : i = o
    · by_cases hj : j = o
      · rw [hi,hj]
      · simp [fix,hi,Pi.single_eq_of_ne hj]
    · by_cases hj : j = o
      · simp [fix,hj,Pi.single_eq_of_ne hi]
      · simp [fix,Pi.single_eq_of_ne hi,Pi.single_eq_of_ne hj]
  have fit (i j) : floorEntry A d i j + fix i j < count m d := by
    have h : (floorEntry A d i j:ℝ) ≤ 2*(P:ℝ) :=
      (floor_spec ha d i j).1.trans (mul_le_mul_of_nonneg_right
        (by linarith only [(abs_le.mp (ha.entries i j)).2]) hp.le)
    have h' : floorEntry A d i j ≤ 2*P := by exact_mod_cast h
    exact Nat.lt_succ_of_le (Nat.add_le_add h' (fix_le i j))
  let u : Code m d := fun i j => ⟨_,fit i j⟩
  refine ⟨u,?_,?_,?_⟩
  · intro i j
    have he : (u i j).val = (u j i).val := by
      change floorEntry A d i j + fix i j = floorEntry A d j i + fix j i
      rw [floorEntry, floorEntry, ha.symmetric i j, fix_symm]
    exact congrArg (fun z => ((mkRat ((z:ℕ) - (P:ℤ)) P : ℚ):ℝ)) he
  · have hs : (∑ i, (u i i).val) = (m+1)*P := by
      change (∑ i, (floorEntry A d i i + fix i i)) = _
      have hh : (∑ i, fix i i) = g := by
        rw [Fintype.sum_eq_single o]
        · simp [fix]
        · intro i hi
          simp [fix, Pi.single_eq_of_ne hi]
      rw [sum_add_distrib, hh]
      exact Nat.add_sub_of_le h₁
    apply mul_right_cancel₀ hp.ne'
    change (∑ i, form u i i) * denominator m d = (1:ℝ) * denominator m d
    rw [sum_mul]
    simp_rw [form_entry hm hd]
    rw [sum_sub_distrib, ← Nat.cast_sum, hs, sum_const, card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    unfold P
    push_cast
    ring
  · intro i j
    rw [le_div_iff₀ hp, ← abs_of_pos hp, ← abs_mul, sub_mul]
    have he : form u i j * P =
        (floorEntry A d i j:ℝ) + (fix i j:ℝ) - P := by
      rw [show P = denominator m d from rfl, form_entry hm hd, ← Nat.cast_add]
    rw [he, abs_le]
    have hh := floor_spec ha d i j
    have hl : (fix i j:ℝ) ≤ m := by exact_mod_cast fix_le i j
    unfold P
    constructor <;> linarith only [hh.1, hh.2, hl, Nat.cast_nonneg (α := ℝ) (fix i j),
      Nat.cast_nonneg (α := ℝ) m]

theorem in_ball {A : Mat m} (hm : 0 < m) (hd : 0 < d) (ha : Traced A) :
    ∃ u : Code m d, ∃ E : Mat m, form u = A + E ∧
      (∀ i j, E i j = E j i) ∧ (∑ i, E i i) = 0 ∧
      frobSq E ≤ ((1/(d:ℝ))/(4*(m:ℝ)^2))^2 := by
  obtain ⟨u,hs,ht,hclose⟩ := rounding hm hd ha
  refine ⟨u,form u - A,(add_sub_cancel _ _).symm,?_,?_,?_⟩
  · intro i j
    simp only [Pi.sub_apply, hs i j, ha.symmetric i j]
  · simp only [Pi.sub_apply, sum_sub_distrib, ht, ha.trace, sub_self]
  · let gap := ((m:ℝ)+1) / denominator m d
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have hgap : m * gap ≤ (1/(d:ℝ))/(4*(m:ℝ)^2) := by
      calc
        _ ≤ m * (2*(m:ℝ) / denominator m d) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (by linarith) (by positivity))
            (by positivity)
        _ = _ := by unfold denominator; push_cast; field_simp; ring
    calc
      _ ≤ ∑ _i : Fin m, ∑ _j : Fin m, gap^2 :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => by
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hclose i j) 2
      _ = (m * gap)^2 := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ _ := pow_le_pow_left₀ (by unfold gap; positivity) hgap _

variable (M : AddSubgroup (Vec m)) (ω : Fin N → Vec m)

private theorem near_ball (hm : 0 < m) (hd : 4 ≤ d) :
    ∃ A : Mat m, ∀ E : Mat m, (∀ i j, E i j = E j i) → (∑ i, E i i) = 0 →
      frobSq E ≤ ((1/(d:ℝ))/(4*(m:ℝ)^2))^2 →
      Regular d (A+E) ∧ optimum M ω {P | Regular d P} ≤
        empirical M ω (A+E) + (1/(d:ℝ)) * empirical M ω (uniform m) := by
  have hd' : 0 < d := by omega
  have hb : 1/(d:ℝ) ≤ 1 := div_le_self zero_le_one (by exact_mod_cast hd')
  rcases (empirical_nonneg M ω (trace_uniform hm)).eq_or_lt with hv | hv
  · refine ⟨uniform m,?_⟩
    intro E hs ht he
    have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
    have ha : (1/(d:ℝ))/(4*(m:ℝ)^2) ≤ 1/(2*m) :=
      (div_le_div_of_nonneg_right hb (by positivity : (0:ℝ) ≤ 4*(m:ℝ)^2)).trans
        (one_div_le_one_div_of_le (by positivity) (by nlinarith))
    have hr := regular_ball hm (by omega : 2 ≤ d) hs ht
      (he.trans (pow_le_pow_left₀ (by positivity) ha _))
    refine ⟨hr,(regular_interval M ω hm hd').2.trans ?_⟩
    rw [← hv,mul_zero,mul_zero,add_zero]
    exact empirical_nonneg M ω hr.toTraced
  · exact contracted_ball M ω hm (by omega) (by positivity) hb hv

/-- The grid contains a regular form in the additive error budget.
This includes samples where the reference value is zero. -/
theorem exists_near (hm : 0 < m) (hd : 4 ≤ d) :
    ∃ u : Code m d, Regular d (form u) ∧ optimum M ω {P | Regular d P} ≤
      empirical M ω (form u) + (1/(d:ℝ)) * empirical M ω (uniform m) := by
  obtain ⟨A,hA⟩ := near_ball M ω hm hd
  have h₀ : Regular d A := by
    have hh := (hA 0 (fun i j => rfl) (by simp)
      (by simpa [frobSq] using sq_nonneg ((1/(d:ℝ))/(4*(m:ℝ)^2)))).1
    simpa using hh
  obtain ⟨u,E,hu,hs,ht,he⟩ := in_ball hm (by omega : 0 < d) h₀.toTraced
  exact ⟨u,hu.symm ▸ hA E hs ht he⟩

/-- An exact finite maximum over regular grid candidates. The guarantee
compares its value with the supremum over all real regular forms. -/
theorem maximum (hm : 0 < m) (hd : 4 ≤ d) :
    ∃ u : Code m d, Regular d (form u) ∧
      (∀ w : Code m d, Regular d (form w) → empirical M ω (form w) ≤ empirical M ω (form u)) ∧
      optimum M ω {P | Regular d P} ≤ empirical M ω (form u) + empirical M ω (uniform m)/d ∧
      (1-1/(d:ℝ)) * optimum M ω {P | Regular d P} ≤ empirical M ω (form u) := by
  classical
  obtain ⟨v,hv,he⟩ := exists_near M ω hm hd
  let S := (candidates m d).filter (fun u => Regular d (form u))
  have hmem (w : Code m d) : w ∈ S ↔ Regular d (form w) := by simp [S,candidates]
  have hv' := (hmem v).mpr hv
  obtain ⟨u,hu,hbest⟩ := S.exists_max_image (fun w => empirical M ω (form w)) ⟨v,hv'⟩
  have h := he.trans (add_le_add_right (hbest v hv') _)
  refine ⟨u,(hmem u).mp hu,fun w hw => hbest w ((hmem w).mpr hw),?_,
    additive_relative M ω hm (by omega) (by positivity) h⟩
  simpa only [one_div, div_eq_inv_mul, mul_one] using h

/-- With rational observations and lattice coordinates, a maximizing
form also has rational empirical value. -/
theorem value_rational (hm : 0 < m) (hd : 0 < d) (hM : IsClosed (M : Set (Vec m)))
    (hcoord : ∀ y : M, ∀ i, ∃ r : ℚ, (r:ℝ) = y.val i)
    (hω : ∀ k i, ∃ r : ℚ, (r:ℝ) = ω k i)
    {u : Code m d} (hu : Regular d (form u)) :
    ∃ r : ℚ, (r:ℝ) = empirical M ω (form u) := by
  choose y hy using fun k => nearest_exists M hm hd hM hu (ω k)
  choose w hw using hω
  choose z hz using hcoord
  let x (k : Fin N) (i : Fin m) := w k i - z (y k) i
  refine ⟨(∑ k, ∑ i, ∑ j, rational u i j * x k i * x k j) / N,?_⟩
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_sum, Rat.cast_mul, x, Rat.cast_sub,
    hw, hz, empirical, Sampling.sample, hy, eval, form, Pi.sub_apply]

theorem rational_maximum (hm : 0 < m) (hd : 4 ≤ d) (hM : IsClosed (M : Set (Vec m)))
    (hcoord : ∀ y : M, ∀ i, ∃ r : ℚ, (r:ℝ) = y.val i)
    (hω : ∀ k i, ∃ r : ℚ, (r:ℝ) = ω k i) :
    ∃ u : Code m d, ∃ r : ℚ, Regular d (form u) ∧ (r:ℝ) = empirical M ω (form u) ∧
      (∀ w : Code m d, Regular d (form w) → empirical M ω (form w) ≤ (r:ℝ)) ∧
      optimum M ω {P | Regular d P} ≤ (r:ℝ) + empirical M ω (uniform m)/d ∧
      (1-1/(d:ℝ)) * optimum M ω {P | Regular d P} ≤ (r:ℝ) := by
  obtain ⟨u,hu,hbest,ha,hr⟩ := maximum M ω hm hd
  obtain ⟨r,he⟩ := value_rational M ω hm (by omega) hM hcoord hω hu
  exact ⟨u,r,hu,he,he.symm ▸ hbest,he.symm ▸ ha,he.symm ▸ hr⟩

end
end IPGeometry.Forms.EmpiricalGrid
