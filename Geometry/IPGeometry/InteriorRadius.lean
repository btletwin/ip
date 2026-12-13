import IPGeometry.RelaxationSize

/-!
# An explicit inner ball for the half-unit relaxation

The scale is controlled by the header of the original bounded query.
The sum of absolute coefficients of any row is controlled by its row
payload. These two bounds multiply, so only seven additional bits are
needed to write the reciprocal radius.
-/

namespace IPGeometry.Relaxation

open IP IP.BitSize IP.Recovery
open IP.Gaussian (rootScale)

variable {n : ℕ} {q : IP.System n} {B : ℕ}

/-- Integer reciprocal of the guaranteed inner radius. -/
def denominator (q : IP.System n) (B : ℕ) : ℕ := 2^(queryBits q B + 6)

theorem denominator_bits (q : IP.System n) (B : ℕ) :
    bits (denominator q B) = queryBits q B + 7 := by
  rw [bits, denominator, Nat.log2_two_pow]

noncomputable def radius (q : IP.System n) (B : ℕ) : ℝ := 1 / (denominator q B : ℝ)

theorem radius_pos (q : IP.System n) (B : ℕ) : 0 < radius q B := by
  unfold radius denominator
  positivity

private def coeffBound (q : IP.System n) : ℕ := 2^(q.map rowBits).sum

private theorem coeffBound_ge (q : IP.System n) : 1 ≤ coeffBound q :=
  Nat.pow_pos (by decide)

private theorem entries_bound (r : IP.Row n) (is : List (Fin n)) :
    (is.map fun i => (r.a i).natAbs).sum + 1 ≤
      2^(is.map fun i => bits (r.a i).natAbs + 1).sum := by
  induction is with
  | nil => simp
  | cons i is ih =>
    have h : (r.a i).natAbs + 1 ≤ 2^bits (r.a i).natAbs := Nat.lt_log2_self
    have h' : (r.a i).natAbs + 1 ≤ 2^(bits (r.a i).natAbs + 1) :=
      h.trans (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
    have hm := Nat.mul_le_mul h' ih
    rw [Nat.succ_mul, Nat.mul_succ] at hm
    rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, Nat.pow_add]
    omega

private theorem row_norm {r : IP.Row n} (hr : r ∈ q) :
    (∑ i, |(r.a i : ℝ)|) ≤ (coeffBound q : ℝ) := by
  have hlen : rowBits r ≤ (q.map rowBits).sum := by
    induction q with
    | nil => cases hr
    | cons u us ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hr with rfl|h
      · exact Nat.le_add_right _ _
      · exact (ih h).trans (Nat.le_add_left _ _)
  have h' := entries_bound r (List.finRange n)
  have h : (∑ i, (r.a i).natAbs) ≤ coeffBound q := by
    have hv := (Nat.le_succ _).trans h'
    refine le_trans ?_ (hv.trans (Nat.pow_le_pow_right (by decide)
      ((Nat.le_add_left _ _).trans hlen)))
    simp [List.finRange, List.map_ofFn, List.sum_ofFn]
  simp_rw [← Int.cast_abs, ← Int.cast_natAbs]
  exact_mod_cast h

private theorem scale_bound (n B : ℕ) :
    rootScale n (B+1) ≤ 21 * 2^(bits n + bits B) := by
  have hb : B+1 ≤ 2^bits B := Nat.lt_log2_self
  have hn : n < 2^bits n := Nat.lt_log2_self
  have hm := Nat.mul_le_mul hn.le hb
  rw [← Nat.pow_add] at hm
  have h := Nat.mul_le_mul_left n (show B+1+1 ≤ (B+1)+(B+1) by omega)
  rw [Nat.mul_add n (B+1) (B+1)] at h
  have hp : 0 < 2^(bits n + bits B) := Nat.pow_pos (by decide)
  rw [rootScale, Nat.mul_assoc]
  omega

private theorem room (q : IP.System n) (B : ℕ) :
    2 * rootScale n (B+1) * coeffBound q ≤ denominator q B := by
  have h : bits n + bits B + (q.map rowBits).sum ≤ queryBits q B := by
    unfold queryBits
    omega
  calc
    _ ≤ 2 * (21 * 2^(bits n + bits B)) * coeffBound q := by
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale_bound _ _))
    _ = 42 * 2^(bits n + bits B + (q.map rowBits).sum) := by
      rw [coeffBound, Nat.pow_add _ _ (q.map rowBits).sum]
      ring
    _ ≤ 2^6 * 2^(queryBits q B) :=
      Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by decide) h)
    _ = denominator q B := by rw [denominator, Nat.mul_comm, ← Nat.pow_add]

private theorem margin (q : IP.System n) (B : ℕ) :
    (coeffBound q : ℝ) * radius q B ≤ 1 / (rootScale n (B+1) : ℝ) / 2 := by
  have hd : 0 < (rootScale n (B+1) : ℝ) := by
    exact_mod_cast (show 0 < rootScale n (B+1) from Nat.zero_lt_succ _)
  have hD : 0 < (denominator q B : ℝ) := by unfold denominator; positivity
  have h : 2 * (rootScale n (B+1) : ℝ) * coeffBound q ≤ denominator q B := by
    exact_mod_cast room q B
  rw [radius, ← mul_div_assoc, mul_one]
  field_simp
  linarith

private theorem side_sum_real (B : ℕ) (c : ℤ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ((side B c i).a j : ℝ)*x j) = (c : ℝ)*x i := by
  simp only [side]
  rw [Fintype.sum_eq_single i, Pi.single_eq_same]
  intro j h
  rw [Pi.single_eq_of_ne h, Int.cast_zero, zero_mul]

private theorem double_le {z t d : ℝ} (h : z ≤ t/d + 1/d/2) :
    2*z ≤ (2*t+1)/d := by
  rw [add_div, mul_div_assoc]
  linarith

private theorem mem_of_margin {y : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i, |y i| ≤ (B : ℝ)/rootScale n (B+1) + 1/(rootScale n (B+1) : ℝ)/2)
    (hr : ∀ r ∈ q, (∑ i, (r.a i : ℝ)*y i) ≤ (r.b : ℝ)/rootScale n (B+1) +
      1/(rootScale n (B+1) : ℝ)/2) :
    y ∈ body q B := by
  constructor
  · intro i
    rw [Nat.cast_add, Nat.cast_one, add_div]
    exact (hb i).trans (add_le_add le_rfl (half_le_self (by positivity)))
  · intro r he
    rw [enlargedRows, List.mem_append, List.mem_append] at he
    rcases he with h|h|h
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp h
      simp only [halfStep, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
        mul_assoc, ← Finset.mul_sum]
      exact double_le (hr u hu)
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      rw [side_sum_real]
      simp only [side, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
      exact double_le (abs_le.mp (hb i)).2
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
      rw [side_sum_real]
      simp only [side, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_neg,
        Int.cast_one, Int.cast_natCast]
      have h' := double_le ((neg_le_abs (y i)).trans (hb i))
      linarith

private theorem near_row {x y : EuclideanSpace ℝ (Fin n)} {r : IP.Row n}
    (hr : r ∈ q) (h : ∀ i, |y i - x i| ≤ radius q B) :
    (∑ i, (r.a i : ℝ)*y i) ≤ (∑ i, (r.a i : ℝ)*x i) +
      1/(rootScale n (B+1) : ℝ)/2 := by
  apply sub_le_iff_le_add'.mp
  rw [← Finset.sum_sub_distrib]
  refine le_trans ?_ ((mul_le_mul_of_nonneg_right (row_norm hr)
    (radius_pos q B).le).trans (margin q B))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_sub]
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)

/-- A uniform Euclidean ball about each original feasible real point in
the scaled coordinates of the enlarged query. -/
theorem closedBall_subset {x : EuclideanSpace ℝ (Fin n)}
    (hr : ∀ r ∈ q, (∑ i, (r.a i : ℝ)*x i) ≤ (r.b : ℝ))
    (hb : ∀ i, |x i| ≤ (B : ℝ)) :
    Metric.closedBall (scaledReal B x) (radius q B) ⊆ body q B := by
  intro y hy
  have h (i : Fin n) : |y i - scaledReal B x i| ≤ radius q B := by
    rw [← Real.dist_eq]
    exact (PiLp.dist_apply_le y (scaledReal B x) i).trans (Metric.mem_closedBall.mp hy)
  apply mem_of_margin
  · intro i
    have h₁ : |scaledReal B x i| ≤ (B : ℝ)/rootScale n (B+1) := by
      change |x i / rootScale n (B+1)| ≤ _
      rw [abs_div, abs_of_nonneg (show 0 ≤ (rootScale n (B+1) : ℝ) by positivity)]
      exact div_le_div_of_nonneg_right (hb i) (by positivity)
    have h₂ := (le_mul_of_one_le_left (radius_pos q B).le
      (show (1 : ℝ) ≤ coeffBound q by exact_mod_cast coeffBound_ge q)).trans (margin q B)
    exact (sub_le_iff_le_add'.mp ((abs_sub_abs_le_abs_sub _ _).trans (h i))).trans
      (add_le_add h₁ h₂)
  · intro r he
    refine (near_row he h).trans (add_le_add ?_ le_rfl)
    change (∑ i, (r.a i : ℝ) * (x i / rootScale n (B+1))) ≤ _
    simp only [← mul_div_assoc, ← Finset.sum_div]
    exact div_le_div_of_nonneg_right (hr r he) (by positivity)

/-- In particular the same explicit radius works around every scaled
integer solution, for all dimensions and all box radii. -/
theorem closedBall_of_feasible {x : IP.Point n} (hr : Feasible q x) (hb : InBox B x) :
    Metric.closedBall (QueryBody.scaled (B+1) x) (radius q B) ⊆ body q B := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (x i : ℝ))
  apply closedBall_subset (x := y)
  · intro r he
    have h : (dot r.a x : ℝ) ≤ r.b := by exact_mod_cast hr r he
    simpa [dot, List.finRange, List.map_ofFn, List.sum_ofFn, y] using h
  · intro i
    change |(x i : ℝ)| ≤ _
    rw [← Int.cast_abs, ← Int.cast_natAbs, Nat.cast_le]
    exact hb i

end IPGeometry.Relaxation
