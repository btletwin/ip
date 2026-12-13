import IPGeometry.QueryBody

/-!
# Half-unit relaxation of bounded integer queries

Double each integer row and add one to the right hand side, including
the coordinate bounds. At the scale for the coarse box of radius B+1,
the result has exactly the same integer solutions. Every feasible real
point of the original bounded problem lies strictly inside after scaling.
-/

namespace IPGeometry.Relaxation

open IP
open IP.Gaussian (rootScale)

variable {n : ℕ} {q : IP.System n} {B : ℕ}

def halfStep (r : IP.Row n) : IP.Row n := ⟨fun i => 2 * r.a i, 2 * r.b + 1⟩

def side (B : ℕ) (c : ℤ) (i : Fin n) : IP.Row n := ⟨Pi.single i c, 2 * (B : ℤ) + 1⟩

/-- The transformed system still has integer coefficients. -/
def enlargedRows (q : IP.System n) (B : ℕ) : IP.System n :=
  q.map halfStep ++ ((List.finRange n).map (side B 2) ++
    (List.finRange n).map (side B (-2)))

theorem length (q : IP.System n) (B : ℕ) :
    (enlargedRows q B).length = q.length + 2*n := by
  simp [enlargedRows, two_mul]

private theorem rows_iff (P : IP.Row n → Prop) :
    (∀ r ∈ enlargedRows q B, P r) ↔
      (∀ r ∈ q, P (halfStep r)) ∧
      (∀ i, P (side B 2 i)) ∧ ∀ i, P (side B (-2) i) := by
  rw [enlargedRows, List.forall_mem_append, List.forall_mem_append]
  simp [List.finRange, List.mem_ofFn]

private theorem dot_half (r : IP.Row n) (x : IP.Point n) :
    dot (halfStep r).a x = 2 * dot r.a x := by
  simp [dot, List.finRange, List.map_ofFn, List.sum_ofFn, halfStep,
    Finset.mul_sum, mul_assoc]

private theorem dot_side (B : ℕ) (c : ℤ) (i : Fin n) (x : IP.Point n) :
    dot (side B c i).a x = c * x i := by
  simp only [dot, List.finRange, List.map_ofFn, List.sum_ofFn, Function.comp_apply, side]
  rw [Fintype.sum_eq_single i, Pi.single_eq_same]
  intro j h
  rw [Pi.single_eq_of_ne h, zero_mul]

theorem feasible_iff {x : IP.Point n} :
    Feasible (enlargedRows q B) x ↔ Feasible q x ∧ InBox B x := by
  unfold Feasible
  rw [rows_iff]
  simp only [dot_half, dot_side]
  simp only [halfStep, side]
  constructor
  · rintro ⟨hr, hp, hm⟩
    constructor
    · intro r he
      have := hr r he
      omega
    · intro i
      have := hp i
      have := hm i
      omega
  · rintro ⟨hr, hx⟩
    refine ⟨?_, ?_, ?_⟩
    · intro r he
      have := hr r he
      omega
    · intro i
      have := hx i
      omega
    · intro i
      have := hx i
      omega

noncomputable section

/-- The extra coarse box determines the scale and never excludes a
solution of the half-unit relaxation. -/
def body (q : IP.System n) (B : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  QueryBody.body (enlargedRows q B) (B+1)

theorem compact (q : IP.System n) (B : ℕ) : IsCompact (body q B) :=
  QueryBody.compact _ _

theorem convex (q : IP.System n) (B : ℕ) : Convex ℝ (body q B) :=
  QueryBody.convex _ _

theorem mass (hn : (body q B).Nonempty) :
    1 ≤ wills (body q B) ∧ wills (body q B) < 2 :=
  QueryBody.mass hn

theorem scaled_mem_iff {x : IP.Point n} :
    QueryBody.scaled (B+1) x ∈ body q B ↔ Feasible q x ∧ InBox B x := by
  rw [body, QueryBody.scaled_mem_iff, feasible_iff]
  exact ⟨And.left, fun h => ⟨h, fun i => Nat.le_succ_of_le (h.2 i)⟩⟩

private theorem open_rows (q : IP.System n) (d : ℝ) :
    IsOpen {x : EuclideanSpace ℝ (Fin n) |
      ∀ r ∈ q, (∑ i, (r.a i : ℝ)*x i) < (r.b : ℝ) / d} := by
  induction q with
  | nil => simp
  | cons r q ih =>
    simp only [List.forall_mem_cons, Set.setOf_and]
    refine (isOpen_lt ?_ continuous_const).inter ih
    exact continuous_finset_sum _ fun i _ =>
      continuous_const.mul (PiLp.continuous_apply _ _ i)

private theorem strict_mem {x : EuclideanSpace ℝ (Fin n)}
    (hb : ∀ i, |x i| < (B : ℝ) / rootScale n B)
    (hr : ∀ r ∈ q, (∑ i, (r.a i : ℝ)*x i) < (r.b : ℝ) / rootScale n B) :
    x ∈ interior (QueryBody.body q B) := by
  let d := (rootScale n B : ℝ)
  let S := {y : EuclideanSpace ℝ (Fin n) |
    (∀ i, |y i| < (B : ℝ)/d) ∧
      ∀ r ∈ q, (∑ i, (r.a i : ℝ)*y i) < (r.b : ℝ) / d}
  refine mem_interior.mpr ⟨S, ?_, ?_, hb, hr⟩
  · exact fun _ hy => ⟨fun i => (hy.1 i).le, fun r h => (hy.2 r h).le⟩
  · unfold S
    rw [Set.setOf_and, Set.setOf_forall]
    refine IsOpen.inter (isOpen_iInter_of_finite fun i => ?_) (open_rows q d)
    exact isOpen_lt (PiLp.continuous_apply _ _ i).abs continuous_const

private theorem eval_side (B : ℕ) (c : ℤ) (i : Fin n)
    (x : EuclideanSpace ℝ (Fin n)) :
    (∑ j, ((side B c i).a j : ℝ)*x j) = (c : ℝ)*x i := by
  simp only [side]
  rw [Fintype.sum_eq_single i, Pi.single_eq_same]
  intro j h
  rw [Pi.single_eq_of_ne h, Int.cast_zero, zero_mul]

private theorem strict_rows {x : EuclideanSpace ℝ (Fin n)}
    (hr : ∀ r ∈ q, (∑ i, (r.a i : ℝ)*x i) ≤ (r.b : ℝ))
    (hb : ∀ i, |x i| ≤ (B : ℝ)) :
    ∀ r ∈ enlargedRows q B, (∑ i, (r.a i : ℝ)*x i) < (r.b : ℝ) := by
  rw [rows_iff]
  refine ⟨?_, ?_, ?_⟩
  · intro r he
    have h := hr r he
    simp only [halfStep, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one,
      mul_assoc, ← Finset.mul_sum]
    linarith
  · intro i
    rw [eval_side]
    simp only [side, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_natCast]
    linarith [(abs_le.mp (hb i)).2]
  · intro i
    rw [eval_side]
    simp only [side, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one, Int.cast_neg,
      Int.cast_natCast]
    linarith [(abs_le.mp (hb i)).1]

def scaledReal (B : ℕ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => x i / rootScale n (B+1))

/-- All feasible real points of the original bounded problem map into
the interior, including the boundary of a lower-dimensional relaxation. -/
theorem interior_of_real {x : EuclideanSpace ℝ (Fin n)}
    (hr : ∀ r ∈ q, (∑ i, (r.a i : ℝ)*x i) ≤ (r.b : ℝ))
    (hb : ∀ i, |x i| ≤ (B : ℝ)) :
    scaledReal B x ∈ interior (body q B) := by
  have hd : 0 < (rootScale n (B+1) : ℝ) := by
    exact_mod_cast (show 0 < rootScale n (B+1) from Nat.zero_lt_succ _)
  refine strict_mem ?_ ?_
  · intro i
    change |x i / rootScale n (B+1)| < _
    rw [abs_div, abs_of_pos hd, div_lt_div_iff_of_pos_right hd]
    exact (hb i).trans_lt (by simp)
  · intro r he
    change (∑ i, (r.a i : ℝ)*(x i / rootScale n (B+1))) < _
    simp only [← mul_div_assoc, ← Finset.sum_div, div_lt_div_iff_of_pos_right hd]
    exact strict_rows hr hb r he

theorem interior_of_feasible {x : IP.Point n} (hr : Feasible q x) (hb : InBox B x) :
    QueryBody.scaled (B+1) x ∈ interior (body q B) := by
  let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (fun i => (x i : ℝ))
  apply interior_of_real (x := y)
  · intro r he
    have h : (dot r.a x : ℝ) ≤ r.b := by exact_mod_cast hr r he
    simpa [dot, List.finRange, List.map_ofFn, List.sum_ofFn, y] using h
  · intro i
    change |(x i : ℝ)| ≤ _
    rw [← Int.cast_abs, ← Int.cast_natAbs, Nat.cast_le]
    exact hb i

end

end IPGeometry.Relaxation
