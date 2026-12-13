import IP.Recovery
import IP.Gaussian

/-!
# A fixed-dimensional family with large coordinate projections

Both coordinate implementations encounter many projected lattice values
on 2(x+y) = 2m+1. The oblique direction x+y would rule out this family
immediately. The lower bounds below count the candidate lists before
fiber checks, independently of the cost of processing one candidate.
-/

namespace IP.ProjectionSize

def oddSum (m : Nat) : System 2 :=
  [⟨fun _ => 2, 2*(m:Int)+1⟩, ⟨fun _ => -2, -(2*(m:Int)+1)⟩]

/-- The row-directed search sees the empty oblique interval for every
member of the same family, at every box radius. -/
theorem oblique_empty (m B : Nat) : (Oblique.bestPlan B (oddSum m)).interval.mass = 0 := by
  let hi : Row 2 := ⟨fun _ => 2, 2*(m:Int)+1⟩
  let lo : Row 2 := ⟨fun _ => -2, -(2*(m:Int)+1)⟩
  have hhi : hi ∈ oddSum m := List.mem_cons_self
  have hlo : lo ∈ oddSum m := .tail _ List.mem_cons_self
  have hs := Oblique.strip_count B (Oblique.slope hi) hhi hlo
    (fun _ => rfl) (fun _ => rfl) (show (0:Int) < 2 by decide) (show (-2:Int) < 0 by decide)
  have hb := Oblique.best_le_row (B := B) hhi (show (2:Int) ≠ 0 by decide)
  change _ ≤ ((2*(m:Int)+1) / 2 + (-(2*(m:Int)+1)) / 2 + 1).toNat at hs
  omega

/-- The dispatcher rejects at every radius before calling the center
test or a lower-dimensional solver, even when both always accept. -/
theorem reject_before_branch (base center : {k : Nat} → System k → Nat → Bool) (m B : Nat) :
    Oblique.decide (@base) (@center) (oddSum m) B = false := by
  have hm : ¬ (IntegralFiber.normalize (fun _ : Fin 2 => (2 : Int))).generator ∣ 2*(m:Int)+1 := by
    intro h
    obtain ⟨x,hx⟩ := (IntegralFiber.image_iff _ _).mpr h
    simp only [dot, show List.finRange 2 = [0,1] from rfl, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil] at hx
    omega
  obtain ⟨s,hs,hzero⟩ := IntegralFiber.choose_empty_equality _ _ [] B ⟨0, by decide⟩ hm
  change IntegralFiber.choose (oddSum m) B = some s at hs
  simp only [Oblique.decide, hs, IntegralFiber.Strip.run, hzero]

variable {m B : Nat} {z : Int}

theorem infeasible (m : Nat) (x : Point 2) : ¬ Feasible (oddSum m) x := by
  simp only [Feasible, oddSum, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, dot, show List.finRange 2 = [0,1] from rfl, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  omega

private def rows (m B : Nat) : List (Int × Int) :=
  [(2, 2*(m:Int)+1 - min (2 * -(B:Int)) (2*B)),
   (-2, -(2*(m:Int)+1) - min (-2 * -(B:Int)) (-2*B))]

private theorem gaussian_rows (m B : Nat) (i j : Fin 2) :
    Gaussian.project B (oddSum m) i [j] =
      rows m B ++ [(0, 2 * (2*(m:Int)+1) + 2 * -(2*(m:Int)+1))] := by
  rfl

private theorem nested_rows (m B : Nat) : Nested.projection B (oddSum m) = rows m B := by
  simp only [Nested.projection, oddSum, Nested.floorSum, Nested.tail,
    show List.finRange 1 = [0] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.add_zero, rows]

private theorem compatible_iff :
    Compatible (rows m B) z ↔ (2*z ≤ 2*(m:Int)+1+2*B ∧ m+1-(B:Int) ≤ z) := by
  simp [rows, Compatible]
  omega

theorem gaussian_iff (i j : Fin 2) :
    z ∈ Gaussian.candidates B (oddSum m) i [j] ↔ (m:Int)+1-B ≤ z ∧ z ≤ B := by
  rw [Gaussian.candidates, Slab.mem_values, Gaussian.support, clip_iff, gaussian_rows]
  have h : Compatible (rows m B ++ [(0, 2*(2*(m:Int)+1) + 2 * -(2*(m:Int)+1))]) z ↔
      Compatible (rows m B) z := by
    simp only [Compatible, List.forall_mem_append, List.forall_mem_singleton]
    exact ⟨And.left, fun t => ⟨t, by omega⟩⟩
  rw [h, compatible_iff]
  simp only [Slab.contains, full]
  omega

theorem nested_mem (h : Nat) (lo : (m:Int)+1-B ≤ z) (hi : z ≤ B) :
    z ∈ Nested.descend (Nested.projection B (oddSum m)) h (full B) := by
  rw [nested_rows, Nested.mem_descend (compatible_iff.mpr ⟨by omega, lo⟩)]
  simp only [Slab.contains, full]
  omega

private theorem length_lower (zs : List Int) (h : ∀ i : Nat, i ≤ m → (i:Int) ∈ zs) :
    m+1 ≤ zs.length := by
  induction m generalizing zs with
  | zero => exact List.length_pos_of_mem (h 0 (Nat.le_refl _))
  | succ m ih =>
    have hne := h (m+1) (Nat.le_refl _)
    have hs := ih (zs.erase ((m+1 : Nat) : Int)) (fun i hi =>
      (List.mem_erase_of_ne (by omega)).mpr (h i (by omega)))
    rw [List.length_erase_of_mem hne] at hs
    omega

theorem gaussian_length (hb : m+1 ≤ B) (i j : Fin 2) :
    m+2 ≤ (Gaussian.candidates B (oddSum m) i [j]).length := by
  apply length_lower
  intro k hk
  rw [gaussian_iff]
  omega

theorem nested_length (hb : m+1 ≤ B) (h : Nat) :
    m+2 ≤ (Nested.descend (Nested.projection B (oddSum m)) h (full B)).length := by
  apply length_lower
  intro k hk
  exact nested_mem h (by omega) (by omega)

/-- Neither center test accepts. The Gaussian root has positive weight,
and the exposure order always produces a list with at least m+2 entries. -/
theorem root_tests (hb : m+1 ≤ B) :
    Nested.certify B (oddSum m) = false ∧
    Gaussian.certify B (oddSum m) (List.finRange 2) = false ∧
    0 < Gaussian.weight (Gaussian.rootScale 2 B) B (oddSum m) (List.finRange 2) ∧
    ∃ i j, Gaussian.expose B (oddSum m) (List.finRange 2) = [i,j] ∧
      m+2 ≤ (Gaussian.candidates B (oddSum m) i [j]).length := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Bool.eq_false_iff.mpr fun h => infeasible m _ (Nested.certify_iff.mp h).1
  · apply Bool.eq_false_iff.mpr
    intro hc
    obtain ⟨x, hp, _⟩ := Gaussian.certify_sound hc
    exact infeasible m x hp
  · have pos (i j : Fin 2) : 0 < (Gaussian.support B (oddSum m) i [j]).mass := by
      have h := gaussian_length hb i j
      simp only [Gaussian.candidates, Slab.values, List.length_map, List.length_range] at h
      omega
    have h₁ : decide (0 < (Gaussian.support B (oddSum m) 0 [1]).mass) = true :=
      decide_eq_true (pos _ _)
    have h₂ : decide (0 < (Gaussian.support B (oddSum m) 1 [0]).mass) = true :=
      decide_eq_true (pos _ _)
    have eq : Gaussian.slabs B (oddSum m) (List.finRange 2) =
        [Gaussian.support B (oddSum m) 0 [1], Gaussian.support B (oddSum m) 1 [0]] := rfl
    simp only [Gaussian.weight, eq, List.all_cons, List.all_nil, h₁, h₂, Bool.and_true,
      Bool.toNat_true, Nat.one_mul, List.map_cons, List.map_nil, Gaussian.massProduct,
      Nat.mul_one, Gaussian.mass]
    exact Nat.mul_pos (Nat.add_pos_left (Nat.succ_pos _) _) (Nat.add_pos_left (Nat.succ_pos _) _)
  · have h := (Gaussian.expose_perm B (oddSum m) (List.finRange 2)).length_eq
    rw [List.length_finRange] at h
    cases he : Gaussian.expose B (oddSum m) (List.finRange 2) with
    | nil => simp [he] at h
    | cons i is =>
      rw [he, List.length_cons] at h
      obtain ⟨j, rfl⟩ := List.length_eq_one_iff.mp (show is.length = 1 by omega)
      exact ⟨i, j, rfl, gaussian_length hb i j⟩

theorem automatic_box (m : Nat) : bound (oddSum m) = (2*m+6)*(2*m+6)-1 := by
  simp only [bound, oddSum, Box.capacity, Box.radix_eq, size, show List.finRange 2 = [0,1]
    from rfl, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.mul_one]
  have h₁ : (2*(m:Int)+1).natAbs = 2*m+1 := by omega
  rw [Int.natAbs_neg, h₁]
  congr 2 <;> omega

theorem automatic_ge (m : Nat) : m+1 ≤ bound (oddSum m) := by
  rw [automatic_box]
  have := Nat.le_mul_of_pos_right (2*m+6) (show 0 < 2*m+6 by omega)
  omega

private theorem query_eq (m B : Nat) :
    Recovery.queryBits (oddSum m) B =
      18 + BitSize.bits B + 2 * BitSize.bits (2*m+1) := by
  have h₁ : (2*(m:Int)+1).natAbs = 2*m+1 := by omega
  simp only [Recovery.queryBits, Recovery.rowBits, oddSum, List.length_cons, List.length_nil,
    show List.finRange 2 = [0,1] from rfl, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil, Int.natAbs_neg, h₁]
  change 2 + 2 + BitSize.bits B + (BitSize.bits (2*m+1)+1+(3+(3+0))+
    (BitSize.bits (2*m+1)+1+(3+(3+0))+0)) = _
  omega

private theorem bits_le {x k : Nat} (hp : 0 < x) (hx : x < 2^k) : BitSize.bits x ≤ k :=
  (Nat.log2_lt (Nat.ne_of_gt hp)).mpr hx

private theorem rhs_bits (k : Nat) : BitSize.bits (2 * 2^k + 1) ≤ k+2 := by
  apply bits_le (Nat.succ_pos _)
  rw [Nat.pow_add]
  have := Nat.one_le_two_pow (n := k)
  omega

theorem query_small (k : Nat) : Recovery.queryBits (oddSum (2^k)) (2^k+1) ≤ 3*k+24 := by
  have hb : BitSize.bits (2^k+1) ≤ k+2 := by
    apply bits_le (Nat.succ_pos _)
    rw [Nat.pow_add]
    have := Nat.one_le_two_pow (n := k)
    omega
  rw [query_eq]
  have := rhs_bits k
  omega

theorem query_automatic (k : Nat) :
    Recovery.queryBits (oddSum (2^k)) (bound (oddSum (2^k))) ≤ 4*k+28 := by
  have hb : BitSize.bits (bound (oddSum (2^k))) ≤ 2*k+6 := by
    apply bits_le (Nat.lt_of_lt_of_le (Nat.succ_pos _) (automatic_ge _))
    rw [automatic_box, show 2*k+6 = (k+3)+(k+3) by omega, Nat.pow_add]
    have hi : 2*2^k+6 ≤ 2^(k+3) := by
      rw [Nat.pow_add]
      have := Nat.one_le_two_pow (n := k)
      omega
    have := Nat.mul_le_mul hi hi
    have := Nat.pow_pos (a := 2) (n := k+3) (by decide)
    have := Nat.mul_pos this this
    omega
  rw [query_eq]
  have := rhs_bits k
  omega

/-- Dimension two and linear binary payload suffice for exponential
candidate counts, including at the automatically computed radius. -/
theorem exponential_projection (k : Nat) :
    let m := 2^k
    let p := oddSum m
    let B := bound p
    (¬ ∃ x, Feasible p x) ∧ Recovery.queryBits p B ≤ 4*k+28 ∧
    (∀ i j, m+2 ≤ (Gaussian.candidates B p i [j]).length) ∧
    (∀ h, m+2 ≤ (Nested.descend (Nested.projection B p) h (full B)).length) := by
  exact ⟨fun ⟨x,h⟩ => infeasible _ x h, query_automatic k,
    gaussian_length (automatic_ge _), nested_length (automatic_ge _)⟩

end IP.ProjectionSize
