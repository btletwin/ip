import IP.Basic

/-! Integer intervals and clipping shared by the projection solvers. -/

namespace IP

/-- Integer interval, possibly empty. -/
structure Slab where
  lo : Int
  hi : Int
  deriving Repr

def Slab.contains (s : Slab) (z : Int) : Prop := s.lo ≤ z ∧ z ≤ s.hi

def Slab.mass (s : Slab) : Nat := (s.hi + 1 - s.lo).toNat

def Slab.values (s : Slab) : List Int :=
  (List.range s.mass).map fun (k : Nat) => s.lo + k

@[simp] theorem Slab.mem_values {s : Slab} {z : Int} :
    z ∈ s.values ↔ s.contains z := by
  simp only [values, List.mem_map, List.mem_range, contains, mass]
  constructor
  · rintro ⟨k, hk, rfl⟩
    omega
  · intro hz
    exact ⟨(z - s.lo).toNat, by omega, by omega⟩

def full (B : Nat) : Slab := ⟨-(B : Int), B⟩

theorem in_full {B : Nat} {z : Int} :
    (full B).contains z ↔ z.natAbs ≤ B := by
  simp only [full, Slab.contains]
  omega

def Compatible (rows : List (Int × Int)) (z : Int) : Prop :=
  ∀ r ∈ rows, r.1 * z ≤ r.2

/-- Intersect upper bounds after orienting every nonconstant row in the same
direction. Only strictly positive divisors are used. -/
private def cap (rows : List (Int × Int)) (u : Int) : Int :=
  ((rows.filter fun r => decide (0 < r.1)).map fun r => r.2 / r.1).foldr min u

private theorem le_cap {rows : List (Int × Int)} {z u : Int} :
    z ≤ cap rows u ↔ z ≤ u ∧ ∀ r ∈ rows, 0 < r.1 → r.1 * z ≤ r.2 := by
  have h (xs : List Int) : z ≤ xs.foldr min u ↔ z ≤ u ∧ ∀ x ∈ xs, z ≤ x := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      simp only [List.foldr_cons, Int.le_min, ih, List.forall_mem_cons]
      grind
  rw [cap, h]
  simp only [List.forall_mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hu, hz⟩
    refine ⟨hu, fun r hr hp => ?_⟩
    rw [Int.mul_comm]
    exact (Int.le_ediv_iff_mul_le hp).mp (hz r ⟨hr, hp⟩)
  · rintro ⟨hu, hz⟩
    refine ⟨hu, fun r hr => (Int.le_ediv_iff_mul_le hr.2).mpr ?_⟩
    rw [Int.mul_comm]
    exact hz r hr.1 hr.2


/-- Cut the upper endpoint below the lower one for each impossible constant row. -/
private def capConstants (rows : List (Int × Int)) (lo hi : Int) : Int :=
  (rows.filter fun r => decide (r.1 = 0 ∧ r.2 < 0)).foldr (fun _ u => min (lo - 1) u) hi

private theorem capConstants_le (rows : List (Int × Int)) (lo hi : Int) :
    capConstants rows lo hi ≤ hi := by
  unfold capConstants
  induction List.filter _ rows with
  | nil => exact Int.le_refl _
  | cons _ _ ih => exact Int.le_trans (Int.min_le_right _ _) ih

private theorem constants {rows : List (Int × Int)} {lo hi z : Int} (h : lo ≤ z) :
    z ≤ capConstants rows lo hi ↔ z ≤ hi ∧ ∀ r ∈ rows, r.1 = 0 → 0 ≤ r.2 := by
  induction rows with
  | nil => simp [capConstants]
  | cons r rs ih =>
    by_cases hr : r.1 = 0 ∧ r.2 < 0
    · simp only [capConstants, List.filter_cons_of_pos (p := fun r : Int × Int =>
        decide (r.1 = 0 ∧ r.2 < 0)) (a := r) (decide_eq_true hr), List.foldr_cons,
        Int.le_min, List.forall_mem_cons]
      grind
    · unfold capConstants at ih ⊢
      rw [List.filter_cons_of_neg (p := fun r : Int × Int =>
        decide (r.1 = 0 ∧ r.2 < 0)) (a := r) (by simp only [decide_eq_true_eq]; exact hr),
        ih, List.forall_mem_cons]
      grind

def clip (rows : List (Int × Int)) (s : Slab) : Slab :=
  let lo := -cap (rows.map fun r => (-r.1, r.2)) (-s.lo)
  ⟨lo, capConstants rows lo (cap rows s.hi)⟩

theorem clip_iff {rows : List (Int × Int)} {s : Slab} {z : Int} :
    (clip rows s).contains z ↔ s.contains z ∧ Compatible rows z := by
  let lo := -cap (rows.map fun r => (-r.1, r.2)) (-s.lo)
  have l : lo ≤ z ↔ s.lo ≤ z ∧ ∀ r ∈ rows, r.1 < 0 → r.1 * z ≤ r.2 := by
    have hl : lo ≤ z ↔ -z ≤ cap (rows.map fun r => (-r.1, r.2)) (-s.lo) := by
      unfold lo
      omega
    rw [hl, le_cap]
    simp only [List.forall_mem_map, Int.neg_mul_neg]
    grind
  change lo ≤ z ∧ z ≤ capConstants rows lo (cap rows s.hi) ↔ _
  constructor
  · rintro ⟨hz, hu⟩
    obtain ⟨hu, hc⟩ := (constants hz).mp hu
    obtain ⟨hl, hn⟩ := l.mp hz
    obtain ⟨hu, hp⟩ := le_cap.mp hu
    refine ⟨⟨hl, hu⟩, fun r hr => ?_⟩
    rcases Int.lt_trichotomy (r.1) 0 with he | he | he
    · exact hn r hr he
    · rw [he, Int.zero_mul]
      exact hc r hr he
    · exact hp r hr he
  · rintro ⟨hz, hc⟩
    have hl := l.mpr ⟨hz.1, fun r hr _ => hc r hr⟩
    refine ⟨hl, (constants hl).mpr ⟨le_cap.mpr ⟨hz.2, fun r hr _ => hc r hr⟩, ?_⟩⟩
    intro r hr he
    simpa [he] using hc r hr

theorem clip_subset {rows : List (Int × Int)} {s : Slab} {z : Int}
    (hz : (clip rows s).contains z) : s.contains z := (clip_iff.mp hz).1

theorem clip_contains {rows : List (Int × Int)} {s : Slab} {z : Int}
    (hz : s.contains z) (hc : Compatible rows z) : (clip rows s).contains z :=
  clip_iff.mpr ⟨hz, hc⟩

theorem clip_mass_le (rows : List (Int × Int)) (s : Slab) :
    (clip rows s).mass ≤ s.mass := by
  have u : (clip rows s).hi ≤ s.hi :=
    Int.le_trans (capConstants_le _ _ _) (le_cap.mp (Int.le_refl _)).1
  have l : cap (rows.map fun r => (-r.1, r.2)) (-s.lo) ≤ -s.lo :=
    (le_cap.mp (Int.le_refl _)).1
  have hl : s.lo ≤ (clip rows s).lo := by simp only [clip]; omega
  simp only [Slab.mass]
  omega

end IP
