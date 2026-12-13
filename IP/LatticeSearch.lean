import IP.Basic

/-!
# Index-two lattice search

The index-two moves of Appendix A.2 in both drafts are computed in
coordinates of an integral basis. A move uses a nonzero binary normal
a and a pivot i with aᵢ = 1. The basis transformation is the linear map
x ↦ x + (a·x)eᵢ. Its image is exactly the kernel of a modulo two.
-/

namespace IP.LatticeSearch

variable {m n : Nat}

structure Move (n : Nat) where
  mask : Point n
  pivot : Fin n

def Binary (x : Point n) := ∀ i, x i = 0 ∨ x i = 1

private def prepend (z : Int) (x : Point n) : Point (n+1) :=
  Fin.cases z x

private def masks : (n : Nat) → List (Point n)
  | 0 => [Fin.elim0]
  | n+1 => (masks n).map (prepend 0) ++ (masks n).map (prepend 1)

private def initial (x : Point n) : Move (n+1) := ⟨prepend 1 x, 0⟩

private def extend (a : Move n) : Move (n+1) := ⟨prepend 0 a.mask, a.pivot.succ⟩

/-- The first one of every nonzero mask is its pivot. -/
def moves : (n : Nat) → List (Move n)
  | 0 => []
  | n+1 => (masks n).map initial ++ (moves n).map extend

private theorem masks_length (n : Nat) : (masks n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [masks, List.length_append, List.length_map, ih, Nat.pow_succ]; omega

theorem move_count (n : Nat) : (moves n).length + 1 = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [moves, List.length_append, List.length_map, masks_length, Nat.pow_succ]
    omega

private theorem prepend_binary {z : Int} {x : Point n} (hz : z = 0 ∨ z = 1) (hx : Binary x) :
    Binary (prepend z x) := by
  intro i
  cases i using Fin.cases with
  | zero => exact hz
  | succ i => exact hx i

private theorem prepend_eq (x : Point (n+1)) : prepend (x 0) (fun i => x i.succ) = x := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem masks_iff {x : Point n} : x ∈ masks n ↔ Binary x := by
  induction n with
  | zero =>
    constructor
    · exact fun _ i => Fin.elim0 i
    · exact fun _ => List.mem_singleton.mpr (funext fun i => Fin.elim0 i)
  | succ n ih =>
    rw [masks, List.mem_append]
    constructor
    · rintro (h | h)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact prepend_binary (.inl rfl) (ih.mp hy)
      · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
        exact prepend_binary (.inr rfl) (ih.mp hy)
    · intro hx
      have ht : (fun i : Fin n => x i.succ) ∈ masks n := ih.mpr fun i => hx i.succ
      rcases hx 0 with h | h
      · exact .inl (List.mem_map.mpr ⟨_, ht, h ▸ prepend_eq x⟩)
      · exact .inr (List.mem_map.mpr ⟨_, ht, h ▸ prepend_eq x⟩)

private theorem prepend_nodup {x y : Int} {xs ys : List (Point n)}
    (hx : xs.Nodup) (hy : ys.Nodup) (hne : x ≠ y) :
    ((xs.map (prepend x)) ++ (ys.map (prepend y))).Nodup := by
  have inj (z : Int) (u v : Point n) (h : u ≠ v) : prepend z u ≠ prepend z v := by
    intro he
    exact h (funext fun i => congrFun he i.succ)
  refine List.nodup_append.mpr ⟨List.Pairwise.map _ (inj x) hx, List.Pairwise.map _ (inj y) hy, ?_⟩
  intro a ha b hb h
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
  exact hne (congrFun h 0)

private theorem masks_nodup (n : Nat) : (masks n).Nodup := by
  induction n with
  | zero => simp [masks]
  | succ n ih => exact prepend_nodup ih ih (by decide : (0:Int) ≠ 1)

theorem moves_nodup (n : Nat) : ((moves n).map Move.mask).Nodup := by
  induction n with
  | zero => simp [moves]
  | succ n ih =>
    rw [moves, List.map_append, List.map_map, List.map_map]
    have h := prepend_nodup (masks_nodup n) ih (by decide : (1:Int) ≠ 0)
    rw [List.map_map] at h
    exact h

theorem move_valid {a : Move n} (ha : a ∈ moves n) :
    Binary a.mask ∧ a.mask a.pivot = 1 := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [moves, List.mem_append] at ha
    rcases ha with h | h
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact ⟨prepend_binary (.inr rfl) (masks_iff.mp hx), rfl⟩
    · obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
      exact ⟨prepend_binary (.inl rfl) (ih hb).1, (ih hb).2⟩

theorem moves_complete {x : Point n} (hx : Binary x) (hne : ∃ i, x i = 1) :
    ∃ a ∈ moves n, a.mask = x := by
  induction n with
  | zero => exact Fin.elim0 hne.choose
  | succ n ih =>
    let y : Point n := fun i => x i.succ
    have hy : Binary y := fun i => hx i.succ
    have eq : prepend (x 0) y = x := prepend_eq x
    rw [moves]
    rcases hx 0 with h | h
    · have ht : ∃ i, y i = 1 := by
        obtain ⟨i, hi⟩ := hne
        cases i using Fin.cases with
        | zero => omega
        | succ i => exact ⟨i, hi⟩
      obtain ⟨b, hb, he⟩ := ih hy ht
      refine ⟨extend b, List.mem_append.mpr (.inr (List.mem_map.mpr ⟨b, hb, rfl⟩)), ?_⟩
      rw [h] at eq
      change prepend 0 b.mask = x
      exact he ▸ eq
    · rw [h] at eq
      exact ⟨initial y, List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨y, masks_iff.mpr hy, rfl⟩)), eq⟩

def unit (i : Fin n) : Point n := fun j => (decide (j = i)).toNat

private theorem dot_succ (a x : Point (n+1)) :
    dot a x = a 0 * x 0 + dot (fun i : Fin n => a i.succ) (fun i => x i.succ) := by
  simp [dot, List.finRange_succ, Function.comp_def]

private theorem dot_zero (a : Point n) : dot a (fun _ => 0) = 0 := by
  unfold dot
  induction List.finRange n <;> simp_all

theorem dot_unit (a : Point n) (i : Fin n) : dot a (unit i) = a i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    rw [dot_succ]
    cases i using Fin.cases with
    | zero =>
      have h : (fun j : Fin n => unit (0 : Fin (n+1)) j.succ) = fun _ => 0 := by
        funext j
        simp [unit, Fin.succ_ne_zero]
      rw [h, dot_zero]
      simp [unit]
    | succ i =>
      have h : (fun j : Fin n => unit i.succ j.succ) = unit i := by
        funext j
        simp [unit]
      rw [h, ih]
      simp [unit, Ne.symm (Fin.succ_ne_zero i)]

theorem dot_swap (x y : Point n) : dot x y = dot y x := by simp [dot, Int.mul_comm]

def Move.kernel (a : Move n) (x : Point n) : Prop := dot a.mask x % 2 = 0

def Move.embed (a : Move n) (x : Point n) : Point n :=
  fun j => x j + dot a.mask x * unit a.pivot j

def Move.decode (a : Move n) (y : Point n) : Point n :=
  fun j => y j - (dot a.mask y / 2) * unit a.pivot j

variable {a : Move n}

theorem dot_embed (ha : a ∈ moves n) (x : Point n) :
    dot a.mask (a.embed x) = 2 * dot a.mask x := by
  unfold Move.embed
  rw [dot_add, dot_smul, dot_unit, (move_valid ha).2]
  omega

theorem decode_embed (ha : a ∈ moves n) (x : Point n) :
    a.decode (a.embed x) = x := by
  funext j
  rw [Move.decode, dot_embed ha, show 2 * dot a.mask x / 2 = dot a.mask x by omega]
  simp [Move.embed]

theorem embed_decode (ha : a ∈ moves n) {y : Point n} (hy : a.kernel y) :
    a.embed (a.decode y) = y := by
  have h : dot a.mask (a.decode y) = dot a.mask y / 2 := by
    unfold Move.decode
    rw [dot_sub, dot_smul, dot_unit, (move_valid ha).2]
    unfold Move.kernel at hy
    omega
  funext j
  rw [Move.embed, h]
  simp [Move.decode]

theorem kernel_iff (ha : a ∈ moves n) (y : Point n) :
    a.kernel y ↔ ∃ x, a.embed x = y := by
  constructor
  · exact fun h => ⟨_, embed_decode ha h⟩
  · rintro ⟨x, rfl⟩
    rw [Move.kernel, dot_embed ha]
    omega

/-- Exact disjoint coset decomposition. The unique residue r is 0 or 1. -/
theorem cosets (ha : a ∈ moves n) (y : Point n) (r : Int) (hr : r = 0 ∨ r = 1) :
    (∃ x, y = fun j => a.embed x j + r * unit a.pivot j) ↔ dot a.mask y % 2 = r := by
  constructor
  · rintro ⟨x, rfl⟩
    rw [dot_add, dot_smul, dot_unit, (move_valid ha).2, dot_embed ha]
    omega
  · intro hy
    have hk : a.kernel (fun j => y j - r * unit a.pivot j) := by
      rw [Move.kernel, dot_sub, dot_smul, dot_unit, (move_valid ha).2]
      omega
    obtain ⟨x, hx⟩ := (kernel_iff ha _).mp hk
    refine ⟨x, ?_⟩
    funext j
    rw [hx]
    simp

/-! ## Explicit basis and bit growth -/

/-- The first index picks a basis vector, the second an ambient coordinate. -/
abbrev Basis (n m : Nat) := Fin n → Point m

def combine (B : Basis n m) (x : Point n) : Point m :=
  fun j => dot (fun i => B i j) x

def update (B : Basis n m) (a : Move n) : Basis n m :=
  fun i j => B i j + a.mask i * B a.pivot j

theorem combine_update (B : Basis n m) (a : Move n) (x : Point n) :
    combine (update B a) x = combine B (a.embed x) := by
  funext j
  unfold combine update Move.embed
  rw [dot_add, dot_smul, dot_unit, dot_swap _ x, dot_add, dot_swap x (fun i => B i j)]
  have eq : (fun i => a.mask i * B a.pivot j) = fun i => B a.pivot j * a.mask i :=
    funext fun _ => Int.mul_comm _ _
  rw [eq, dot_smul, dot_swap x a.mask, Int.mul_comm (B a.pivot j)]

theorem preserved_independence (B : Basis n m) (ha : a ∈ moves n)
    (h : ∀ x y, combine B x = combine B y → x = y) :
    ∀ x y, combine (update B a) x = combine (update B a) y → x = y := by
  intro x y he
  rw [combine_update, combine_update] at he
  rw [← decode_embed ha x, ← decode_embed ha y, h _ _ he]

theorem update_bound {B : Basis n m} {D : Nat} (ha : a ∈ moves n)
    (h : ∀ i j, (B i j).natAbs < D) :
    ∀ i j, (update B a i j).natAbs < 2*D := by
  intro i j
  have hi := h i j
  have hp := h a.pivot j
  apply Nat.lt_of_le_of_lt (Int.natAbs_add_le _ _)
  rcases (move_valid ha).1 i with e | e <;> rw [e] <;> simp <;> omega

/-- Each move adds at most one bit per coordinate of a basis vector.
Rational input bases can keep a fixed common denominator. -/
theorem basis_bits {B : Basis n m} {L : Nat} (h : ∀ i j, (B i j).natAbs < 2^L)
    (xs : List (Move n)) (valid : ∀ a ∈ xs, a ∈ moves n) :
    ∀ i j, ((xs.foldl update B) i j).natAbs < 2^(L+xs.length) := by
  induction xs generalizing B L with
  | nil => exact h
  | cons a xs ih =>
    have h' := update_bound (valid a List.mem_cons_self) h
    rw [Nat.mul_comm, ← Nat.pow_succ] at h'
    rw [List.foldl_cons, List.length_cons, show L+(xs.length+1) = L+1+xs.length by omega]
    exact ih h' fun b hb => valid b (List.mem_cons_of_mem _ hb)

/-! ## Survival in one of the candidate kernels -/

private def half (w : Point n) : Point n := fun i => w i / 2
private def parity (w : Point n) : Point n := fun i => w i % 2

private theorem dot_parity (w x : Point n) :
    dot w x = dot (parity w) x + 2 * dot (half w) x := by
  have he : w = fun i => parity w i + 2 * half w i := by
    funext i
    simp only [parity, half]
    omega
  rw [dot_swap w x]
  conv => lhs; rw [he]
  rw [dot_add, dot_smul, dot_swap x (parity w), dot_swap x (half w)]

/-- A nonzero normal may have all entries even. Divide those common
factors out until its reduction modulo two is nonzero. -/
private theorem surviving_mask (w : Point n) (i : Fin n) (hne : w i ≠ 0) :
    ∃ a ∈ moves n, ∀ x, dot w x = 0 → a.kernel x := by
  by_cases h : ∃ j, parity w j = 1
  · have hb : Binary (parity w) := by intro j; unfold parity; omega
    obtain ⟨a, ha, eq⟩ := moves_complete hb h
    refine ⟨a, ha, fun x hx => ?_⟩
    rw [Move.kernel, eq]
    have := dot_parity w x
    omega
  · have ep : parity w = fun _ => 0 := by
      funext j
      have hj : parity w j ≠ 1 := fun e => h ⟨_, e⟩
      unfold parity at *
      omega
    have hi : w i % 2 = 0 := congrFun ep i
    have hne' : half w i ≠ 0 := by unfold half; omega
    obtain ⟨a, ha, hold⟩ := surviving_mask (half w) i hne'
    refine ⟨a, ha, fun x hx => hold x ?_⟩
    rw [dot_parity, ep, dot_swap (fun _ => 0), dot_zero] at hx
    omega
termination_by (w i).natAbs
decreasing_by unfold half; omega

/-- Every section contained in a proper rational hyperplane survives
intact in at least one index-two candidate. The normal can be any
nonzero integral multiple of a defining equation. -/
theorem survives (S : Point n → Prop) (w : Point n) (hne : ∃ i, w i ≠ 0)
    (normal : ∀ x, S x → dot w x = 0) :
    ∃ a ∈ moves n, ∀ x, S x → ∃ y, a.embed y = x := by
  obtain ⟨i, hi⟩ := hne
  obtain ⟨a, ha, h⟩ := surviving_mask w i hi
  exact ⟨a, ha, fun x hx => (kernel_iff ha x).mp (h x (normal x hx))⟩

/-! ## Noisy value selection

These deterministic estimates concern a supplied table of rational
values. The analytic task of estimating the torus objective is separate.
-/

/-- Evaluate every candidate once. Sorting the table reuses these entries. -/
def table (estimate : Move n → Rat) : List (Move n × Rat) :=
  (moves n).map fun b => (b, estimate b)

private def ahead (a b : Move n × Rat) := decide (b.2 ≤ a.2)

def pick (estimate : Move n → Rat) : Option (Move n) :=
  ((table estimate).mergeSort ahead).head?.map Prod.fst

theorem pick_exists (estimate : Move n → Rat) (hn : 0 < n) : ∃ a, pick estimate = some a := by
  cases he : pick estimate with
  | some a => exact ⟨a, rfl⟩
  | none =>
    rw [pick, Option.map_eq_none_iff, List.head?_eq_none_iff] at he
    have hz := congrArg List.length he
    simp only [List.length_mergeSort, table, List.length_map, List.length_nil] at hz
    have := Nat.one_lt_two_pow (Nat.ne_of_gt hn)
    have := move_count n
    omega

theorem pick_best {estimate : Move n → Rat} (h : pick estimate = some a) :
    a ∈ moves n ∧ ∀ b ∈ moves n, estimate b ≤ estimate a := by
  have hs := List.sorted_mergeSort (le := ahead)
    (by simp only [ahead, decide_eq_true_eq]; exact fun _ _ _ x y => Rat.le_trans y x)
    (by simp only [ahead, Bool.or_eq_true, decide_eq_true_eq]; exact fun _ _ => Rat.le_total)
    (table estimate)
  obtain ⟨⟨a', r⟩, he, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨xs, he⟩ := List.head?_eq_some_iff.mp he
  have hm : (a', r) ∈ table estimate :=
    List.mem_mergeSort.mp (he.symm ▸ List.mem_cons_self)
  obtain ⟨b, hb, eq⟩ := List.mem_map.mp hm
  change (b, estimate b) = (a', r) at eq
  cases eq
  refine ⟨hb, fun c hc => ?_⟩
  have ht : (c, estimate c) ∈ (table estimate).mergeSort ahead :=
    List.mem_mergeSort.mpr (List.mem_map.mpr ⟨c, hc, rfl⟩)
  rw [he] at hs ht
  rcases List.mem_cons.mp ht with ht | ht
  · have e : estimate c = estimate a' := congrArg Prod.snd ht
    rw [e]; exact Rat.le_refl
  · exact of_decide_eq_true ((List.pairwise_cons.mp hs).1 _ ht)

/-- D = 1/ε for ε = 1/(10(J+1)). -/
def denominator (J : Nat) : Rat := 10 * ((J : Rat) + 1)

/-- Two-sided relative accuracy with denominators cleared. -/
def Accurate (J : Nat) (value estimate : Move n → Rat) : Prop :=
  ∀ a ∈ moves n, (denominator J - 1) * value a ≤ denominator J * estimate a ∧
    denominator J * estimate a ≤ (denominator J + 1) * value a

private theorem denominator_lower (J : Nat) : 10 ≤ denominator J := by
  have := Rat.natCast_nonneg (a := J)
  unfold denominator
  grind

/-- A value that can be retained by passing to any candidate containing
a fixed section is preserved up to the selection error. -/
theorem selected_value {J : Nat} {v : Rat} {value estimate : Move n → Rat}
    {S : Point n → Prop} {w : Point n} (hne : ∃ i, w i ≠ 0)
    (normal : ∀ x, S x → dot w x = 0)
    (retains : ∀ b ∈ moves n, (∀ x, S x → ∃ y, b.embed y = x) → v ≤ value b)
    (accurate : Accurate J value estimate) (picked : pick estimate = some a) :
    (denominator J - 1) * v ≤ (denominator J + 1) * value a := by
  obtain ⟨b, hb, hs⟩ := survives S w hne normal
  obtain ⟨ha, best⟩ := pick_best picked
  have hD := denominator_lower J
  have h₁ := Rat.mul_le_mul_of_nonneg_left (retains b hb hs)
    (show 0 ≤ denominator J - 1 by grind)
  have h₂ := Rat.mul_le_mul_of_nonneg_left (best b hb)
    (show 0 ≤ denominator J by grind)
  exact Rat.le_trans h₁ (Rat.le_trans (accurate b hb).1 (Rat.le_trans h₂ (accurate a ha).2))

/-- An index-two step records a local retaining section, its defining
relation and the value comparison there. Saturation can increase the
value. The indices are move count, value-query count and final value. -/
inductive History (m J : Nat) (start : Rat) : Nat → Nat → Rat → Prop where
  | initial : History m J start 0 0 start
  | change {n i q : Nat} {v : Rat} {value estimate : Move n → Rat}
      {S : Point n → Prop} {w : Point n} {a : Move n}
      (prev : History m J start i q v) (rank : n ≤ m)
      (hne : ∃ j, w j ≠ 0) (normal : ∀ x, S x → dot w x = 0)
      (retains : ∀ b ∈ moves n, (∀ x, S x → ∃ y, b.embed y = x) → v ≤ value b)
      (accurate : Accurate J value estimate) (picked : pick estimate = some a) :
      History m J start (i+1) (q + (table estimate).length) (value a)
  | saturate {i q : Nat} {u v : Rat} (prev : History m J start i q v) (mono : v ≤ u) :
      History m J start i q u

private theorem history_invariant {J i q : Nat} {v v₀ : Rat}
    (h : History m J v₀ i q v) (hv : 0 < v₀) :
    q ≤ 2^m * i ∧
    (denominator J + 1 - 2*i) * v₀ ≤ (denominator J + 1) * v := by
  have hD := denominator_lower J
  induction h with
  | initial => simp; grind
  | @change n i q v value estimate S w a _ rank hne normal retains accurate picked ih =>
    constructor
    · have := move_count n
      have := Nat.pow_le_pow_right (by decide : 0 < 2) rank
      rw [table, List.length_map, Nat.mul_succ]
      omega
    · have hs := selected_value hne normal retains accurate picked
      have hh := ih.2
      rw [Rat.natCast_add, show ((1 : Nat) : Rat) = 1 from rfl]
      rcases Rat.le_total (a := v) (b := v₀) with hv' | hv'
      · grind
      · have := Rat.mul_le_mul_of_nonneg_left hv'
          (show 0 ≤ denominator J - 1 by grind)
        have := Rat.mul_nonneg (Rat.natCast_nonneg (a := i)) (Rat.le_of_lt hv)
        grind
  | saturate _ mono ih =>
    exact ⟨ih.1, Rat.le_trans ih.2 (Rat.mul_le_mul_of_nonneg_left mono (by grind))⟩

/-- Through J moves the selected value stays strictly above half its
initial value. This includes all intervening saturation steps. -/
theorem search_bound {J i q : Nat} {v v₀ : Rat} (h : History m J v₀ i q v)
    (hv : 0 < v₀) (hi : i ≤ J) : q ≤ 2^m * J ∧ v₀ / 2 < v := by
  obtain ⟨hq, hp⟩ := history_invariant h hv
  refine ⟨Nat.le_trans hq (Nat.mul_le_mul_left _ hi), ?_⟩
  have hD := denominator_lower J
  have h' : 4 * (i : Rat) < denominator J + 1 := by
    have := Rat.natCast_le_natCast.mpr hi
    have := Rat.natCast_nonneg (a := i)
    unfold denominator
    grind
  have h₁ := Rat.mul_lt_mul_of_pos_right h' hv
  rw [Rat.div_lt_iff (by decide)]
  apply Rat.lt_of_mul_lt_mul_left _ (show 0 ≤ denominator J + 1 by grind)
  grind


/-! ## Length of the search

The squared covolume of the input is integral after clearing the Gram
matrix denominators. Each index-two inclusion multiplies this squared
covolume by four. A phase stops when it exceeds the squared threshold.
-/

/-- Starting squared covolume and number of moves within a phase. -/
inductive Phase (threshold : Nat) : Nat → Nat → Prop where
  | stop {D : Nat} (above : threshold < D) : Phase threshold D 0
  | change {D k : Nat} (below : D ≤ threshold) (next : Phase threshold (4*D) k) :
      Phase threshold D (k+1)

theorem phase_exists (threshold D : Nat) (hd : 0 < D) : ∃ k, Phase threshold D k := by
  rcases Nat.lt_or_ge threshold D with h | h
  · exact ⟨_, .stop h⟩
  · obtain ⟨k, hk⟩ := phase_exists threshold (4*D) (by omega)
    exact ⟨_, .change h hk⟩
termination_by threshold+1-D
decreasing_by omega

private theorem last_move {threshold D k : Nat} (h : Phase threshold D (k+1)) :
    D * 4^k ≤ threshold := by
  induction k generalizing D with
  | zero =>
    cases h with
    | change below _ => simpa using below
  | succ k ih =>
    cases h with
    | change _ next =>
      rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_comm _ 4, ← Nat.mul_assoc]
      exact ih next

theorem phase_bound {threshold D k L : Nat} (h : Phase threshold D k)
    (hd : 0 < D) (hb : threshold ≤ 4^L) : k ≤ L+1 := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ k =>
    have he := Nat.le_trans (Nat.le_mul_of_pos_left _ hd) (Nat.le_trans (last_move h) hb)
    exact Nat.succ_le_succ ((Nat.pow_le_pow_iff_right (by decide : 1 < 4)).mp he)

/-- A phase starts with a positive squared covolume. The following
section has strictly smaller rank. -/
inductive Schedule (threshold : Nat) : Nat → Nat → Prop where
  | stop : Schedule threshold 0 0
  | phase {m r D k i : Nat} (drop : r < m) (hd : 0 < D) (run : Phase threshold D k)
      (tail : Schedule threshold r i) : Schedule threshold m (k+i)

theorem schedule_bound {threshold L i : Nat} (s : Schedule threshold m i)
    (hb : threshold ≤ 4^L) : i ≤ m * (L+1) := by
  induction s with
  | stop => simp
  | @phase m r D k i drop hd run _ ih =>
    have h := Nat.mul_le_mul_right (L+1) (Nat.succ_le_of_lt drop)
    rw [Nat.succ_mul] at h
    have := phase_bound run hd hb
    omega

/-- With squared threshold at most 4^L, the draft's choice J = m(2+L)
suffices. Each successful value comparison is counted once. -/
theorem scheduled_search {threshold L i q : Nat} {v v₀ : Rat}
    (s : Schedule threshold m i) (hb : threshold ≤ 4^L)
    (h : History m (m*(2+L)) v₀ i q v) (hv : 0 < v₀) :
    q ≤ 2^m * (m*(2+L)) ∧ v₀ / 2 < v := by
  have hi := Nat.le_trans (schedule_bound s hb)
    (Nat.mul_le_mul_left m (show L+1 ≤ 2+L by omega))
  exact search_bound h hv hi

end IP.LatticeSearch
