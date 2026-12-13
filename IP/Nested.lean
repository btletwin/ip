import IP.Interval

/-!
# Multiple recursion by nested coordinate projections

This is a deterministic, rank-one specialization of the branch and transfer
recursion in §§2 and 4.4 of *Integer Programming by Nested Projections*.
The top image is the current system. One coordinate is transferred down the
flag, one level at a time, without choosing its lattice value. At each transfer
we cut its range into a central interval and two exterior slabs. We use exact
row minima over rectangular supersets to discard empty pieces. At level zero
we enumerate the projected integers, substitute, and restart on each fiber.

The discrete budget below counts projected integers and recursive nodes.
It depends on the input box size.
-/

namespace IP

/-- A single central piece and both exterior half-spaces. Integer endpoints
assign each boundary to exactly one piece. -/
def Slab.pieces (s : Slab) : List Slab :=
  let q : Int := s.mass / 4
  [⟨s.lo + q, s.hi - q⟩, ⟨s.lo, s.lo + q - 1⟩, ⟨s.hi - q + 1, s.hi⟩]

theorem Slab.cover {s : Slab} {z : Int} :
    (∃ t ∈ s.pieces, t.contains z) ↔ s.contains z := by
  simp [pieces, contains, mass]
  omega

/-- Exact conservation of projected lattice count before pruning. -/
theorem Slab.mass_pieces (s : Slab) :
    (s.pieces.map Slab.mass).sum = s.mass := by
  simp [pieces, mass]
  omega

namespace Nested

variable {n : Nat}

def tail (x : Point (n+1)) : Point n := fun i => x i.succ

private def join (z : Int) (y : Point n) : Point (n+1) := Fin.cases z y

private theorem split_dot (a x : Point (n+1)) :
    dot a x = a 0 * x 0 + dot (tail a) (tail x) := by
  simp [dot, List.finRange_succ, Function.comp_def, tail]

/-- Lower bound on the contribution of all the coordinates still hidden. -/
def floorSum (B : Nat) (a : Point n) : Int :=
  ((List.finRange n).map fun i => min (a i * -(B : Int)) (a i * B)).sum

private theorem min_mul (c : Int) {s : Slab} {z : Int} (hz : s.contains z) :
    min (c * s.lo) (c * s.hi) ≤ c * z := by
  rcases Int.le_total 0 c with h | h
  · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left hz.1 h)
  · exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left h hz.2)

private theorem floorSum_le {B : Nat} {x : Point n} (hx : InBox B x) (a : Point n) :
    floorSum B a ≤ dot a x := by
  unfold floorSum dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Int.add_le_add (min_mul (a i) (in_full.mpr (hx i))) ih

/-- Eliminate the hidden box separately in every inequality. The resulting
one-dimensional image may be larger than the true projection. -/
def projection (B : Nat) (p : System (n+1)) : List (Int × Int) :=
  p.map fun r => (r.a 0, r.b - floorSum B (tail r.a))

private theorem projects {B : Nat} {p : System (n+1)} {x : Point (n+1)}
    (hp : Feasible p x) (hx : InBox B x) : Compatible (projection B p) (x 0) := by
  intro r hr
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hr
  have e := hp a ha
  rw [split_dot] at e
  have g := floorSum_le (x := tail x) (B := B) (fun i => hx i.succ) (tail a.a)
  dsimp
  omega

/-- Row-wise exclusion is safe even when a row has negative or zero slope. -/
def survives (rows : List (Int × Int)) (s : Slab) : Bool :=
  decide (s.lo ≤ s.hi) &&
    rows.all fun r => decide (min (r.1 * s.lo) (r.1 * s.hi) ≤ r.2)

private theorem survives_of_compatible {rows : List (Int × Int)} {s : Slab} {z : Int}
    (hz : s.contains z) (hc : Compatible rows z) : survives rows s = true := by
  simp only [survives, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  exact ⟨Int.le_trans hz.1 hz.2,
    fun r hr => Int.le_trans (min_mul r.1 hz) (hc r hr)⟩

/-- Transfer a coordinate through the flag. Each recursive call lowers its
level and retains the full ambient dimension. Only the base case branches
on individual projected lattice values. -/
def descend (rows : List (Int × Int)) : Nat → Slab → List Int
  | 0, s => (clip rows s).values
  | j+1, s => (s.pieces.filter (survives rows)).flatMap (descend rows j)

private theorem descend_subset {rows : List (Int × Int)} {h : Nat} {s : Slab} {z : Int}
    (hz : z ∈ descend rows h s) : s.contains z := by
  induction h generalizing s with
  | zero => exact clip_subset (Slab.mem_values.mp hz)
  | succ j ih =>
    obtain ⟨t, ht, hzt⟩ := List.mem_flatMap.mp hz
    exact Slab.cover.mp ⟨t, (List.mem_filter.mp ht).1, ih hzt⟩

theorem mem_descend {rows : List (Int × Int)} {h : Nat} {s : Slab} {z : Int}
    (hc : Compatible rows z) : z ∈ descend rows h s ↔ s.contains z := by
  refine ⟨descend_subset, ?_⟩
  intro hz
  induction h generalizing s with
  | zero => exact Slab.mem_values.mpr (clip_contains hz hc)
  | succ j ih =>
    obtain ⟨t, ht, hzt⟩ := Slab.cover.mpr hz
    exact List.mem_flatMap.mpr ⟨t, List.mem_filter.mpr
      ⟨ht, survives_of_compatible hzt hc⟩, ih hzt⟩

/-- Fix the first coordinate by substitution. -/
def fiber (p : System (n+1)) (z : Int) : System n :=
  p.map fun r => ⟨tail r.a, r.b - r.a 0 * z⟩

private theorem fiber_iff {p : System (n+1)} {x : Point (n+1)} :
    Feasible (fiber p (x 0)) (tail x) ↔ Feasible p x := by
  simp only [Feasible, fiber, List.forall_mem_map]
  constructor
  · intro h r hr
    have e := h r hr
    rw [split_dot]
    omega
  · intro h r hr
    have e := h r hr
    rw [split_dot] at e
    omega

private theorem box_iff {B : Nat} {x : Point (n+1)} :
    InBox B x ↔ (x 0).natAbs ≤ B ∧ InBox B (tail x) := by
  constructor
  · exact fun h => ⟨h 0, fun i => h i.succ⟩
  · rintro ⟨h, ht⟩ i
    exact Fin.cases (motive := fun j => (x j).natAbs ≤ B) h ht i

private theorem join_iff {x : Point (n+1)} {z : Int} {xs : List (Point n)} :
    x ∈ xs.map (join z) ↔ z = x 0 ∧ tail x ∈ xs := by
  constructor
  · intro h
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp h
    exact ⟨rfl, hy⟩
  · rintro ⟨rfl, ht⟩
    refine List.mem_map.mpr ⟨tail x, ht, ?_⟩
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [join]
    · simp [join, tail]

/-- The outer recursion removes one coordinate at each bottom branch.
The inner recursion restarts at height `h` in each smaller problem. -/
def search (B h : Nat) : {n : Nat} → System n → List (Point n)
  | 0, p => [Fin.elim0].filter (accepts p)
  | _+1, p =>
    (descend (projection B p) h (full B)).flatMap fun z =>
      (search B h (fiber p z)).map (join z)

theorem mem_search {B h : Nat} {p : System n} {x : Point n} :
    x ∈ search B h p ↔ Feasible p x ∧ InBox B x := by
  induction n with
  | zero =>
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [search, List.mem_filter, List.mem_singleton, accepts_eq_true]
    exact ⟨fun h => ⟨h.2, fun i => Fin.elim0 i⟩, fun h => ⟨hx, h.1⟩⟩
  | succ n ih =>
    simp only [search, List.mem_flatMap, join_iff]
    constructor
    · rintro ⟨z, hz, rfl, htail⟩
      obtain ⟨hp, ht⟩ := ih.mp htail
      exact ⟨fiber_iff.mp hp, box_iff.mpr ⟨in_full.mp (descend_subset hz), ht⟩⟩
    · rintro ⟨hp, hx⟩
      obtain ⟨hx₀, ht⟩ := box_iff.mp hx
      exact ⟨x 0, (mem_descend (projects hp hx)).mpr (in_full.mpr hx₀), rfl,
        ih.mpr ⟨fiber_iff.mpr hp, ht⟩⟩

/-- Height from the base-32 rule in §2.1, using the bit width of a side. -/
def height (n B : Nat) : Nat :=
  1 + (n * (1 + (2 * B + 1).log2)).log2 / 5

def enumerate (p : System n) (B : Nat) : List (Point n) :=
  search B (height n B) p

@[simp] theorem mem_enumerate {p : System n} {B : Nat} {x : Point n} :
    x ∈ enumerate p B ↔ Feasible p x ∧ InBox B x := mem_search

/-! ## Discrete budgets

Transfers preserve or reduce mass, and the bottom branch spends one unit
per child. The next estimates count children with multiplicity. -/

private theorem filtered_bound {α : Type} (xs : List α)
    (keep : α → Bool) (f w : α → Nat) (k : Nat)
    (hw : ∀ x, keep x = true → f x ≤ k * w x) :
    ((xs.filter keep).map f).sum ≤ k * (xs.map w).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, Nat.mul_add]
    by_cases hx : keep x = true
    · rw [List.filter_cons_of_pos hx, List.map_cons, List.sum_cons]
      exact Nat.add_le_add (hw x hx) ih
    · rw [List.filter_cons_of_neg hx]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

/-- Repeated transfers at any height do not inflate the lattice budget. -/
theorem descend_length_le (rows : List (Int × Int)) (h : Nat) (s : Slab) :
    (descend rows h s).length ≤ s.mass := by
  induction h generalizing s with
  | zero =>
    simp only [descend, Slab.values, List.length_map, List.length_range]
    exact clip_mass_le rows s
  | succ j ih =>
    rw [descend, List.length_flatMap]
    apply Nat.le_trans (filtered_bound _ _ _ Slab.mass 1 ?_)
    · simp only [Nat.one_mul, Slab.mass_pieces, Nat.le_refl]
    · intro x _
      rw [Nat.one_mul]
      exact ih x

private theorem sum_bound {α : Type} (xs : List α) (f : α → Nat) (k : Nat)
    (hk : ∀ x, f x ≤ k) : (xs.map f).sum ≤ k * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ, Nat.add_comm]
    exact Nat.add_le_add ih (hk x)

private theorem branches_le (p : System (n+1)) (B h : Nat) :
    (descend (projection B p) h (full B)).length ≤ 2 * B + 1 := by
  apply Nat.le_trans (descend_length_le _ _ _)
  simp only [Slab.mass, full]
  omega

theorem search_length_le (p : System n) (B h : Nat) :
    (search B h p).length ≤ (2 * B + 1)^n := by
  induction n with
  | zero => exact List.length_filter_le _ _
  | succ n ih =>
    rw [search, List.length_flatMap, Nat.pow_succ]
    apply Nat.le_trans (sum_bound _ _ ((2 * B + 1)^n) ?_)
    · exact Nat.mul_le_mul_left _ (branches_le p B h)
    · intro z
      rw [List.length_map]
      exact ih _

theorem enumerate_length_le (p : System n) (B : Nat) :
    (enumerate p B).length ≤ (2 * B + 1)^n := search_length_le p B _

/-- Number of calls to `descend`, including the root and all bottom calls. -/
def transferNodes (rows : List (Int × Int)) : Nat → Slab → Nat
  | 0, _ => 1
  | j+1, s => 1 + ((s.pieces.filter (survives rows)).map (transferNodes rows j)).sum

theorem transferNodes_le (rows : List (Int × Int)) (h : Nat) (s : Slab) :
    transferNodes rows h s ≤ 1 + h * s.mass := by
  induction h generalizing s with
  | zero => simp [transferNodes]
  | succ j ih =>
    rw [transferNodes]
    apply Nat.add_le_add_left
    apply Nat.le_trans (filtered_bound _ _ _ Slab.mass (j+1) ?_)
    · simp only [Slab.mass_pieces, Nat.le_refl]
    · intro x hx
      have hx' := of_decide_eq_true (Bool.and_eq_true_iff.mp hx).1
      apply Nat.le_trans (ih x)
      rw [Nat.succ_mul]
      have hmass : 0 < x.mass := by simp only [Slab.mass]; omega
      omega

/-- Recursion nodes, including unsuccessful searches. A positive-dimensional
search starts at the top transfer node, counted just once. Zero-dimensional
feasibility tests each count as one node. -/
def nodes (B h : Nat) : {n : Nat} → System n → Nat
  | 0, _ => 1
  | _+1, p =>
    let rows := projection B p
    transferNodes rows h (full B) +
      ((descend rows h (full B)).map fun z => nodes B h (fiber p z)).sum

/-- Discrete version of the depth-by-weight argument of Proposition 2.1.
The bound is on recursive nodes. -/
theorem nodes_le (p : System n) (B h : Nat) :
    nodes B h p ≤ (1 + n * (h + 1)) * (2 * B + 1)^n := by
  induction n with
  | zero => simp [nodes]
  | succ n ih =>
    let w := 2 * B + 1
    have hw : 1 ≤ w := Nat.succ_pos _
    have hw' : w ≤ w^(n+1) := by
      rw [Nat.pow_succ]
      exact Nat.le_mul_of_pos_left _ (Nat.pow_pos hw)
    have ht : transferNodes (projection B p) h (full B) ≤ (h + 1) * w^(n+1) := by
      apply Nat.le_trans (transferNodes_le _ _ _)
      have hm : (full B).mass = w := by simp only [full, Slab.mass, w]; omega
      rw [hm, Nat.add_mul, Nat.one_mul, Nat.add_comm]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ hw') (Nat.le_trans hw hw')
    rw [nodes]
    change transferNodes _ _ _ + _ ≤ (1 + (n+1) * (h+1)) * w^(n+1)
    rw [Nat.succ_mul n, ← Nat.add_assoc, Nat.add_comm (1 + _), Nat.add_mul]
    apply Nat.add_le_add ht
    apply Nat.le_trans (sum_bound _ _ ((1 + n * (h + 1)) * w^n) (fun z => ih (fiber p z)))
    rw [Nat.pow_succ, ← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (branches_le p B h)

/-! ## Path length

An accepting path records every transfer and every integer branch, so
the bound is about moves of the recursion, independent of the number
of siblings generated on that path. -/

/-- The last index counts edges from the current node to a successful leaf. -/
inductive Path (B h : Nat) : {n : Nat} → System n → Nat → Slab → Point n → Nat → Prop where
  | leaf {p : System 0} {j s x} :
      accepts p x = true → Path B h p j s x 0
  | branch {n : Nat} {p : System (n+1)} {s x d} :
      x 0 ∈ (clip (projection B p) s).values →
      Path B h (fiber p (x 0)) h (full B) (tail x) d →
      Path B h p 0 s x (d+1)
  | transfer {n : Nat} {p : System (n+1)} {j s t x d} :
      t ∈ s.pieces.filter (survives (projection B p)) →
      Path B h p j t x d → Path B h p (j+1) s x (d+1)

/-- In the rank-one schedule each coordinate spends exactly one edge per
transfer level and one edge on its integer branch. -/
theorem path_iff {p : System n} {x : Point n} {B h d : Nat} :
    Path B h p h (full B) x d ↔ x ∈ search B h p ∧ d = n * (h + 1) := by
  induction n generalizing d with
  | zero =>
    have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [search, List.mem_filter, List.mem_singleton, Nat.zero_mul]
    constructor
    · intro a
      cases a with
      | leaf ha => exact ⟨⟨hx, ha⟩, rfl⟩
    · rintro ⟨⟨_, ha⟩, rfl⟩
      exact .leaf ha
  | succ n ih =>
    have descend_path (j : Nat) (s : Slab) (k : Nat) :
        Path B h p j s x k ↔ x 0 ∈ descend (projection B p) j s ∧
          tail x ∈ search B h (fiber p (x 0)) ∧ k = n * (h + 1) + j + 1 := by
      induction j generalizing s k with
      | zero =>
        constructor
        · intro a
          cases a with
          | branch hz ha =>
            obtain ⟨ht, rfl⟩ := ih.mp ha
            exact ⟨hz, ht, rfl⟩
        · rintro ⟨hz, ht, rfl⟩
          exact .branch hz (ih.mpr ⟨ht, rfl⟩)
      | succ j hj =>
        constructor
        · intro a
          cases a with
          | transfer ht ha =>
            obtain ⟨hz, hy, hk⟩ := (hj _ _).mp ha
            exact ⟨List.mem_flatMap.mpr ⟨_, ht, hz⟩, hy, by omega⟩
        · rintro ⟨hz, hy, hk⟩
          obtain ⟨t, ht, hz'⟩ := List.mem_flatMap.mp hz
          rw [hk]
          exact .transfer ht ((hj _ _).mpr ⟨hz', hy, by omega⟩)
    rw [descend_path, search, Nat.succ_mul]
    simp only [List.mem_flatMap, join_iff]
    constructor
    · rintro ⟨hz, ht, hk⟩
      exact ⟨⟨_, hz, rfl, ht⟩, by omega⟩
    · rintro ⟨⟨z, hz, rfl, ht⟩, hk⟩
      exact ⟨hz, ht, by omega⟩


/-- At each stage round the center of the projected interval, substitute
that value, and continue in its fiber. The caller checks the entire lift. -/
def center (B : Nat) : {n : Nat} → System n → Point n
  | 0, _ => Fin.elim0
  | _+1, p =>
    let s := clip (projection B p) (full B)
    let z := (s.lo + s.hi) / 2
    join z (center B (fiber p z))

def certify (B : Nat) (p : System n) : Bool :=
  let x := center B p
  accepts p x && (List.finRange n).all fun i => decide ((x i).natAbs ≤ B)

theorem certify_iff {B : Nat} {p : System n} :
    certify B p = true ↔ Feasible p (center B p) ∧ InBox B (center B p) := by
  have hm (i : Fin n) : i ∈ List.finRange n := by simp [List.finRange, List.mem_ofFn]
  simp only [certify, Bool.and_eq_true, accepts_eq_true, List.all_eq_true, hm,
    true_implies, decide_eq_true_eq, InBox]

/-- Bisect the bottom interval lazily, stopping at a successful child. -/
def probe (f : Int → Bool) (lo : Int) : Nat → Bool
  | 0 => false
  | k+1 =>
    let m := lo + (k / 2 : Nat)
    f m || probe f lo (k / 2) || probe f (m + 1) (k - k / 2)
termination_by k => k
decreasing_by all_goals omega

theorem probe_iff (f : Int → Bool) (lo : Int) (k : Nat) :
    probe f lo k = true ↔ ∃ z, lo ≤ z ∧ z < lo + k ∧ f z = true := by
  induction lo, k using probe.induct with
  | case1 lo => simp [probe]; intros; omega
  | case2 lo k m ih₁ ih₂ =>
    unfold m at ih₂
    rw [probe]
    simp only [Bool.or_eq_true, ih₁, ih₂]
    constructor
    · rintro ((hf | ⟨z, h, ht, hf⟩) | ⟨z, h, ht, hf⟩)
      · exact ⟨_, by omega, by omega, hf⟩
      · exact ⟨z, h, by omega, hf⟩
      · exact ⟨z, by omega, by omega, hf⟩
    · rintro ⟨z, hl, hu, hf⟩
      rcases Int.lt_trichotomy z (lo + (k / 2 : Nat)) with ht | he | ht
      · exact .inl (.inr ⟨z, hl, ht, hf⟩)
      · exact .inl (.inl (he ▸ hf))
      · exact .inr ⟨z, by omega, by omega, hf⟩

def tryPieces (f : Int → Bool) (rows : List (Int × Int)) : Nat → Slab → Bool
  | 0, s =>
    let t := clip rows s
    probe f t.lo t.mass
  | j+1, s => (s.pieces.filter (survives rows)).any (tryPieces f rows j)

theorem tryPieces_iff (f : Int → Bool) (rows : List (Int × Int)) (j : Nat) (s : Slab) :
    tryPieces f rows j s = true ↔ ∃ z ∈ descend rows j s, f z = true := by
  induction j generalizing s with
  | zero =>
    simp only [tryPieces, probe_iff, descend, Slab.mem_values]
    apply exists_congr
    intro z
    unfold Slab.mass Slab.contains
    grind
  | succ j ih =>
    simp only [tryPieces, List.any_eq_true, ih, descend, List.mem_flatMap]
    constructor
    · rintro ⟨t, ht, z, hz, hf⟩
      exact ⟨z, ⟨t, ht, hz⟩, hf⟩
    · rintro ⟨z, ⟨t, ht, hz⟩, hf⟩
      exact ⟨t, ht, z, hz, hf⟩

def visit (B h : Nat) : {n : Nat} → System n → Bool
  | 0, p => accepts p Fin.elim0
  | _+1, p => certify B p ||
    tryPieces (fun z => visit B h (fiber p z)) (projection B p) h (full B)

theorem visit_iff {B h : Nat} {p : System n} :
    visit B h p = true ↔ ∃ x, x ∈ search B h p := by
  induction n with
  | zero => simp [visit, search]
  | succ n ih =>
    rw [visit, Bool.or_eq_true, tryPieces_iff]
    constructor
    · rintro (hc | ⟨z, hz, hv⟩)
      · exact ⟨_, mem_search.mpr (certify_iff.mp hc)⟩
      · obtain ⟨x, hx⟩ := ih.mp hv
        exact ⟨join z x, List.mem_flatMap.mpr ⟨z, hz, List.mem_map.mpr ⟨x, hx, rfl⟩⟩⟩
    · rintro ⟨x, hx⟩
      rw [search] at hx
      obtain ⟨z, hz, hmem⟩ := List.mem_flatMap.mp hx
      obtain ⟨y, hy, _⟩ := List.mem_map.mp hmem
      exact Or.inr ⟨z, hz, ih.mpr ⟨y, hy⟩⟩

def decideBox (p : System n) (B : Nat) : Bool := visit B (height n B) p

theorem decideBox_iff {p : System n} {B : Nat} :
    decideBox p B = true ↔ ∃ x, Feasible p x ∧ InBox B x := by
  simp only [decideBox, visit_iff, mem_search]

end Nested
end IP
