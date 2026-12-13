import IP.Projection
import IP.Wills
import IP.Oblique

/-!
# Gaussian fibers in a coordinate flag

An executable rank-one specialization. Each hidden fiber is enclosed in the
product of its projected integer intervals. The Wills functional on this box
has an exact rational formula. The inverse scales after the dyadic stretches
order the directions to expose. Once an axis is visible, we visit fibers in
decreasing order of their box weight, discarding empty projections.

For a general convex body the enclosing box can be loose. The correctness proof
does not infer a lattice cover from the derivatives of this larger body.
-/

namespace IP.Gaussian

variable {n : Nat}

def slabs (B : Nat) (p : System n) (axes : List (Fin n)) : List Slab :=
  axes.map fun i => support B p i (axes.erase i)

def widths (B : Nat) (p : System n) (axes : List (Fin n)) : List Nat :=
  (slabs B p axes).map fun s => s.mass - 1

/-- The denominator is `q ^ axes.length`. Empty intervals have zero weight. -/
def weight (q B : Nat) (p : System n) (axes : List (Fin n)) : Nat :=
  let box := slabs B p axes
  (box.all fun s => decide (0 < s.mass)).toNat *
    massProduct q (box.map fun s => s.mass - 1)

theorem weight_root (B : Nat) (p : System n) :
    weight (rootScale n B) B p (List.finRange n) < 2 * rootScale n B ^ n := by
  let ws := widths B p (List.finRange n)
  have he : ws.length = n := by simp [ws, widths, slabs]
  have hw : ∀ w ∈ ws, w ≤ 2*B := by
    intro w hw
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hw
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hs
    have h := clip_mass_le (project B p i ((List.finRange n).erase i)) (full B)
    change (clip _ (full B)).mass - 1 ≤ 2 * B
    have : (full B).mass = 2*B + 1 := by simp only [Slab.mass, full]; omega
    omega
  have h := root_bound ws B hw
  rw [he] at h
  apply Nat.lt_of_le_of_lt _ h
  unfold weight
  have aux (b : Bool) (m : Nat) : b.toNat * m ≤ m := by cases b <;> simp
  exact aux _ _

/-- A feasible fiber fits every coordinate envelope. -/
theorem weight_pos {q B : Nat} (hq : 0 < q) {p : System n} {axes : List (Fin n)}
    {x : Point n} (hp : Valid p axes x) (hb : Inside B axes x) :
    0 < weight q B p axes := by
  have hh : ((slabs B p axes).all fun s => decide (0 < s.mass)) = true := by
    apply List.all_eq_true.mpr
    intro s hs
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hs
    have perm := List.perm_cons_erase hi
    have hm := candidates_complete ((valid_perm perm).mp hp) ((inside_perm perm).mp hb)
    have hl := List.length_pos_of_mem hm
    simp only [candidates, Slab.values, List.length_map, List.length_range] at hl
    exact decide_eq_true hl
  have prod_pos (ws : List Nat) : 0 < massProduct q ws := by
    induction ws with
    | nil => exact Nat.zero_lt_one
    | cons _ _ ih => exact Nat.mul_pos (Nat.add_pos_left hq _) ih
  simp only [weight, hh, Bool.toNat_true, Nat.one_mul]
  exact prod_pos _

/-- At scale `1/q` the dual of the unit coordinate lattice has spacing `q`.
Expose a direction of least dual spacing after stretching. -/
def dual (B : Nat) (p : System n) (axes : List (Fin n)) (i : Fin n) : Nat :=
  stretch (rootScale n B) ((support B p i (axes.erase i)).mass - 1)

def expose (B : Nat) (p : System n) (axes : List (Fin n)) : List (Fin n) :=
  let d := dual B p axes
  axes.mergeSort fun i j => decide (d i ≤ d j)

theorem expose_perm (B : Nat) (p : System n) (axes : List (Fin n)) :
    (expose B p axes).Perm axes := List.mergeSort_perm _ _

theorem expose_least {B : Nat} {p : System n} {axes : List (Fin n)} {i : Fin n}
    {is : List (Fin n)} (he : expose B p axes = i :: is) :
    ∀ j ∈ axes, dual B p axes i ≤ dual B p axes j := by
  let d := dual B p axes
  let cmp := fun i j => decide (d i ≤ d j)
  have hs : List.Pairwise (fun a b => cmp a b = true) (expose B p axes) := by
    apply List.sorted_mergeSort
    · simp only [cmp, decide_eq_true_eq]
      exact fun _ _ _ => Nat.le_trans
    · simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      exact fun _ _ => Nat.le_total _ _
  intro j hj
  have hm := (expose_perm B p axes).mem_iff.mpr hj
  rw [he] at hs hm
  rcases List.mem_cons.mp hm with rfl | ht
  · exact Nat.le_refl _
  · exact of_decide_eq_true ((List.pairwise_cons.mp hs).1 _ ht)

/-- Compute a weight once per lattice value. -/
def branches (B : Nat) (p : System n) (i : Fin n) (is : List (Fin n)) : List Int :=
  let graded := (candidates B p i is).map fun z =>
    (z, weight (rootScale n B) B (fixValue p i z) is)
  let live := graded.filter fun a => decide (0 < a.2)
  (live.mergeSort fun a b => decide (b.2 ≤ a.2)).map Prod.fst

theorem mem_branches {B : Nat} {p : System n} {i : Fin n} {is : List (Fin n)} {z : Int} :
    z ∈ branches B p i is ↔
    z ∈ candidates B p i is ∧ 0 < weight (rootScale n B) B (fixValue p i z) is := by
  simp only [branches, List.mem_map, List.mem_mergeSort, List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨a, ⟨⟨u, hu, rfl⟩, ht⟩, rfl⟩
    exact ⟨hu, ht⟩
  · rintro ⟨hz, hw⟩
    exact ⟨_, ⟨⟨z, hz, rfl⟩, hw⟩, rfl⟩

theorem branch_complete {B : Nat} {p : System n} {i : Fin n} {is : List (Fin n)}
    {x : Point n} (h : Valid p (i :: is) x) (hb : Inside B (i :: is) x) :
    x i ∈ branches B p i is := by
  exact mem_branches.mpr ⟨candidates_complete h hb,
    weight_pos (Nat.zero_lt_succ _) (valid_fiber.mpr h) (fun j hj => hb j (.tail i hj))⟩

private def write (x : Point n) (i : Fin n) (v : Int) : Point n :=
  fun j => ((List.ofFn x).set i.val v)[j.val]'(by simp)

private theorem write_self (x : Point n) (i : Fin n) (v : Int) :
    write x i v i = v := List.getElem_set_self _

private theorem write_ne {i j : Fin n} (h : j ≠ i) (x : Point n) (v : Int) :
    write x i v j = x j := by
  unfold write
  rw [List.getElem_set_ne (show i.val ≠ j.val from fun e => h (Fin.ext e.symm))]
  simp

/-- Assign one exposed coordinate and leave previously fixed entries of `base`
unchanged. The rank decreases independently of the chosen ordering. -/
def search (B : Nat) (p : System n) (axes : List (Fin n)) (base : Point n) : List (Point n) :=
  match _he : expose B p axes with
  | [] => [base].filter fun _ => p.all fun r => decide (0 ≤ r.b)
  | i :: is => (branches B p i is).flatMap fun z =>
    search B (fixValue p i z) is (write base i z)
termination_by axes.length
decreasing_by
  have h := (expose_perm B p axes).length_eq
  rw [_he, List.length_cons] at h
  omega

/-- The assigned entries remain equal to the original base. -/
def Fixed (axes : List (Fin n)) (base x : Point n) : Prop :=
  ∀ j, j ∉ axes → x j = base j

theorem mem_search {B : Nat} {p : System n} {axes : List (Fin n)} {base x : Point n}
    (hn : axes.Nodup) :
    x ∈ search B p axes base ↔ Valid p axes x ∧ Inside B axes x ∧ Fixed axes base x := by
  induction p, axes, base using search.induct B with
  | case1 p axes base he =>
    have h := (expose_perm B p axes).length_eq
    rw [he, List.length_nil] at h
    have e := List.length_eq_zero_iff.mp h.symm
    subst axes
    rw [search, he]
    simp only [List.mem_filter, List.mem_singleton, List.all_eq_true, decide_eq_true_eq,
      Valid, linear, List.map_nil, List.sum_nil]
    exact ⟨fun ⟨e, hv⟩ => ⟨hv, fun _ hi => by contradiction, fun j _ => congrFun e j⟩,
      fun ⟨hv, _, hf⟩ => ⟨funext fun i => hf i (by simp), hv⟩⟩
  | case2 p axes base i is he ih =>
    have perm := expose_perm B p axes
    rw [he] at perm
    have hnd := List.nodup_cons.mp (perm.nodup_iff.mpr hn)
    have hf : Fixed axes base x ↔ Fixed (i :: is) base x := by
      simp only [Fixed, perm.mem_iff]
    rw [search, he, ← valid_perm perm, ← inside_perm perm, hf]
    simp only [List.mem_flatMap]
    constructor
    · rintro ⟨z, hz, hx⟩
      obtain ⟨hvalid, hbox, hfixed⟩ := (ih z hnd.2).mp hx
      have heq : x i = z := (hfixed i hnd.1).trans (write_self _ _ _)
      subst z
      refine ⟨valid_fiber.mp hvalid, ?_, ?_⟩
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hm
        · exact candidates_bound (mem_branches.mp hz).1
        · exact hbox j hm
      · intro j hj
        have h₁ : j ≠ i := fun e => hj (List.mem_cons.mpr (.inl e))
        exact (hfixed j (fun hm => hj (.tail i hm))).trans (write_ne h₁ _ _)
    · rintro ⟨hv, hb, hfix⟩
      refine ⟨x i, branch_complete hv hb, (ih _ hnd.2).mpr
        ⟨valid_fiber.mpr hv, fun j hj => hb j (.tail i hj), ?_⟩⟩
      intro j hj
      by_cases hji : j = i
      · subst j
        exact (write_self _ _ _).symm
      · rw [write_ne hji]
        exact hfix j (by simp [hji, hj])

def enumerate (p : System n) (B : Nat) : List (Point n) :=
  search B p (List.finRange n) (fun _ => 0)

@[simp] theorem mem_enumerate {p : System n} {B : Nat} {x : Point n} :
    x ∈ enumerate p B ↔ Feasible p x ∧ InBox B x := by
  have hn : (List.finRange n).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hlt he
    have e := congrArg Fin.val he
    simp at e
    omega
  have hm (i : Fin n) : i ∈ List.finRange n := by simp [List.finRange, List.mem_ofFn]
  rw [enumerate, mem_search hn]
  simp only [Fixed, Inside, hm, not_true_eq_false, false_implies, implies_true, and_true,
    true_implies]
  rfl


/-- Round the center of each projected interval. A positive test gives a
point in the fiber. A failure only authorizes further branching. -/
def center (B : Nat) (p : System n) (axes : List (Fin n)) : Point n :=
  fun i =>
    let s := support B p i (axes.erase i)
    (s.lo + s.hi) / 2

def certify (B : Nat) (p : System n) (axes : List (Fin n)) : Bool :=
  let x := center B p axes
  (axes.all fun i => decide ((x i).natAbs ≤ B)) &&
    p.all fun r => decide (linear axes r.a x ≤ r.b)

theorem certify_sound {B : Nat} {p : System n} {axes : List (Fin n)}
    (h : certify B p axes = true) : ∃ x, Valid p axes x ∧ Inside B axes x := by
  simp only [certify, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨_, h.2, h.1⟩

/-- Exact decision procedure. Zero weight rejects, and a certified center
accepts without generating any of the projected integer values. -/
def visit (B : Nat) (p : System n) (axes : List (Fin n)) : Bool :=
  match _he : expose B p axes with
  | [] => p.all fun r => decide (0 ≤ r.b)
  | i :: is =>
    decide (0 < weight (rootScale n B) B p axes) &&
      (certify B p axes || (branches B p i is).any fun z =>
        visit B (fixValue p i z) is)
termination_by axes.length
decreasing_by
  have h := (expose_perm B p axes).length_eq
  rw [_he, List.length_cons] at h
  omega

private theorem lift_point {B : Nat} {p : System n} {i : Fin n} {is : List (Fin n)} {z : Int}
    (hi : i ∉ is) (hz : z.natAbs ≤ B) {x : Point n}
    (hp : Valid (fixValue p i z) is x) (hb : Inside B is x) :
    ∃ y, Valid p (i :: is) y ∧ Inside B (i :: is) y := by
  have hx (j : Fin n) (hj : j ∈ is) : write x i z j = x j :=
    write_ne (fun h : j = i => hi (h ▸ hj)) _ _
  refine ⟨write x i z, valid_fiber.mp ?_, ?_⟩
  · rw [write_self]
    intro r hr
    have e : linear is r.a (write x i z) = linear is r.a x := by
      unfold linear
      rw [List.map_congr_left (g := fun j => r.a j * x j) (fun j hj => by rw [hx j hj])]
    rw [e]
    exact hp r hr
  · intro j hj
    rcases List.mem_cons.mp hj with rfl | hm
    · rw [write_self]
      exact hz
    · rw [hx j hm]
      exact hb j hm

theorem visit_iff {B : Nat} {p : System n} {axes : List (Fin n)} (hn : axes.Nodup) :
    visit B p axes = true ↔ ∃ x, Valid p axes x ∧ Inside B axes x := by
  induction p, axes using visit.induct B with
  | case1 p axes he =>
    have e := (expose_perm B p axes).length_eq
    rw [he, List.length_nil] at e
    have := List.length_eq_zero_iff.mp e.symm
    subst axes
    rw [visit, he]
    simp only [Valid, Inside, linear, List.map_nil, List.sum_nil, List.all_eq_true,
      decide_eq_true_eq]
    exact ⟨fun hv => ⟨fun _ => 0, hv, fun _ h => by contradiction⟩, fun ⟨_, hv, _⟩ => hv⟩
  | case2 p axes i is he ih =>
    have perm := expose_perm B p axes
    rw [he] at perm
    have hnd := List.nodup_cons.mp (perm.nodup_iff.mpr hn)
    rw [visit, he]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, List.any_eq_true]
    constructor
    · rintro ⟨_, hc | ⟨z, hz, hv⟩⟩
      · exact certify_sound hc
      · obtain ⟨x, hx, hb⟩ := (ih z hnd.2).mp hv
        obtain ⟨y, hy, hb'⟩ := lift_point hnd.1 (candidates_bound (mem_branches.mp hz).1) hx hb
        exact ⟨y, (valid_perm perm).mp hy, (inside_perm perm).mp hb'⟩
    · rintro ⟨x, h, hb⟩
      have hp := (valid_perm perm).mpr h
      have hi := (inside_perm perm).mpr hb
      exact ⟨weight_pos (Nat.zero_lt_succ _) h hb, Or.inr ⟨x i, branch_complete hp hi,
        (ih _ hnd.2).mpr ⟨x, valid_fiber.mpr hp, fun j hj => hi j (.tail i hj)⟩⟩⟩

def coordinateDecision (p : System n) (B : Nat) : Bool :=
  visit B p (List.finRange n)

theorem coordinateDecision_iff {p : System n} {B : Nat} :
    coordinateDecision p B = true ↔ ∃ x, Feasible p x ∧ InBox B x := by
  have hm (i : Fin n) : i ∈ List.finRange n := by simp [List.finRange, List.mem_ofFn]
  rw [coordinateDecision, visit_iff]
  · simp only [Inside, hm, true_implies]
    rfl
  · rw [List.nodup_iff_pairwise_ne, List.pairwise_iff_getElem]
    intro i j hi hj hlt he
    have e := congrArg Fin.val he
    simp at e
    omega

def decideBox (p : System n) (B : Nat) : Bool :=
  Oblique.decide (@coordinateDecision) (fun {k} q C => certify C q (List.finRange k)) p B

theorem decideBox_iff {p : System n} {B : Nat} :
    decideBox p B = true ↔ ∃ x, Feasible p x ∧ InBox B x := by
  apply Oblique.decide_iff (fun _ _ => coordinateDecision_iff)
  intro k q C hc
  obtain ⟨x, hp, hb⟩ := certify_sound hc
  exact ⟨x, hp, fun i => hb i (by simp [List.finRange, List.mem_ofFn])⟩

end IP.Gaussian
