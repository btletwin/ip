import IP.IntegralFiber

/-!
# Branching on a strip containing at most one lattice layer

Two inequalities with opposite integer normals give an interval in the
one-dimensional projected lattice. An empty interval certifies infeasibility.
For a singleton, substitute its coordinate and recurse in dimension n−1.
-/

namespace IP.IntegralFiber

open LatticeSearch (unit dot_unit dot_swap)

variable {n : Nat}

private theorem dot_negative (a x : Point n) : dot (fun i => -a i) x = -dot a x := by
  rw [dot_swap _ x, dot_swap a x]
  simpa only [Int.neg_one_mul] using dot_smul x (-1) a

private def withBox (p : System n) (B : Nat) : System n :=
  p ++ ((List.finRange n).map (fun i => ⟨unit i, B⟩) ++
    (List.finRange n).map (fun i => ⟨fun j => -unit i j, B⟩))

private theorem withBox_iff (p : System n) (B : Nat) (x : Point n) :
    Feasible (withBox p B) x ↔ Feasible p x ∧ InBox B x := by
  simp only [Feasible, withBox, List.forall_mem_append, List.forall_mem_map, dot_negative,
    dot_swap (unit _) x, dot_unit, List.finRange, List.mem_ofFn, exists_eq, true_implies]
  constructor
  · rintro ⟨hp,h₁,h₂⟩
    exact ⟨hp, fun i => by have := h₁ i; have := h₂ i; omega⟩
  · rintro ⟨hp,hx⟩
    exact ⟨hp, fun i => by have := hx i; omega, fun i => by have := hx i; omega⟩

/-- Pull back all constraints, including all original box faces, to a fiber. -/
def Chart.fiber (c : Chart (n+1)) (p : System (n+1)) (B : Nat) (u : Int) : System n :=
  (withBox p B).map (c.sliceRow u)

theorem Chart.fiber_iff (c : Chart (n+1)) (p : System (n+1)) (B : Nat) (u : Int)
    (y : Point n) : Feasible (c.fiber p B u) y ↔
    Feasible p (c.decode (Fin.cases u y)) ∧ InBox B (c.decode (Fin.cases u y)) := by
  rw [← withBox_iff]
  simp only [Feasible, Chart.fiber, List.forall_mem_map]
  constructor <;> intro h r hr <;> have := h r hr <;> have := c.sliceRow_eval u r y <;> omega

structure Strip (p : System (n+1)) (B : Nat) where
  chart : Chart (n+1)
  interval : Slab
  thin : interval.mass ≤ 1
  contains : ∀ x, Feasible p x → InBox B x → interval.contains (chart.encode x 0)

/-- Clip the projected integer coordinate using both row bounds. -/
private def candidate {p : System (n+1)} (B : Nat) (r s : {r // r ∈ p}) : Option (Strip p B) :=
  match he : decide (∀ i, s.val.a i = -r.val.a i) with
  | false => none
  | true =>
    let c := normalize r.val.a
    match c.generator == 0 with
    | true => none
    | false =>
      let rows := [(c.generator, r.val.b), (-c.generator, s.val.b)]
      let interval := clip rows (full (c.radius B))
      match ht : decide (interval.mass ≤ 1) with
      | false => none
      | true => some {
        chart := c.toChart
        interval := interval
        thin := of_decide_eq_true ht
        contains := by
          intro x hp hx
          apply clip_contains (in_full.mpr (c.encode_inside hx 0))
          have hu := hp r.val r.property
          have hl := hp s.val s.property
          have hn : s.val.a = fun i => -r.val.a i := funext (of_decide_eq_true he)
          rw [hn, dot_negative] at hl
          have eq := c.normal (c.encode x)
          rw [c.decode_encode] at eq
          simpa only [rows, Compatible, List.forall_mem_cons, List.not_mem_nil,
            false_implies, implies_true, and_true, Int.neg_mul, ← eq] using And.intro hu hl }

/-- Inspect actual input row pairs. The attached membership proofs erase at runtime. -/
def choose (p : System (n+1)) (B : Nat) : Option (Strip p B) :=
  p.attach.findSome? fun r => p.attach.findSome? (candidate B r)

/-- An equality with an impossible residue is rejected before any child
is built. Additional inequalities and the size of the box are arbitrary. -/
theorem choose_empty_equality (a : Point (n+1)) (b : Int) (rest : System (n+1)) (B : Nat)
    (nonzero : ∃ i, a i ≠ 0) (miss : ¬ (normalize a).generator ∣ b) :
    let p := (⟨a,b⟩ : Row _) :: ⟨fun i => -a i,-b⟩ :: rest
    ∃ s, choose p B = some s ∧ s.interval.mass = 0 := by
  let c := normalize a
  obtain ⟨i,hi⟩ := nonzero
  have hn : c.generator ≠ 0 := by
    have h := (image_iff a (a i)).mp ⟨unit i, dot_unit _ _⟩
    intro e
    exact hi (by simpa only [show (normalize a).generator = 0 from e, Int.zero_dvd] using h)
  have hself : ¬ ∀ j, a j = -a j := fun h => hi (by have := h i; omega)
  let s := clip [(c.generator,b),(-c.generator,-b)] (full (c.radius B))
  have hm : s.mass = 0 := by
    apply Classical.byContradiction
    intro h
    have hx : s.contains s.lo := by
      simp only [Slab.mass] at h
      exact ⟨Int.le_refl _, by omega⟩
    have hrows := (clip_iff.mp hx).2
    have hu := hrows _ List.mem_cons_self
    have hl := hrows _ (List.Mem.tail _ List.mem_cons_self)
    apply miss
    refine ⟨s.lo, ?_⟩
    change b = c.generator * s.lo
    change c.generator * s.lo ≤ b at hu
    change -c.generator * s.lo ≤ -b at hl
    rw [Int.neg_mul] at hl
    omega
  have thin : s.mass ≤ 1 := by omega
  let p := (⟨a,b⟩ : Row _) :: ⟨fun j => -a j,-b⟩ :: rest
  let r : {r // r ∈ p} := ⟨⟨a,b⟩, List.mem_cons_self⟩
  let t : {t // t ∈ p} := ⟨⟨fun j => -a j,-b⟩, .tail _ List.mem_cons_self⟩
  have first : candidate B r r = none := by
    unfold candidate
    split
    · rfl
    · exact False.elim (hself (of_decide_eq_true (by assumption)))
  have second : ∃ q, candidate B r t = some q ∧ q.interval.mass = 0 := by
    unfold candidate
    split
    · rename_i h
      exact False.elim (of_decide_eq_false h (fun _ => rfl))
    · dsimp only
      split
      · rename_i h
        exact False.elim (hn (eq_of_beq h))
      · split
        · rename_i h
          exact False.elim (of_decide_eq_false h thin)
        · exact ⟨_, rfl, hm⟩
  obtain ⟨q,hq,hzero⟩ := second
  refine ⟨q, ?_, hzero⟩
  simp [choose, List.attach, List.attachWith, List.findSome?, r, t, p] at first hq ⊢
  rw [first, hq]

private theorem singleton {s : Slab} {z : Int} (hs : s.mass ≤ 1) (hz : s.contains z) :
    s.mass = 1 ∧ z = s.lo := by
  simp only [Slab.mass, Slab.contains] at *
  omega

/-- Evaluate an empty or singleton projected lattice interval with at most one child call. -/
def Strip.run {p : System (n+1)} {B : Nat} (s : Strip p B)
    (next : System n → Nat → Bool) : Bool :=
  match s.interval.mass with
  | 0 => false
  | _+1 => next (s.chart.fiber p B s.interval.lo) (s.chart.radius B)

theorem Strip.run_iff {p : System (n+1)} {B : Nat} (s : Strip p B)
    {next : System n → Nat → Bool}
    (hn : ∀ q C, next q C = true ↔ ∃ y, Feasible q y ∧ InBox C y) :
    s.run next = true ↔ ∃ x, Feasible p x ∧ InBox B x := by
  constructor
  · intro h
    unfold run at h
    split at h
    · contradiction
    · obtain ⟨y, hy, _⟩ := (hn _ _).mp h
      exact ⟨_, (s.chart.fiber_iff ..).mp hy⟩
  · rintro ⟨x, hp, hx⟩
    obtain ⟨hm, hu⟩ := singleton s.thin (s.contains x hp hx)
    rw [run, hm]
    let y := s.chart.encode x
    have he : Fin.cases s.interval.lo (fun i => y i.succ) = y := by
      rw [← hu]
      funext i
      cases i using Fin.cases <;> rfl
    apply (hn _ _).mpr
    refine ⟨fun i => y i.succ, (s.chart.fiber_iff ..).mpr ?_, fun i => s.chart.encode_inside hx i.succ⟩
    rw [he, s.chart.decode_encode]
    exact ⟨hp, hx⟩

end IP.IntegralFiber
