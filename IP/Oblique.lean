import IP.Box
import IP.Interval
import IP.ThinStrip

namespace IP.Slab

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

end IP.Slab

/-!
# A lattice branch along a sheared coordinate

For any integral slope `a`, expose the value `z = x₀ + a·y` of an
integer point `(x₀,y)`. The inverse substitution has integral coefficients
and keeps the tail coordinates in their original box. Pulling back the two
box faces on `x₀` makes each resulting child an exact lattice fiber.
-/

namespace IP.Oblique

variable {n : Nat}

def tail (x : Point (n+1)) : Point n := fun i => x i.succ

def value (a : Point n) (x : Point (n+1)) : Int := x 0 + dot a (tail x)

def lift (a : Point n) (z : Int) (y : Point n) : Point (n+1) :=
  Fin.cases (z - dot a y) y

@[simp] theorem tail_lift (a : Point n) (z : Int) (y : Point n) :
    tail (lift a z y) = y := rfl

@[simp] theorem value_lift (a : Point n) (z : Int) (y : Point n) :
    value a (lift a z y) = z := by simp [value, lift]

@[simp] theorem lift_value (a : Point n) (x : Point (n+1)) :
    lift a (value a x) (tail x) = x := by
  funext i
  exact Fin.cases (motive := fun i => lift a (value a x) (tail x) i = x i)
    (by simp [lift, value]) (fun _ => rfl) i

def residual (r : Row (n+1)) (a : Point n) : Point n :=
  fun i => r.a i.succ - r.a 0 * a i

private theorem dot_swap (a x : Point n) : dot a x = dot x a := by
  simp [dot, Int.mul_comm]

private theorem residual_dot (r : Row (n+1)) (a y : Point n) :
    dot (residual r a) y = dot (tail r.a) y - r.a 0 * dot a y := by
  rw [dot_swap _ y, dot_swap (tail r.a) y, dot_swap a y]
  exact (dot_sub y (tail r.a) _).trans (by rw [dot_smul])

theorem row_lift (r : Row (n+1)) (a : Point n) (z : Int) (y : Point n) :
    dot r.a (lift a z y) = r.a 0 * z + dot (residual r a) y := by
  have he : dot r.a (lift a z y) = r.a 0 * (z - dot a y) + dot (tail r.a) y := by
    simp [dot, lift, tail, List.finRange_succ, Function.comp_def]
  rw [he, residual_dot, Int.mul_sub]
  omega

/-- Substitute the exposed value and retain both original head-coordinate bounds. -/
def fiber (B : Nat) (p : System (n+1)) (a : Point n) (z : Int) : System n :=
  ⟨a, (B : Int) + z⟩ :: ⟨fun i => -a i, (B : Int) - z⟩ ::
    p.map fun r => ⟨residual r a, r.b - r.a 0 * z⟩

private theorem dot_neg (a y : Point n) : dot (fun i => -a i) y = -dot a y := by
  rw [dot_swap _ y, dot_swap a y]
  simpa using dot_smul y (-1) a

theorem fiber_iff (B : Nat) (p : System (n+1)) (a : Point n) (z : Int) (y : Point n) :
    Feasible (fiber B p a z) y ∧ InBox B y ↔
      Feasible p (lift a z y) ∧ InBox B (lift a z y) := by
  have hb : InBox B (lift a z y) ↔ (z - dot a y).natAbs ≤ B ∧ InBox B y := by
    exact ⟨fun h => ⟨h 0, fun i => h i.succ⟩, fun ⟨hh, ht⟩ i =>
      Fin.cases (motive := fun k => ((lift a z y) k).natAbs ≤ B) hh ht i⟩
  simp only [hb, fiber, Feasible, List.forall_mem_cons, List.forall_mem_map, dot_neg, row_lift]
  constructor
  · rintro ⟨⟨h₁, h₂, hrows⟩, hy⟩
    exact ⟨fun r hr => by have := hrows r hr; omega, by omega, hy⟩
  · rintro ⟨hrows, hh, hy⟩
    exact ⟨⟨by omega, by omega, fun r hr => by have := hrows r hr; omega⟩, hy⟩

private theorem dot_bound (c : Point n) {x : Point n} {B : Nat} (hb : InBox B x) :
    (dot c x).natAbs ≤ size c * B := by
  unfold dot size
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, Nat.add_mul]
    apply Nat.le_trans (Int.natAbs_add_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (hb i)) ih

/-- Eliminate the tail box in each transformed row. A row parallel to the
exposed direction has zero residual, so its projected bound is exact. -/
def rows (B : Nat) (p : System (n+1)) (a : Point n) : List (Int × Int) :=
  p.map fun r => (r.a 0, r.b + (size (residual r a) * B : Nat))

def band (B : Nat) (p : System (n+1)) (a : Point n) : Slab :=
  clip (rows B p a) (full (B + size a * B))

theorem value_mem {B : Nat} {p : System (n+1)} {x : Point (n+1)}
    (a : Point n) (hp : Feasible p x) (hx : InBox B x) :
    (band B p a).contains (value a x) := by
  have ht : InBox B (tail x) := fun i => hx i.succ
  apply clip_contains
  · apply in_full.mpr
    exact Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add (hx 0) (dot_bound a ht))
  · intro u hu
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    have he := row_lift r a (value a x) (tail x)
    rw [lift_value] at he
    have := hp r hr
    have := dot_bound (residual r a) ht
    dsimp
    omega

private theorem parallel_bound {B : Nat} {p : System (n+1)} {a : Point n}
    {z : Int} (hz : (band B p a).contains z) {r : Row (n+1)} (hr : r ∈ p)
    (hp : ∀ i, r.a i.succ = r.a 0 * a i) : r.a 0 * z ≤ r.b := by
  have he : residual r a = fun _ => 0 := by funext i; simp [residual, hp]
  have h := (clip_iff.mp hz).2 _ (List.mem_map.mpr ⟨r, hr, rfl⟩)
  simpa [he, size, List.map_const'] using h

/-- A pair of parallel rows bounds the number of exposed integer values
by its rounded strip width, independently of the input box radius. -/
theorem strip_count (B : Nat) {p : System (n+1)} (a : Point n) {hi lo : Row (n+1)}
    (hhi : hi ∈ p) (hlo : lo ∈ p)
    (phi : ∀ i, hi.a i.succ = hi.a 0 * a i)
    (plo : ∀ i, lo.a i.succ = lo.a 0 * a i)
    (hpos : 0 < hi.a 0) (hneg : lo.a 0 < 0) :
    (band B p a).mass ≤ (hi.b / hi.a 0 + lo.b / (-lo.a 0) + 1).toNat := by
  let s := band B p a
  change s.mass ≤ _
  by_cases h : s.lo ≤ s.hi
  · have hu := parallel_bound (a := a) (B := B)
      (show s.contains s.hi from ⟨h, Int.le_refl _⟩) hhi phi
    have hl := parallel_bound (a := a) (B := B)
      (show s.contains s.lo from ⟨Int.le_refl _, h⟩) hlo plo
    have u := (Int.le_ediv_iff_mul_le hpos).mpr (Int.mul_comm _ _ ▸ hu)
    have l := (Int.le_ediv_iff_mul_le (show 0 < -lo.a 0 by omega)).mpr
      (show -s.lo * -lo.a 0 ≤ lo.b by simpa [Int.mul_comm, Int.neg_mul_neg] using hl)
    unfold Slab.mass
    omega
  · unfold Slab.mass
    omega

structure Plan (B : Nat) (p : System (n+1)) where
  slope : Point n
  interval : Slab
  isBand : interval = band B p slope

def plan (B : Nat) (p : System (n+1)) (a : Point n) : Plan B p :=
  ⟨a, band B p a, rfl⟩

/-- Each row with nonzero head coefficient suggests a shear. Exact divisibility
aligns that row with the exposed axis. Rounded slopes also give valid shears. -/
def slope (r : Row (n+1)) : Point n := fun i => r.a i.succ / r.a 0

def consider {B : Nat} {p : System (n+1)} (current : Plan B p) (r : Row (n+1)) :
    Plan B p :=
  match r.a 0 == 0 with
  | true => current
  | false =>
    let candidate := plan B p (slope r)
    match decide (candidate.interval.mass < current.interval.mass) with
    | true => candidate
    | false => current

def bestPlan (B : Nat) (p : System (n+1)) : Plan B p :=
  p.foldl consider (plan B p (fun _ => 0))

def select (B : Nat) (p : System (n+1)) : Option (Plan B p) :=
  let axis := plan B p (fun _ => 0)
  let best := bestPlan B p
  match decide (best.interval.mass < axis.interval.mass) with
  | true => some best
  | false => none

private theorem fold_le {B : Nat} {p : System (n+1)} (rs : System (n+1)) (q : Plan B p) :
    (rs.foldl consider q).interval.mass ≤ q.interval.mass := by
  induction rs generalizing q with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    apply Nat.le_trans (ih (consider q r))
    unfold consider
    split
    · exact Nat.le_refl _
    · dsimp only
      split
      · exact Nat.le_of_lt (of_decide_eq_true (by assumption))
      · exact Nat.le_refl _

/-- The projected integer count before recursion is no larger than any
candidate's count, including when rounding an oblique pair of rows leaves
no integer in the strip. -/
theorem best_le_row {B : Nat} {p : System (n+1)} {r : Row (n+1)} (hr : r ∈ p)
    (hn : r.a 0 ≠ 0) :
    (bestPlan B p).interval.mass ≤ (band B p (slope r)).mass := by
  suffices h : ∀ (rs : System (n+1)) (q : Plan B p), r ∈ rs →
      (rs.foldl consider q).interval.mass ≤ (band B p (slope r)).mass from h p _ hr
  intro rs
  induction rs with
  | nil => simp
  | cons s rs ih =>
    intro q hs
    rcases List.mem_cons.mp hs with rfl | hs
    · apply Nat.le_trans (fold_le rs (consider q r))
      simp only [consider, beq_eq_false_iff_ne.mpr hn]
      split
      · exact Nat.le_refl _
      · exact Nat.le_of_not_gt (of_decide_eq_false (by assumption))
    · exact ih _ hs

theorem selected_of_smaller {B : Nat} {p : System (n+1)} {r : Row (n+1)}
    (hr : r ∈ p) (hn : r.a 0 ≠ 0)
    (hm : (band B p (slope r)).mass < (band B p (fun _ => 0)).mass) :
    select B p = some (bestPlan B p) := by
  have h := Nat.lt_of_le_of_lt (best_le_row hr hn) hm
  simp [select, plan, h]

/-- Test empty and singleton strips first. When a shear leaves multiple
values, try the solver's center certificate before traversing the
interval. Each child restarts the tests in the lower dimension. -/
def decide (base center : {k : Nat} → System k → Nat → Bool) :
    {k : Nat} → System k → Nat → Bool
  | 0, p, B => base p B
  | _+1, p, B =>
    match IntegralFiber.choose p B with
    | some s => s.run (decide (@base) (@center))
    | none =>
      match select B p with
      | none => base p B
      | some q =>
        ((2 ≤ q.interval.mass : Bool) && center p B) ||
          Slab.probe (fun z => decide (@base) (@center) (fiber B p q.slope z) B)
            q.interval.lo q.interval.mass

theorem decide_iff {base center : {k : Nat} → System k → Nat → Bool}
    (hbase : ∀ {k : Nat} (p : System k) (B : Nat),
      base p B = true ↔ ∃ x, Feasible p x ∧ InBox B x)
    (hcenter : ∀ {k : Nat} (p : System k) (B : Nat),
      center p B = true → ∃ x, Feasible p x ∧ InBox B x) {p : System n} {B : Nat} :
    decide (@base) (@center) p B = true ↔ ∃ x, Feasible p x ∧ InBox B x := by
  induction n generalizing B with
  | zero => exact hbase _ _
  | succ n ih =>
    rw [decide]
    split
    · rename_i s _
      exact s.run_iff (fun _ _ => ih)
    split
    · exact hbase _ _
    · rename_i q hq
      rw [Bool.or_eq_true, Bool.and_eq_true, Slab.probe_iff]
      constructor
      · rintro (⟨_, hc⟩ | ⟨z, _, _, hz⟩)
        · exact hcenter _ _ hc
        · obtain ⟨y, hy⟩ := ih.mp hz
          exact ⟨_, (fiber_iff _ _ _ _ _).mp hy⟩
      · rintro ⟨x, hp, hx⟩
        have hm := value_mem q.slope hp hx
        rw [← q.isBand] at hm
        have hf := (fiber_iff B p q.slope (value q.slope x) (tail x)).mpr (by
          rw [lift_value]; exact ⟨hp, hx⟩)
        refine .inr ⟨value q.slope x, hm.1, ?_, ih.mpr ⟨_, hf⟩⟩
        unfold Slab.mass
        have := hm.2
        omega

end IP.Oblique
