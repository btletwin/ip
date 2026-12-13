import IP.Rational

/-!
# A common two-plane envelope for one transferred coordinate

This is an exact rational construction in the rank-one case of Lemma 5.1
of *Integer Programming by Nested Projections*. The first coordinate is
vertical. The input is any finite rational system with two additional
vertical box faces. Horizontal coordinates can be coupled arbitrarily.

We maximize the difference between two vertical values at a shared base
point by Fourier–Motzkin elimination. Every derived inequality retains
one valid supporting plane from each copy of the system. The tightest
upper bound on the difference gives a common strip and back-substitution
finds a fiber reaching its full width. Elimination can grow the number of
intermediate inequalities substantially.
-/

namespace IP.Transfer

open IP.Rational (Coeff)

variable {n k : Nat}

def linear (a x : Coeff n) : Rat :=
  ((List.finRange n).map fun i => a i * x i).sum

def Sat (p : Rational.System n) (x : Coeff n) : Prop :=
  ∀ r ∈ p, linear r.a x ≤ r.b

def cons (z : Rat) (x : Coeff n) : Coeff (n+1) := Fin.cases z x

def tail (x : Coeff (n+1)) : Coeff n := fun i => x i.succ

theorem linear_split (a x : Coeff (n+1)) :
    linear a x = a 0 * x 0 + linear (tail a) (tail x) := by
  simp [linear, List.finRange_succ, tail, Function.comp_def]

theorem linear_cons (a : Coeff (n+1)) (z : Rat) (x : Coeff n) :
    linear a (cons z x) = a 0 * z + linear (tail a) x :=
  linear_split _ _

private def combine (u v : Rat) (a b : Coeff n) : Coeff n :=
  fun i => u * a i + v * b i

private theorem linear_combine (u v : Rat) (a b x : Coeff n) :
    linear (combine u v a b) x = u * linear a x + v * linear b x := by
  unfold linear
  induction List.finRange n with
  | nil => simp [Rat.zero_add]
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, combine]
    grind

private def mix (u v : Rat) (r s : Rational.Row n) : Rational.Row n :=
  ⟨combine u v r.a s.a, u * r.b + v * s.b⟩

private theorem mix_valid (x : Coeff n) {u v : Rat} {r s : Rational.Row n}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hr : linear r.a x ≤ r.b) (hs : linear s.a x ≤ s.b) :
    linear (mix u v r s).a x ≤ (mix u v r s).b := by
  rw [mix, linear_combine]
  exact Rat.le_trans (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left hr hu))
    (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left hs hv))

/-- `a` multiplies the still active variables. `hi` and `lo` record the
contributions of the two original copies. -/
structure Cut (n k : Nat) where
  a : Coeff k
  hi : Rational.Row (n+1)
  lo : Rational.Row (n+1)

abbrev Table (n k : Nat) := List (Cut n k)

def Cut.slope (r : Cut n k) : Rat := r.hi.a 0

def Cut.rhs (r : Cut n k) : Rat := r.hi.b + r.lo.b

def Cut.holds (r : Cut n k) (x : Coeff k) (z : Rat) : Prop :=
  linear r.a x + r.slope * z ≤ r.rhs

def Fits (rs : Table n k) (x : Coeff k) (z : Rat) : Prop :=
  ∀ r ∈ rs, r.holds x z

def Cut.drop (r : Cut n (k+1)) : Cut n k := ⟨tail r.a, r.hi, r.lo⟩

def Cut.pair (r s : Cut n (k+1)) : Cut n k :=
  let u := -s.a 0
  let v := r.a 0
  ⟨combine u v (tail r.a) (tail s.a), mix u v r.hi s.hi, mix u v r.lo s.lo⟩

def positive (rs : Table n (k+1)) : Table n (k+1) :=
  rs.filter fun r => decide (0 < r.a 0)

def negative (rs : Table n (k+1)) : Table n (k+1) :=
  rs.filter fun r => decide (r.a 0 < 0)

def eliminate (rs : Table n (k+1)) : Table n k :=
  ((rs.filter fun r => decide (r.a 0 = 0)).map Cut.drop) ++
    (positive rs).flatMap fun r => (negative rs).map (Cut.pair r)

private theorem all_eliminate {rs : Table n (k+1)} {P : Cut n k → Prop}
    (hz : ∀ r ∈ rs, r.a 0 = 0 → P r.drop)
    (hp : ∀ r ∈ rs, ∀ s ∈ rs, 0 < r.a 0 → s.a 0 < 0 → P (r.pair s)) :
    ∀ t ∈ eliminate rs, P t := by
  intro t ht
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp ht
    simp only [List.mem_filter, decide_eq_true_eq] at hr
    exact hz r hr.1 hr.2
  · obtain ⟨r, hr, ht⟩ := List.mem_flatMap.mp ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    simp only [positive, negative, List.mem_filter, decide_eq_true_eq] at hr hs
    exact hp r hr.1 s hs.1 hr.2 hs.2

def Cut.rest (r : Cut n (k+1)) (x : Coeff k) (z : Rat) : Rat :=
  r.rhs - linear (tail r.a) x - r.slope * z

private theorem head_bound (r : Cut n (k+1)) (x : Coeff (k+1)) (z : Rat) :
    r.holds x z ↔ r.a 0 * x 0 ≤ r.rest (tail x) z := by
  rw [Cut.holds, linear_split, Cut.rest]
  grind

private theorem drop_iff (r : Cut n (k+1)) (x : Coeff k) (z : Rat) :
    r.drop.holds x z ↔ 0 ≤ r.rest x z := by
  change linear (tail r.a) x + r.slope * z ≤ r.rhs ↔ _
  unfold Cut.rest
  grind

private theorem pair_iff (r s : Cut n (k+1)) (x : Coeff k) (z : Rat) :
    (r.pair s).holds x z ↔ s.a 0 * r.rest x z ≤ r.a 0 * s.rest x z := by
  simp only [Cut.holds, Cut.rest, Cut.pair, Cut.rhs, Cut.slope, mix, linear_combine]
  unfold combine
  grind

theorem eliminate_fits {rs : Table n (k+1)} {x : Coeff (k+1)} {z : Rat}
    (h : Fits rs x z) : Fits (eliminate rs) (tail x) z := by
  apply all_eliminate
  · intro r hr hz
    have he := (head_bound _ _ _).mp (h _ hr)
    rwa [drop_iff, ← Rat.zero_mul (x 0), ← hz]
  · intro r hr s hs hp hn
    rw [pair_iff]
    have hu := Rat.mul_le_mul_of_nonneg_left ((head_bound _ _ _).mp (h _ hr))
      (show 0 ≤ -s.a 0 by grind)
    have hl := Rat.mul_le_mul_of_nonneg_left ((head_bound _ _ _).mp (h _ hs)) (Rat.le_of_lt hp)
    grind

private theorem le_min {a b c : Rat} : c ≤ min a b ↔ c ≤ a ∧ c ≤ b := by
  simp only [Min.min, Rat.instMin, minOfLe]
  split <;> grind

private theorem max_le {a b c : Rat} : max a b ≤ c ↔ a ≤ c ∧ b ≤ c := by
  simp only [Max.max, Rat.instMax, maxOfLe]
  split <;> grind

/-- Intersect upper and lower half-lines. The initial zero is just a
choice of representative for an unconstrained variable. -/
def clamp (us ls : List Rat) : Rat := us.foldr min (ls.foldr max 0)

private theorem clamp_spec (us ls : List Rat) (h : ∀ u ∈ us, ∀ l ∈ ls, l ≤ u) :
    (∀ u ∈ us, clamp us ls ≤ u) ∧ (∀ l ∈ ls, l ≤ clamp us ls) := by
  induction us with
  | nil =>
    refine ⟨by simp, ?_⟩
    change ∀ l ∈ ls, l ≤ ls.foldr max 0
    clear h
    induction ls with
    | nil => simp
    | cons l ls ih =>
      have hl := max_le.mp (Rat.le_refl (a := max l (ls.foldr max 0)))
      exact List.forall_mem_cons.mpr ⟨hl.1, fun x hx => Rat.le_trans (ih x hx) hl.2⟩
  | cons u us ih =>
    obtain ⟨hu, ht⟩ := List.forall_mem_cons.mp h
    obtain ⟨iup, ilo⟩ := ih ht
    have hs := le_min.mp (Rat.le_refl (a := min u (clamp us ls)))
    exact ⟨List.forall_mem_cons.mpr ⟨hs.1, fun t h => Rat.le_trans hs.2 (iup t h)⟩,
      fun t h => le_min.mpr ⟨hu t h, ilo t h⟩⟩

def bound (x : Coeff k) (z : Rat) (r : Cut n (k+1)) : Rat :=
  r.rest x z / r.a 0

def back (rs : Table n (k+1)) (x : Coeff k) (z : Rat) : Rat :=
  clamp ((positive rs).map (bound x z)) ((negative rs).map (bound x z))

private theorem ratio_spec {a b c d : Rat} (ha : 0 < a) (hb : b < 0)
    (h : b*c ≤ a*d) : d/b ≤ c/a := by
  have hh : d/b = (-d)/(-b) := by
    have hb' : b ≠ 0 := by grind
    have hneg : -b ≠ 0 := by grind
    have e₁ := Rat.div_mul_cancel (a := d) hb'
    have e₂ := Rat.div_mul_cancel (a := -d) hneg
    apply Rat.le_antisymm
    · exact Rat.le_of_mul_le_mul_right (by grind) (show 0 < -b by grind)
    · exact Rat.le_of_mul_le_mul_right (by grind) (show 0 < -b by grind)
  rw [hh, ← Rat.not_lt, Rat.div_lt_iff ha, Rat.div_def (-d), Rat.mul_comm _ a,
    ← Rat.mul_assoc, ← Rat.div_def, Rat.lt_div_iff (show 0 < -b by grind), Rat.not_lt]
  grind

private theorem back_fits {rs : Table n (k+1)} {x : Coeff k} {z : Rat}
    (h : Fits (eliminate rs) x z) :
    Fits rs (cons (back rs x z) x) z := by
  have hb := clamp_spec ((positive rs).map (bound x z)) ((negative rs).map (bound x z))
  have hp : ∀ u ∈ (positive rs).map (bound x z), ∀ l ∈ (negative rs).map (bound x z), l ≤ u := by
    intro u hu l hl
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hl
    have he := h (r.pair s) (List.mem_append_right _
      (List.mem_flatMap.mpr ⟨r, hr, List.mem_map.mpr ⟨s, hs, rfl⟩⟩))
    simp only [positive, negative, List.mem_filter, decide_eq_true_eq] at hr hs
    exact ratio_spec hr.2 hs.2 ((pair_iff r s x z).mp he)
  obtain ⟨hu, hl⟩ := hb hp
  intro r hr
  rw [head_bound]
  change r.a 0 * back rs x z ≤ r.rest x z
  by_cases hpos : 0 < r.a 0
  · have hh : back rs x z ≤ r.rest x z / r.a 0 :=
      hu _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hpos⟩, rfl⟩)
    rw [← Rat.not_lt, Rat.div_lt_iff hpos, Rat.not_lt, Rat.mul_comm] at hh
    exact hh
  by_cases hneg : r.a 0 < 0
  · have hh : r.rest x z / r.a 0 ≤ back rs x z :=
      hl _ (List.mem_map.mpr ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true hneg⟩, rfl⟩)
    have hw := Rat.mul_le_mul_of_nonneg_right hh (show 0 ≤ -r.a 0 by grind)
    have he := Rat.div_mul_cancel (a := r.rest x z) (show r.a 0 ≠ 0 by grind)
    grind
  have he : r.a 0 = 0 := by grind
  have hh := h _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨r, List.mem_filter.mpr ⟨hr, decide_eq_true he⟩, rfl⟩))
  rw [he, Rat.zero_mul]
  exact (drop_iff r x z).mp hh

/-- Eliminate all variables except the vertical difference. -/
def project : {k : Nat} → Table n k → Table n 0
  | 0, rs => rs
  | _+1, rs => project (eliminate rs)

/-- Recover one complete common base point and lower vertical coordinate. -/
def recover (z : Rat) : {k : Nat} → Table n k → Coeff k
  | 0, _ => Fin.elim0
  | _+1, rs =>
    let x := recover z (eliminate rs)
    cons (back rs x z) x

theorem project_fits {rs : Table n k} {x : Coeff k} {z : Rat} (h : Fits rs x z) :
    Fits (project rs) Fin.elim0 z := by
  induction k with
  | zero =>
    have e : x = Fin.elim0 := funext fun i => Fin.elim0 i
    rw [e] at h
    exact h
  | succ _ ih => exact ih (eliminate_fits h)

theorem recover_fits {rs : Table n k} {z : Rat} (h : Fits (project rs) Fin.elim0 z) :
    Fits rs (recover z rs) z := by
  induction k with
  | zero => exact h
  | succ _ ih => exact back_fits (ih (rs := eliminate rs) h)

/-! ## Tracing the two supporting planes -/

/-- The active linear part is the sum of the two original linear forms.
Each form separately gives a valid inequality on the input. -/
def Linked (p : Rational.System (n+1)) (rs : Table n k) : Prop :=
  ∀ w : Coeff (n+1), ∃ x : Coeff k, ∀ r ∈ rs,
    linear r.hi.a w + linear r.lo.a w = linear r.a x ∧
      (Sat p w → linear r.hi.a w ≤ r.hi.b ∧ linear r.lo.a w ≤ r.lo.b)

private theorem eliminate_linked {p : Rational.System (n+1)} {rs : Table n (k+1)}
    (h : Linked p rs) : Linked p (eliminate rs) := by
  intro w
  obtain ⟨x, hx⟩ := h w
  refine ⟨tail x, all_eliminate ?_ ?_⟩
  · intro r hr hz
    obtain ⟨e, v⟩ := hx r hr
    rw [linear_split r.a, hz, Rat.zero_mul, Rat.zero_add] at e
    exact ⟨e, v⟩
  · intro r hr s hs hp hn
    obtain ⟨er, vr⟩ := hx r hr
    obtain ⟨es, vs⟩ := hx s hs
    constructor
    · simp only [Cut.pair, mix, linear_combine]
      rw [linear_split r.a] at er
      rw [linear_split s.a] at es
      grind
    · intro hw
      have hu : 0 ≤ -s.a 0 := by grind
      exact ⟨mix_valid w hu (Rat.le_of_lt hp) (vr hw).1 (vs hw).1,
        mix_valid w hu (Rat.le_of_lt hp) (vr hw).2 (vs hw).2⟩

theorem project_linked {p : Rational.System (n+1)} {rs : Table n k}
    (h : Linked p rs) : Linked p (project rs) := by
  induction k with
  | zero => exact h
  | succ _ ih => exact ih (eliminate_linked h)

private def nullRow (n : Nat) : Rational.Row n := ⟨fun _ => 0, 0⟩

private theorem linear_zero (x : Coeff n) : linear (fun _ => 0) x = 0 := by
  unfold linear
  induction List.finRange n with
  | nil => rfl
  | cons i is ih => rw [List.map_cons, List.sum_cons, ih, Rat.zero_mul, Rat.zero_add]

def raiseBy (w : Coeff (n+1)) (z : Rat) : Coeff (n+1) :=
  cons (w 0 + z) (tail w)

private theorem linear_raise (a w : Coeff (n+1)) (z : Rat) :
    linear a (raiseBy w z) = linear a w + a 0*z := by
  rw [raiseBy, linear_cons, linear_split a w, Rat.mul_add]
  grind

/-- Lift a common base w and a free vertical difference z to two copies
of the input system, at w+z·e₁ and w. -/
def coupled (p : Rational.System (n+1)) : Table n (n+1) :=
  (p.map fun r => ⟨r.a, r, nullRow _⟩) ++ (p.map fun r => ⟨r.a, nullRow _, r⟩)

theorem coupled_linked (p : Rational.System (n+1)) : Linked p (coupled p) := by
  intro w
  refine ⟨w, ?_⟩
  intro r hr
  rcases List.mem_append.mp hr with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    simp only [nullRow, linear_zero, Rat.add_zero]
    exact ⟨True.intro, fun hw => ⟨hw s hs, Rat.le_refl⟩⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
    simp only [nullRow, linear_zero, Rat.zero_add]
    exact ⟨True.intro, fun hw => ⟨Rat.le_refl, hw s hs⟩⟩

theorem coupled_iff {p : Rational.System (n+1)} {w : Coeff (n+1)} {z : Rat} :
    Fits (coupled p) w z ↔ Sat p (raiseBy w z) ∧ Sat p w := by
  simp only [Fits, coupled, List.forall_mem_append, List.forall_mem_map,
    Cut.holds, Cut.slope, Cut.rhs, nullRow, Sat, linear_raise,
    Rat.zero_add, Rat.add_zero, Rat.zero_mul]

/-- A symmetric vertical box. Its horizontal projection is unrestricted. -/
def top (n : Nat) (R : Rat) : Rational.Row (n+1) :=
  ⟨cons 1 (fun _ => 0), R⟩

def bottom (n : Nat) (R : Rat) : Rational.Row (n+1) :=
  ⟨cons (-1) (fun _ => 0), R⟩

def body (R : Rat) (p : Rational.System (n+1)) : Rational.System (n+1) :=
  top n R :: bottom n R :: p

private theorem top_value (R : Rat) (w : Coeff (n+1)) : linear (top n R).a w = w 0 := by
  rw [linear_split]
  change 1 * w 0 + linear (fun _ => 0) (tail w) = _
  rw [linear_zero, Rat.one_mul, Rat.add_zero]

private theorem bottom_value (R : Rat) (w : Coeff (n+1)) :
    linear (bottom n R).a w = -(w 0) := by
  rw [linear_split]
  change -1 * w 0 + linear (fun _ => 0) (tail w) = _
  rw [linear_zero, Rat.neg_mul, Rat.one_mul, Rat.add_zero]

theorem sat_body {p : Rational.System (n+1)} {R : Rat} {x : Coeff (n+1)} :
    Sat (body R p) x ↔ x 0 ≤ R ∧ -x 0 ≤ R ∧ Sat p x := by
  simp only [Sat, body, List.forall_mem_cons, top_value, bottom_value]
  rfl

/-! ## Choosing the tightest gap bound -/

private def seed (n : Nat) (R : Rat) : Cut n 0 := ⟨Fin.elim0, top n R, bottom n R⟩

def candidates (R : Rat) (p : Rational.System (n+1)) : Table n 0 :=
  seed n R :: (project (coupled (body R p))).filter fun r => decide (0 < r.slope)

def widthOf (r : Cut n 0) : Rat := r.rhs / r.slope

private def order (r s : Cut n 0) : Bool := decide (widthOf r ≤ widthOf s)

def best (R : Rat) (p : Rational.System (n+1)) : Cut n 0 :=
  ((candidates R p).mergeSort order).headD (seed n R)

def width (R : Rat) (p : Rational.System (n+1)) : Rat :=
  widthOf (best R p)

def witness (R : Rat) (p : Rational.System (n+1)) : Coeff (n+1) :=
  recover (width R p) (coupled (body R p))

variable {p : Rational.System (n+1)} {R : Rat}

private theorem best_spec (R : Rat) (p : Rational.System (n+1)) :
    best R p ∈ candidates R p ∧ ∀ r ∈ candidates R p, width R p ≤ widthOf r := by
  have tr : ∀ r s t : Cut n 0, order r s = true → order s t = true → order r t = true := by
    simp only [order, decide_eq_true_eq]
    exact fun _ _ _ => Rat.le_trans
  have tot : ∀ r s : Cut n 0, (order r s || order s r) = true := by
    simp only [Bool.or_eq_true, order, decide_eq_true_eq]
    exact fun r s => Rat.le_total
  have h := List.sorted_mergeSort tr tot (candidates R p)
  have hm (r : Cut n 0) : r ∈ candidates R p ↔ r ∈ (candidates R p).mergeSort order :=
    List.mem_mergeSort.symm
  unfold width best
  simp only [hm]
  cases he : (candidates R p).mergeSort order with
  | nil =>
    have hx := (hm (seed n R)).mp List.mem_cons_self
    rw [he] at hx
    contradiction
  | cons r rs =>
    rw [he] at h
    refine ⟨List.mem_cons_self, List.forall_mem_cons.mpr ⟨Rat.le_refl, ?_⟩⟩
    intro t ht
    exact of_decide_eq_true ((List.pairwise_cons.mp h).1 t ht)

theorem best_positive (R : Rat) (p : Rational.System (n+1)) :
    0 < (best R p).slope := by
  rcases List.mem_cons.mp (best_spec R p).1 with he | he
  · rw [he]
    exact (by decide : (0 : Rat) < 1)
  · exact of_decide_eq_true (List.mem_filter.mp he).2

theorem best_width (R : Rat) (p : Rational.System (n+1)) :
    (best R p).slope * width R p = (best R p).rhs := by
  rw [width, widthOf, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt (best_positive R p))]

theorem supports (R : Rat) (p : Rational.System (n+1)) (w : Coeff (n+1)) :
    let r := best R p
    linear r.hi.a w + linear r.lo.a w = 0 ∧
      (Sat (body R p) w → linear r.hi.a w ≤ r.hi.b ∧ linear r.lo.a w ≤ r.lo.b) := by
  dsimp only
  rcases List.mem_cons.mp (best_spec R p).1 with he | he
  · rw [he]
    simp only [seed, top_value, bottom_value, sat_body]
    exact ⟨by grind, fun h => ⟨h.1, h.2.1⟩⟩
  · obtain ⟨x, hx⟩ := project_linked (coupled_linked (body R p)) w
    obtain ⟨e, v⟩ := hx _ (List.mem_filter.mp he).1
    have hz : linear (best R p).a x = 0 := by simp [linear]
    rw [hz] at e
    exact ⟨e, v⟩

theorem gap_le {w : Coeff (n+1)} {z : Rat} (hh : Sat (body R p) (raiseBy w z))
    (hl : Sat (body R p) w) : z ≤ width R p := by
  have e := (supports R p w).1
  have h₁ := ((supports R p _).2 hh).1
  have h₂ := ((supports R p _).2 hl).2
  rw [linear_raise] at h₁
  apply Rat.le_of_mul_le_mul_left _ (best_positive R p)
  rw [best_width]
  unfold Cut.slope Cut.rhs
  grind

private theorem width_fits {w : Coeff (n+1)} (hw : Sat (body R p) w) :
    Fits (project (coupled (body R p))) Fin.elim0 (width R p) := by
  have e : raiseBy w 0 = w := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact Rat.add_zero _
    · rfl
  have h₀ := project_fits (coupled_iff.mpr ⟨show Sat (body R p) (raiseBy w 0) from (by rw [e]; exact hw), hw⟩)
  have hwidth : 0 ≤ width R p := gap_le (by rw [e]; exact hw) hw
  intro r hr
  have hz := h₀ r hr
  simp only [Cut.holds, show linear r.a Fin.elim0 = 0 by simp [linear], Rat.zero_add,
    Rat.mul_zero] at hz ⊢
  by_cases hp : 0 < r.slope
  · have h : width R p ≤ r.rhs / r.slope :=
      (best_spec R p).2 r (List.mem_cons.mpr (.inr (List.mem_filter.mpr ⟨hr, decide_eq_true hp⟩)))
    rwa [← Rat.not_lt, Rat.div_lt_iff hp, Rat.not_lt, Rat.mul_comm] at h
  · have hn := Rat.mul_nonneg (show 0 ≤ -r.slope by grind) hwidth
    grind

/-- The computed vertical width is attained above one common base point. -/
theorem attained {w : Coeff (n+1)} (hw : Sat (body R p) w) :
    Sat (body R p) (raiseBy (witness R p) (width R p)) ∧ Sat (body R p) (witness R p) :=
  coupled_iff.mp (recover_fits (width_fits hw))

/-! ## The common strip and its relaxation -/

/-- Membership in the fiber difference at horizontal coordinate x. -/
def Difference (p : Rational.System (n+1)) (x : Coeff n) (z : Rat) : Prop :=
  ∃ y, Sat p (cons (y+z) x) ∧ Sat p (cons y x)

def Interval (w z : Rat) : Prop := -w ≤ z ∧ z ≤ w

private theorem opposite {x : Coeff n} {z : Rat} (h : Difference p x z) :
    Difference p x (-z) := by
  obtain ⟨y, hh, hl⟩ := h
  exact ⟨y+z, by rw [show y + z + -z = y by grind]; exact hl, hh⟩

theorem max_width {x : Coeff n} {z : Rat} (h : Difference (body R p) x z) :
    z ≤ width R p := by
  obtain ⟨y, hh, hl⟩ := h
  exact gap_le (w := cons y x) (z := z) hh hl

private theorem shorten {x : Coeff n} {z d : Rat}
    (h : Difference p x z) (hd : 0 ≤ d) (hle : d ≤ z) : Difference p x d := by
  obtain ⟨y, hh, hl⟩ := h
  refine ⟨y, ?_, hl⟩
  intro r hr
  have h₁ := hh r hr
  have h₂ := hl r hr
  rw [linear_cons] at h₁ h₂ ⊢
  rcases Rat.le_total (a := 0) (b := r.a 0) with hp | hn
  · have := Rat.mul_le_mul_of_nonneg_left hle hp
    grind
  · have := Rat.mul_nonneg (show 0 ≤ -r.a 0 by grind) hd
    grind

private theorem fill {x : Coeff n} {W d : Rat}
    (h : Difference p x W) (hd : Interval W d) : Difference p x d := by
  rcases Rat.le_total (a := 0) (b := d) with hp | hn
  · exact shorten h hp hd.2
  · have := opposite (shorten h (d := -d) (by grind) (by have := hd.1; grind))
    rwa [show - -d = d by grind] at this

private theorem cons_tail (w : Coeff (n+1)) : cons (w 0) (tail w) = w := by
  funext i
  exact Fin.cases (motive := fun i => cons (w 0) (tail w) i = w i) rfl (fun _ => rfl) i

/-- The constructed witness realizes exactly the full difference interval. -/
theorem witness_difference {w : Coeff (n+1)} (hw : Sat (body R p) w) (z : Rat) :
    Difference (body R p) (tail (witness R p)) z ↔ Interval (width R p) z := by
  constructor
  · intro h
    have hn := max_width (opposite h)
    exact ⟨by grind, max_width h⟩
  · intro hz
    have h := attained hw
    exact fill ⟨witness R p 0, h.1, by rw [cons_tail]; exact h.2⟩ hz

def check (p : Rational.System n) (w : Coeff n) : Bool :=
  p.all fun r => decide (linear r.a w ≤ r.b)

@[simp] theorem check_iff {p : Rational.System n} {w : Coeff n} :
    check p w = true ↔ Sat p w := by simp [check, Sat]

/-- The same computation also detects empty input systems. -/
theorem feasible_iff (R : Rat) (p : Rational.System (n+1)) :
    check (body R p) (witness R p) = true ↔ ∃ w, Sat (body R p) w := by
  rw [check_iff]
  exact ⟨fun h => ⟨_, h⟩, fun ⟨_, h⟩ => (attained h).2⟩

def usable (R : Rat) (p : Rational.System (n+1)) : Bool :=
  check (body R p) (witness R p) && decide (0 < width R p)

/-- The envelope has positive width exactly on inputs with a nondegenerate
vertical fiber. -/
theorem usable_iff (R : Rat) (p : Rational.System (n+1)) :
    usable R p = true ↔ ∃ x z, 0 < z ∧ Difference (body R p) x z := by
  simp only [usable, Bool.and_eq_true, feasible_iff, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨w, hw⟩, h⟩
    exact ⟨_, width R p, h, (witness_difference hw _).mpr ⟨by grind, Rat.le_refl⟩⟩
  · rintro ⟨x, z, hz, hd⟩
    have h := max_width hd
    obtain ⟨y, _, hy⟩ := hd
    exact ⟨⟨_, hy⟩, by grind⟩

/-- Normalizing the two rows by their common positive total slack makes
the margins independent of the coordinate scale. -/
def normalize (c t : Rat) (r : Rational.Row n) : Rational.Row n :=
  ⟨fun i => c⁻¹ * r.a i, c⁻¹ * r.b + t⟩

private theorem normalized_iff {c : Rat} (hc : 0 < c) (t : Rat)
    (r : Rational.Row n) (w : Coeff n) :
    linear (normalize c t r).a w ≤ (normalize c t r).b ↔ linear r.a w ≤ r.b + t*c := by
  have he : linear (normalize c t r).a w = c⁻¹ * linear r.a w := by
    unfold linear
    induction List.finRange n with
    | nil => simp
    | cons i is ih =>
      rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Rat.mul_add]
      exact congrArg (· + c⁻¹ * (is.map fun i => r.a i * w i).sum)
        (Rat.mul_assoc _ _ _)
  rw [he]
  have hi := Rat.inv_pos.mpr hc
  have eh : c⁻¹ * (r.b + t*c) = c⁻¹ * r.b + t := by
    rw [Rat.mul_add, Rat.mul_comm t, ← Rat.mul_assoc, Rat.inv_mul_cancel c (Rat.ne_of_gt hc),
      Rat.one_mul]
  change c⁻¹ * linear r.a w ≤ c⁻¹ * r.b + t ↔ _
  rw [← eh]
  exact ⟨fun h => Rat.le_of_mul_le_mul_left h hi,
    fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hi)⟩

/-- Two common supporting half-spaces, offset by t normalized units.
The draft's P and P⁺ are obtained with t = 1 and t = 2, respectively. -/
def strip (R : Rat) (p : Rational.System (n+1)) (t : Rat) : Rational.System (n+1) :=
  let r := best R p
  [normalize r.rhs t r.hi, normalize r.rhs t r.lo]

def envelope (R : Rat) (p : Rational.System (n+1)) := strip R p 1

def relax (p : Rational.System n) : Rational.System n :=
  p.map fun r => ⟨r.a, r.b + 1⟩

theorem relax_eq (R : Rat) (p : Rational.System (n+1)) :
    relax (envelope R p) = strip R p 2 := by
  have h (r : Rational.Row (n+1)) (c : Rat) :
      (⟨(normalize c 1 r).a, (normalize c 1 r).b + 1⟩ : Rational.Row (n+1)) = normalize c 2 r := by
    simp only [normalize]
    congr 1
    grind
  simp only [relax, envelope, strip, List.map_cons, List.map_nil, h]

private theorem rhs_pos (hw : 0 < width R p) : 0 < (best R p).rhs := by
  rw [← best_width]
  exact Rat.mul_pos (best_positive R p) hw

private theorem strip_iff (hw : 0 < width R p) (t : Rat) (w : Coeff (n+1)) :
    let r := best R p
    Sat (strip R p t) w ↔
      linear r.hi.a w ≤ r.hi.b + t*r.rhs ∧ linear r.lo.a w ≤ r.lo.b + t*r.rhs := by
  simp [Sat, strip, normalized_iff (rhs_pos hw)]

/-- Unit slack on the entire input body, including its boundary. -/
theorem slack (hw : 0 < width R p) {w : Coeff (n+1)} (hs : Sat (body R p) w) :
    ∀ r ∈ envelope R p, linear r.a w + 1 ≤ r.b := by
  obtain ⟨hh, hl⟩ := (supports R p w).2 hs
  have h₀ := (strip_iff hw 0 w).mpr ⟨by rwa [Rat.zero_mul, Rat.add_zero],
    by rwa [Rat.zero_mul, Rat.add_zero]⟩
  simpa [Sat, envelope, strip, normalize, Rat.add_zero, Rat.add_le_add_right] using h₀

/-- The left endpoint of the expanded strip over x. -/
def leftEnd (R : Rat) (p : Rational.System (n+1)) (x : Coeff n) : Rat :=
  let r := best R p
  (-r.lo.b - 2*r.rhs - linear r.hi.a (cons 0 x)) / r.slope

private theorem shift_value (R : Rat) (p : Rational.System (n+1)) (x : Coeff n)
    (y z : Rat) :
    let r := best R p
    linear r.hi.a (cons (y+z) x) = linear r.hi.a (cons y x) + r.slope * z :=
  linear_raise _ (cons y x) z

private theorem expanded_top (hw : 0 < width R p) (x : Coeff n) :
    Difference (strip R p 2) x (5*width R p) := by
  let r := best R p
  let y := leftEnd R p x
  refine ⟨y, ?_⟩
  have he : linear r.hi.a (cons y x) = -r.lo.b - 2*r.rhs := by
    have hx : y * r.slope = -r.lo.b - 2*r.rhs - linear r.hi.a (cons 0 x) :=
      Rat.div_mul_cancel (Rat.ne_of_gt (best_positive R p))
    have hv := shift_value R p x 0 y
    rw [Rat.zero_add] at hv
    change linear r.hi.a (cons y x) = linear r.hi.a (cons 0 x) + r.slope*y at hv
    grind
  have hh : linear r.hi.a (cons (y+5*width R p) x) = r.hi.b + 2*r.rhs := by
    rw [show linear r.hi.a (cons (y+5*width R p) x) =
      linear r.hi.a (cons y x) + r.slope * (5*width R p) from shift_value R p x _ _,
      he, Rat.mul_comm 5, ← Rat.mul_assoc, show r.slope * width R p = r.rhs from best_width R p]
    unfold Cut.rhs
    grind
  have hlo : linear r.hi.a (cons y x) + linear r.lo.a (cons y x) = 0 :=
    (supports R p _).1
  have hhi : linear r.hi.a (cons (y+5*width R p) x) +
      linear r.lo.a (cons (y+5*width R p) x) = 0 := (supports R p _).1
  have hp : 0 < r.rhs := rhs_pos hw
  have hb : r.rhs = r.hi.b + r.lo.b := rfl
  exact ⟨(strip_iff hw 2 _).mpr ⟨by rw [hh]; exact Rat.le_refl, by change linear r.lo.a _ ≤ r.lo.b + 2*r.rhs; grind⟩,
    (strip_iff hw 2 _).mpr ⟨by change linear r.hi.a _ ≤ r.hi.b + 2*r.rhs; grind,
      by change linear r.lo.a _ ≤ r.lo.b + 2*r.rhs; grind⟩⟩

private theorem expanded_bound (hw : 0 < width R p) {x : Coeff n} {z : Rat}
    (hz : Difference (strip R p 2) x z) : z ≤ 5*width R p := by
  obtain ⟨y, hh, hl⟩ := hz
  have hu := ((strip_iff hw 2 _).mp hh).1
  have hd := ((strip_iff hw 2 _).mp hl).2
  have e := (supports R p (cons y x)).1
  rw [shift_value] at hu
  apply Rat.le_of_mul_le_mul_left _ (best_positive R p)
  rw [Rat.mul_comm 5, ← Rat.mul_assoc, best_width]
  unfold Cut.rhs at *
  grind

/-- Every fiber of the expanded envelope has exactly five times the
maximal input width. No horizontal base point is special here. -/
theorem expanded_difference (hw : 0 < width R p) (x : Coeff n) (z : Rat) :
    Difference (relax (envelope R p)) x z ↔ Interval (5*width R p) z := by
  rw [relax_eq]
  constructor
  · intro h
    have hn := expanded_bound hw (opposite h)
    exact ⟨by grind, expanded_bound hw h⟩
  · exact fill (expanded_top hw x)

/-! ## The polyhedral lift of K₀ + P⁺ₓ − P⁺ₓ -/

private def first (r : Rational.Row (n+1)) : Rational.Row (n+3) :=
  ⟨cons 0 (cons (r.a 0) (cons 0 (tail r.a))), r.b⟩

private def second (r : Rational.Row (n+1)) : Rational.Row (n+3) :=
  ⟨cons 0 (cons 0 r.a), r.b⟩

/-- In variables (k,u,v,x) impose |k| ≤ W, (u,x) ∈ P, (v,x) ∈ P.
The visible value is k + u − v. -/
def lift (W : Rat) (P : Rational.System (n+1)) : Rational.System (n+3) :=
  body W (P.map first ++ P.map second)

theorem lift_length (W : Rat) (P : Rational.System (n+1)) :
    (lift W P).length = 2 + 2*P.length := by
  simp [lift, body]
  omega

private theorem first_value (r : Rational.Row (n+1)) (k u v : Rat) (x : Coeff n) :
    linear (first r).a (cons k (cons u (cons v x))) = linear r.a (cons u x) := by
  rw [linear_cons, linear_cons, linear_cons, linear_cons]
  change 0 * k + (r.a 0 * u + (0*v + linear (tail r.a) x)) = _
  grind

private theorem second_value (r : Rational.Row (n+1)) (k u v : Rat) (x : Coeff n) :
    linear (second r).a (cons k (cons u (cons v x))) = linear r.a (cons v x) := by
  rw [linear_cons, linear_cons]
  change 0*k + (0*u + linear r.a (cons v x)) = _
  grind

theorem lift_iff {W k u v : Rat} {P : Rational.System (n+1)} {x : Coeff n} :
    Sat (lift W P) (cons k (cons u (cons v x))) ↔
      Interval W k ∧ Sat P (cons u x) ∧ Sat P (cons v x) := by
  rw [lift, sat_body]
  simp only [Sat, List.forall_mem_append, List.forall_mem_map, first_value, second_value]
  change k ≤ W ∧ -k ≤ W ∧ Sat P (cons u x) ∧ Sat P (cons v x) ↔ _
  constructor
  · rintro ⟨h₁,h₂,hs⟩
    exact ⟨⟨by grind, h₁⟩, hs⟩
  · rintro ⟨⟨h₁,h₂⟩,hs⟩
    exact ⟨h₂, by grind, hs⟩

/-- Image of the lifted polyhedron over x. -/
def image (W : Rat) (P : Rational.System (n+1)) (x : Coeff n) (z : Rat) : Prop :=
  ∃ k u v, Sat (lift W P) (cons k (cons u (cons v x))) ∧ z = k + u - v

theorem image_iff {W z : Rat} {P : Rational.System (n+1)} {x : Coeff n} :
    image W P x z ↔ ∃ k d, Interval W k ∧ Difference P x d ∧ z = k + d := by
  constructor
  · rintro ⟨k, u, v, hs, rfl⟩
    obtain ⟨hk, hu, hv⟩ := lift_iff.mp hs
    exact ⟨k, u-v, hk, ⟨v, by rwa [show v+(u-v) = u by grind], hv⟩, by grind⟩
  · rintro ⟨k, d, hk, ⟨v, hu, hv⟩, rfl⟩
    exact ⟨k, v+d, v, lift_iff.mpr ⟨hk, hu, hv⟩, by grind⟩

/-- Exact rational rank-one version of (4.2). The lifted sum projects
onto 6K₀ on every fiber, so the interval length ratio is six. -/
theorem image_interval (hw : 0 < width R p) (x : Coeff n) (z : Rat) :
    image (width R p) (relax (envelope R p)) x z ↔ Interval (6*width R p) z := by
  rw [image_iff]
  constructor
  · rintro ⟨k,d,hk,hd,rfl⟩
    have he := (expanded_difference hw x d).mp hd
    unfold Interval at *
    grind
  · intro hz
    have he : z / 6 * 6 = z := Rat.div_mul_cancel (by decide)
    unfold Interval at hz
    refine ⟨z / 6, z - z / 6, ?_, (expanded_difference hw x _).mpr ?_, by grind⟩
    · unfold Interval
      grind
    · unfold Interval
      grind

/-- End-to-end result for the two-plane procedure. The executable
success test detects precisely the presence of a positive-width fiber.
On success all inequalities and the reference fiber are computed. -/
theorem envelope_spec (R : Rat) (p : Rational.System (n+1)) :
    let W := width R p
    let P := envelope R p
    let x₀ := tail (witness R p)
    (usable R p = true ↔ ∃ x z, 0 < z ∧ Difference (body R p) x z) ∧
    P.length = 2 ∧ (lift W (relax P)).length = 6 ∧
    (usable R p = true →
      0 < W ∧
      (∀ w, Sat (body R p) w → ∀ r ∈ P, linear r.a w + 1 ≤ r.b) ∧
      (∀ z, Difference (body R p) x₀ z ↔ Interval W z) ∧
      (∀ x z, image W (relax P) x z ↔ Interval (6*W) z)) := by
  refine ⟨usable_iff R p, rfl, rfl, ?_⟩
  intro h
  simp only [usable, Bool.and_eq_true, check_iff, decide_eq_true_eq] at h
  exact ⟨h.2, fun _ hs => slack h.2 hs, witness_difference h.1, image_interval h.2⟩

end IP.Transfer
