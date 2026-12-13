import IP.BitSize

/-!
# Binary search and recovery from bounded decision

Implement the reduction in §6.4 of the longer draft. Each call to `ask`
records one decision query and its binary payload length. Bisection keeps the same box radius throughout
a search, including the queries with additional coordinate constraints.
All arguments count queries, independently of the cost per decision.
-/

namespace IP.Recovery

variable {n : Nat}

abbrev Decision (n : Nat) := System n → Nat → Bool

def Exact (oracle : Decision n) : Prop :=
  ∀ {p : System n} {B : Nat}, oracle p B = true ↔ ∃ x, Feasible p x ∧ InBox B x

/-- Signed binary payload of all coefficients in an integer inequality. -/
def rowBits (r : Row n) : Nat :=
  BitSize.bits r.b.natAbs + 1 +
    ((List.finRange n).map fun i => BitSize.bits (r.a i).natAbs + 1).sum

/-- Binary payload of a query, including dimensions and search radius. -/
def queryBits (p : System n) (B : Nat) : Nat :=
  BitSize.bits n + BitSize.bits p.length + BitSize.bits B + (p.map rowBits).sum

structure Result (α : Type) where
  answer : α
  calls : Nat
  maxBits : Nat
  deriving Repr

def ask (oracle : Decision n) (p : System n) (B : Nat) : Result Bool :=
  ⟨oracle p B, 1, queryBits p B⟩

/-- The initial interval contains exactly `2^k` integers starting at a.
A negative response advances the lower endpoint by half the interval length. -/
def bisect (oracle : Decision n) (B : Nat) (p : System n) (c : Point n) :
    Nat → Int → Result Int
  | 0, a => ⟨a, 0, 0⟩
  | k+1, a =>
    let half : Int := (2 ^ k : Nat)
    let q := ask oracle (⟨c, a + half - 1⟩ :: p) B
    let r := bisect oracle B p c k (a + half * (!q.answer).toNat)
    ⟨r.answer, q.calls + r.calls, max q.maxBits r.maxBits⟩

private theorem bisect_calls (oracle : Decision n) (B : Nat) (p : System n)
    (c : Point n) (k : Nat) (a : Int) :
    (bisect oracle B p c k a).calls = k := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [bisect, ask, ih, Nat.add_comm 1]

private def Fits (p : System n) (B : Nat) (x : Point n) := Feasible p x ∧ InBox B x

private theorem cut_iff {p : System n} {B : Nat} {c x : Point n} {t : Int} :
    Fits (⟨c, t⟩ :: p) B x ↔ dot c x ≤ t ∧ Fits p B x := by
  simp [Fits, Feasible, and_assoc]

private def Least (p : System n) (B : Nat) (c : Point n) (m : Int) : Prop :=
  (∃ x, Fits p B x ∧ dot c x = m) ∧ ∀ x, Fits p B x → m ≤ dot c x

private theorem bisect_spec {oracle : Decision n} (h : Exact oracle)
    {B : Nat} {p : System n} {c : Point n} (k : Nat) (a : Int)
    (lo : ∀ x, Fits p B x → a ≤ dot c x)
    (hi : ∃ x, Fits p B x ∧ dot c x < a + ((2 ^ k : Nat) : Int)) :
    Least p B c (bisect oracle B p c k a).answer := by
  induction k generalizing a with
  | zero =>
    obtain ⟨x, hx, ht⟩ := hi
    have := lo x hx
    simp only [Nat.pow_zero, Int.natCast_one] at ht
    exact ⟨⟨x, hx, by change dot c x = a; omega⟩, lo⟩
  | succ k ih =>
    rw [Nat.pow_succ, Int.natCast_mul] at hi
    let m := a + ((2 ^ k : Nat) : Int) - 1
    have htest : oracle (⟨c, m⟩ :: p) B = true ↔
        ∃ x, dot c x ≤ m ∧ Fits p B x := by
      rw [h]
      exact exists_congr fun _ => cut_iff
    simp only [bisect, ask]
    cases he : oracle (⟨c, m⟩ :: p) B with
    | true =>
      simp only [Bool.not_true, Bool.toNat_false, Int.natCast_zero, Int.mul_zero, Int.add_zero]
      obtain ⟨x, hv, hx⟩ := htest.mp he
      exact ih a lo ⟨x, hx, by unfold m at hv; omega⟩
    | false =>
      simp only [Bool.not_false, Bool.toNat_true, Int.natCast_one, Int.mul_one]
      refine ih _ ?_ ?_
      · intro x hx
        have ht : ¬ dot c x ≤ m := fun hv => by
          have := htest.mpr ⟨x, hv, hx⟩
          rw [he] at this
          contradiction
        unfold m at ht
        omega
      · obtain ⟨x, hx, ht⟩ := hi
        exact ⟨x, hx, by omega⟩

/-- Search the signed range from `-2^k` to `2^k - 1`. -/
def minimum (oracle : Decision n) (B k : Nat) (p : System n)
    (c : Point n) : Result Int :=
  bisect oracle B p c (k + 1) (-((2 ^ k : Nat) : Int))

private theorem minimum_spec {oracle : Decision n} (h : Exact oracle)
    {B k : Nat} {p : System n} {c : Point n} (hp : ∃ x, Fits p B x)
    (hw : ∀ x, Fits p B x → (dot c x).natAbs < 2 ^ k) :
    Least p B c (minimum oracle B k p c).answer := by
  apply bisect_spec h
  · intro x hx
    have := hw x hx
    omega
  · obtain ⟨x, hx⟩ := hp
    have := hw x hx
    refine ⟨x, hx, ?_⟩
    rw [Nat.pow_succ, Int.natCast_mul]
    omega

/-- The i-th coordinate functional. -/
def unitRow (i : Fin n) : Point n := fun j => (decide (j = i)).toNat

private theorem dot_unit (i : Fin n) (x : Point n) : dot (unitRow i) x = x i := by
  have zero (l : List (Fin n)) (h : i ∉ l) :
      (l.map fun j => unitRow i j * x j).sum = 0 := by
    induction l with
    | nil => rfl
    | cons j js ih =>
      have ne : j ≠ i := by intro he; exact h (he ▸ List.mem_cons_self)
      have hj : i ∉ js := fun hm => h (.tail _ hm)
      rw [List.map_cons, List.sum_cons, ih hj]
      simp [unitRow, ne]
  have one (l : List (Fin n)) (h : l.Nodup) (hi : i ∈ l) :
      (l.map fun j => unitRow i j * x j).sum = x i := by
    induction l with
    | nil => contradiction
    | cons j js ih =>
      obtain ⟨hj, hd⟩ := List.nodup_cons.mp h
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · rw [zero _ hj]
        simp [unitRow]
      · have ne : j ≠ i := by intro he; exact hj (he ▸ hi)
        rw [ih hd hi]
        simp [unitRow, ne]
  apply one (List.finRange n)
  · rw [List.Nodup, List.pairwise_iff_getElem]
    intro a b ha hb hab
    rw [List.getElem_finRange, List.getElem_finRange]
    intro he
    have hv : a = b := congrArg Fin.val he
    omega
  · simp [List.finRange, List.mem_ofFn]

/-- Recover coordinates by successive minimizations. The new row only needs
an upper inequality because every feasible point already satisfies the lower one. -/
def recover (oracle : Decision n) (B L : Nat) :
    List (Fin n) → System n → Result (Point n)
  | [], _ => ⟨fun _ => 0, 0, 0⟩
  | i :: is, p =>
    let v := minimum oracle B L p (unitRow i)
    let r := recover oracle B L is (⟨unitRow i, v.answer⟩ :: p)
    ⟨fun j => unitRow i j * v.answer + (1 - unitRow i j) * r.answer j,
      v.calls + r.calls, max v.maxBits r.maxBits⟩

private theorem recover_calls (oracle : Decision n) (B L : Nat) (is : List (Fin n))
    (p : System n) : (recover oracle B L is p).calls = is.length * (L + 1) := by
  induction is generalizing p with
  | nil => simp [recover]
  | cons i is ih =>
    simp only [recover, minimum, bisect_calls, ih, List.length_cons, Nat.succ_mul]
    omega

private theorem recover_spec {oracle : Decision n} (h : Exact oracle)
    {B L : Nat} (hB : B < 2 ^ L) (is : List (Fin n)) {p : System n}
    (hp : ∃ x, Fits p B x) :
    ∃ x, Fits p B x ∧ ∀ i ∈ is, (recover oracle B L is p).answer i = x i := by
  induction is generalizing p with
  | nil =>
    obtain ⟨x, hx⟩ := hp
    exact ⟨x, hx, by simp⟩
  | cons i is ih =>
    let v := minimum oracle B L p (unitRow i)
    have hv : Least p B (unitRow i) v.answer := by
      apply minimum_spec h hp
      intro x hx
      rw [dot_unit]
      exact Nat.lt_of_le_of_lt (hx.2 i) hB
    obtain ⟨⟨x, hx, hxv⟩, hlo⟩ := hv
    have hq : ∃ x, Fits (⟨unitRow i, v.answer⟩ :: p) B x :=
      ⟨x, cut_iff.mpr ⟨Int.le_of_eq hxv, hx⟩⟩
    obtain ⟨y, hy, eq⟩ := ih hq
    obtain ⟨hyv, hyp⟩ := cut_iff.mp hy
    have he : y i = v.answer := by
      rw [← dot_unit i y]
      exact Int.le_antisymm hyv (hlo y hyp)
    refine ⟨y, hyp, ?_⟩
    intro j hj
    simp only [recover]
    by_cases heq : j = i
    · subst j
      simp [unitRow, he, v]
    · have hj' := (List.mem_cons.mp hj).resolve_left heq
      have := eq j hj'
      simp [unitRow, heq, v] at this ⊢
      exact this

private theorem point_spec {oracle : Decision n} (h : Exact oracle)
    {B L : Nat} (hB : B < 2 ^ L) {p : System n} (hp : ∃ x, Fits p B x) :
    Fits p B (recover oracle B L (List.finRange n) p).answer := by
  obtain ⟨x, hx, he⟩ := recover_spec h hB (List.finRange n) hp
  have eq : (recover oracle B L (List.finRange n) p).answer = x :=
    funext fun i => he i (by simp [List.finRange, List.mem_ofFn])
  exact eq.symm ▸ hx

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

private theorem dot_neg (c x : Point n) : dot (fun i => -c i) x = -dot c x := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Int.neg_mul, Int.neg_add]

/-- Minimize the negated objective before recovering a point. -/
def maximize (oracle : Decision n) (B L : Nat) (p : System n)
    (c : Point n) : Result (Point n) :=
  let a := fun i => -c i
  let m := minimum oracle B (2*L) p a
  let x := recover oracle B L (List.finRange n) (⟨a, m.answer⟩ :: p)
  ⟨x.answer, m.calls + x.calls, max m.maxBits x.maxBits⟩

private theorem maximize_spec {oracle : Decision n} (h : Exact oracle)
    {B L : Nat} (hB : B < 2 ^ L) {p : System n} {c : Point n}
    (hc : size c < 2 ^ L) (hp : ∃ x, Fits p B x) :
    let x := (maximize oracle B L p c).answer
    Fits p B x ∧ ∀ y, Fits p B y → dot c y ≤ dot c x := by
  let a := fun i => -c i
  let m := minimum oracle B (2*L) p a
  have hm : Least p B a m.answer := by
    apply minimum_spec h hp
    intro x hx
    unfold a
    rw [dot_neg, Int.natAbs_neg, Nat.two_mul, Nat.pow_add]
    exact Nat.lt_of_le_of_lt (dot_bound c hx.2)
      (Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt hc) hB (Nat.pow_pos (by decide)))
  obtain ⟨⟨y, hy, he⟩, hlo⟩ := hm
  have hq : ∃ x, Fits (⟨a, m.answer⟩ :: p) B x :=
    ⟨y, cut_iff.mpr ⟨Int.le_of_eq he, hy⟩⟩
  let x := (maximize oracle B L p c).answer
  have hx : Fits (⟨a, m.answer⟩ :: p) B x := point_spec h hB hq
  obtain ⟨hxm, hxp⟩ := cut_iff.mp hx
  refine ⟨hxp, ?_⟩
  intro z hz
  have hle := Int.le_trans hxm (hlo z hz)
  unfold a at hle
  rw [dot_neg, dot_neg] at hle
  change dot c z ≤ dot c x
  omega

/-- Select a certificate using the two decision bits. -/
def classify (ok improves : Bool) (x d : Point n) : Answer n :=
  let a := (Option.guard (fun _ => improves) (Answer.unbounded x d)).getD (.optimal x)
  (Option.guard (fun _ => ok) a).getD .infeasible

/-- A fixed query budget. Both witnesses are computed. The two
decision bits determine which certificates are returned. -/
def solve (oracle : Decision n) (L : Nat) (p : System n) (c : Point n) :
    Result (Answer n) :=
  let q := improvement p c
  let f := ask oracle p (bound p)
  let g := ask oracle q (bound q)
  let x := maximize oracle (bound p) L p c
  let d := recover oracle (bound q) L (List.finRange n) q
  ⟨classify f.answer g.answer x.answer d.answer, f.calls + g.calls + x.calls + d.calls,
    max (max f.maxBits g.maxBits) (max x.maxBits d.maxBits)⟩

private theorem solve_calls (oracle : Decision n) (L : Nat) (p : System n) (c : Point n) :
    (solve oracle L p c).calls = 3 + 2*L + 2*n*(L + 1) := by
  simp only [solve, ask, maximize, minimum, bisect_calls, recover_calls, List.length_finRange]
  rw [Nat.mul_assoc 2 n]
  omega

private theorem solve_correct {oracle : Decision n} (h : Exact oracle)
    {L : Nat} {p : System n} {c : Point n} (hp : bound p < 2 ^ L)
    (hq : bound (improvement p c) < 2 ^ L) (hc : size c < 2 ^ L) :
    Correct p c (solve oracle L p c).answer := by
  let q := improvement p c
  let x := (maximize oracle (bound p) L p c).answer
  let d := (recover oracle (bound q) L (List.finRange n) q).answer
  change Correct p c (classify (oracle p (bound p)) (oracle q (bound q)) x d)
  have exactAll (s : System n) : oracle s (bound s) = true ↔ ∃ y, Feasible s y :=
    h.trans small_solution
  cases he : oracle p (bound p) with
  | false =>
    change ¬ ∃ y, Feasible p y
    intro hf
    have := (exactAll p).mpr hf
    rw [he] at this
    contradiction
  | true =>
    have hx : Fits p (bound p) x ∧ ∀ y, Fits p (bound p) y → dot c y ≤ dot c x :=
      maximize_spec h hp hc (h.mp he)
    cases hr : oracle q (bound q) with
    | true =>
      have hd : Fits q (bound q) d := point_spec h hq (h.mp hr)
      obtain ⟨hd', hg⟩ := improvement_iff.mp hd.1
      exact ⟨hx.1.1, hd', hg, unbounded_of_ray hx.1.1 hd' hg⟩
    | false =>
      change Feasible p x ∧ ∀ y, Feasible p y → dot c y ≤ dot c x
      refine ⟨hx.1.1, ?_⟩
      intro y hy
      obtain ⟨z, e, hz, hb, hd, ey⟩ := decompose hy
      have hn : ¬ 0 < dot c e := by
        intro hg
        have := (exactAll q).mpr ⟨e, improvement_iff.mpr ⟨hd, hg⟩⟩
        rw [hr] at this
        contradiction
      have := hx.2 z ⟨hz, hb⟩
      rw [ey, dot_add]
      omega

/-- The two independent search radii are derived after clearing denominators. -/
def run (oracle : Decision n) (p : Rational.System n) (c : Rational.Coeff n) :
    Result (Answer n) :=
  solve oracle (BitSize.input p c) (Rational.clear p) (Rational.objective c)

theorem run_calls (oracle : Decision n) (p : Rational.System n) (c : Rational.Coeff n) :
    (run oracle p c).calls = 3 + 2 * BitSize.input p c + 2*n*(BitSize.input p c + 1) :=
  solve_calls _ _ _ _

theorem run_correct (oracle : Decision n)
    (h : ∀ {p : System n} {B : Nat}, oracle p B = true ↔ ∃ x, Feasible p x ∧ InBox B x)
    (p : Rational.System n) (c : Rational.Coeff n) :
    Rational.Correct p c (run oracle p c).answer ∧
    (run oracle p c).calls ≤ 2 + (2*n + 2)*(BitSize.input p c + 1) := by
  constructor
  · obtain ⟨hp, hq⟩ := BitSize.bounds p c
    have hc : size (Rational.objective c) < 2 ^ BitSize.input p c := by
      apply Nat.le_trans (BitSize.objective_bound c)
      apply Nat.pow_le_pow_right (by decide)
      unfold BitSize.input
      omega
    exact Rational.correct_iff.mp (solve_correct h hp.radius hq.radius hc)
  · rw [run_calls, Nat.add_mul]
    omega

/-! ## Binary lengths of adaptive queries

The width proof is independent of decision correctness. Even adversarial
responses retain the search endpoints inside the initial signed range. -/

/-- An explicit cubic upper bound for the payload of each query. -/
def queryBudget (L : Nat) : Nat :=
  5 * (L + 1) + (2 * L + 2) * ((L + 1) * (2 * L + 2))

private def Small (L : Nat) (p : System n) : Prop :=
  ∀ r ∈ p, r.b.natAbs ≤ 2 ^ (2*L) ∧ ∀ i, (r.a i).natAbs ≤ 2 ^ (2*L)

private theorem small_cons {p : System n} {L : Nat} (h : Small L p)
    {c : Point n} (hc : ∀ i, (c i).natAbs ≤ 2 ^ (2*L))
    {b : Int} (hb : b.natAbs ≤ 2 ^ (2*L)) : Small L (⟨c,b⟩ :: p) := by
  intro r hr
  rcases List.mem_cons.mp hr with rfl | hmem
  · exact ⟨hb, hc⟩
  · exact h r hmem

private theorem coordinate_le_size (a : Point n) (i : Fin n) : (a i).natAbs ≤ size a := by
  have aux (l : List (Fin n)) (hi : i ∈ l) :
      (a i).natAbs ≤ (l.map fun j => (a j).natAbs).sum := by
    induction l with
    | nil => contradiction
    | cons j js ih =>
      rw [List.map_cons, List.sum_cons]
      rcases List.mem_cons.mp hi with rfl | hi
      · omega
      · have := ih hi
        omega
  exact aux _ (by simp [List.finRange, List.mem_ofFn])

private theorem radix_le_capacity {r : Row n} {p : System n} (hr : r ∈ p) :
    Box.radix r ≤ Box.capacity p := by
  induction p with
  | nil => contradiction
  | cons s p ih =>
    rw [Box.capacity]
    rcases List.mem_cons.mp hr with rfl | hm
    · exact Nat.le_mul_of_pos_right _ (Box.capacity_pos _)
    · exact Nat.le_trans (ih hm) (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

private theorem small_of_bound {p : System n} {L : Nat} (hp : bound p < 2 ^ L) :
    Small L p := by
  intro r hr
  have hm := radix_le_capacity hr
  rw [Box.radix_eq] at hm
  unfold bound at hp
  have hpow : 2 ^ L ≤ 2 ^ (2*L) := Nat.pow_le_pow_right (by decide) (by omega)
  exact ⟨by omega, fun i => Nat.le_trans (coordinate_le_size _ i) (by omega)⟩

private theorem bits_le {k m : Nat} (h : k ≤ 2 ^ m) : BitSize.bits k ≤ m + 1 := by
  unfold BitSize.bits
  rcases Nat.eq_zero_or_pos k with hk | hk
  · simp [hk, Nat.log2_zero]
  · have ht : k < 2 ^ (m + 1) := by
      rw [Nat.pow_succ]
      omega
    exact (Nat.log2_lt (Nat.ne_of_gt hk)).mpr ht

private theorem sum_bound {α : Type} (l : List α) (f : α → Nat) (k : Nat)
    (h : ∀ x ∈ l, f x ≤ k) : (l.map f).sum ≤ l.length * k := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.add_comm _ k]
    exact Nat.add_le_add (h x List.mem_cons_self) (ih fun y hy => h y (.tail _ hy))

private theorem query_le {p : System n} {B L : Nat}
    (hn : n ≤ L) (hb : B < 2 ^ L) (hs : Small L p) (hm : p.length ≤ 2*L + 2) :
    queryBits p B ≤ queryBudget L := by
  have hrow (r : Row n) (hr : r ∈ p) : rowBits r ≤ (L + 1) * (2*L + 2) := by
    have hbr := bits_le (hs r hr).1
    have hsum := sum_bound (List.finRange n) (fun i => BitSize.bits (r.a i).natAbs + 1)
      (2*L + 2) (fun i _ => Nat.add_le_add_right (bits_le ((hs r hr).2 i)) 1)
    rw [List.length_finRange] at hsum
    unfold rowBits
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_right (2*L + 2) hn
    omega
  unfold queryBits queryBudget
  apply Nat.add_le_add
  · have hk := bits_le (Nat.le_of_lt hb)
    have h1 := Nat.log2_le_self n
    have h2 := Nat.log2_le_self p.length
    unfold BitSize.bits at *
    omega
  · exact Nat.le_trans (sum_bound p rowBits _ hrow) (Nat.mul_le_mul_right _ hm)

private theorem bisect_bits (oracle : Decision n) {B L : Nat} {p : System n}
    {c : Point n} (hn : n ≤ L) (hb : B < 2 ^ L) (hs : Small L p)
    (hm : p.length + 1 ≤ 2*L + 2) (hc : ∀ i, (c i).natAbs ≤ 2 ^ (2*L))
    (k : Nat) (a : Int) (lo : -((2 ^ (2*L) : Nat) : Int) ≤ a)
    (hi : a + ((2 ^ k : Nat) : Int) ≤ ((2 ^ (2*L) : Nat) : Int)) :
    (bisect oracle B p c k a).answer.natAbs ≤ 2 ^ (2*L) ∧
      (bisect oracle B p c k a).maxBits ≤ queryBudget L := by
  induction k generalizing a with
  | zero =>
    simp only [bisect]
    omega
  | succ k ih =>
    rw [Nat.pow_succ, Int.natCast_mul] at hi
    let half : Int := (2 ^ k : Nat)
    let q := ask oracle (⟨c, a + half - 1⟩ :: p) B
    have hh : 1 ≤ half := Int.ofNat_le.mpr Nat.one_le_two_pow
    have hq : q.maxBits ≤ queryBudget L := by
      have ht : (a + half - 1).natAbs ≤ 2 ^ (2*L) := by unfold half at *; omega
      exact query_le hn hb (small_cons hs hc ht) hm
    have flag : (!q.answer).toNat = 0 ∨ (!q.answer).toNat = 1 := by
      cases q.answer <;> simp
    have hs' : 0 ≤ half * ((!q.answer).toNat : Int) ∧
        half * ((!q.answer).toNat : Int) ≤ half := by
      rcases flag with h | h <;> rw [h] <;> simp <;> omega
    obtain ⟨hr, hbits⟩ := ih (a + half * (!q.answer).toNat)
      (by omega) (by unfold half at *; omega)
    exact ⟨hr, Nat.max_le_of_le_of_le hq hbits⟩

private theorem minimum_bits (oracle : Decision n) {B L : Nat} {p : System n}
    {c : Point n} (hn : n ≤ L) (hb : B < 2 ^ L) (hs : Small L p)
    (hm : p.length + 1 ≤ 2*L + 2) (hc : ∀ i, (c i).natAbs ≤ 2 ^ (2*L))
    {k : Nat} (hk : k ≤ 2*L) :
    (minimum oracle B k p c).answer.natAbs ≤ 2 ^ (2*L) ∧
      (minimum oracle B k p c).maxBits ≤ queryBudget L := by
  have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  exact bisect_bits oracle hn hb hs hm hc _ _
    (by omega) (by rw [Nat.pow_succ, Int.natCast_mul]; omega)

private theorem recover_bits (oracle : Decision n) {B L : Nat} {p : System n}
    (hn : n ≤ L) (hb : B < 2 ^ L) (hs : Small L p)
    (is : List (Fin n)) (hm : p.length + is.length ≤ 2*L + 2) :
    (recover oracle B L is p).maxBits ≤ queryBudget L := by
  induction is generalizing p with
  | nil => exact Nat.zero_le _
  | cons i is ih =>
    rw [List.length_cons] at hm
    have hu (j : Fin n) : (unitRow i j).natAbs ≤ 2 ^ (2*L) := by
      have hpow : 1 ≤ 2 ^ (2*L) := Nat.one_le_two_pow
      unfold unitRow
      cases decide (j = i) <;> simp <;> exact hpow
    obtain ⟨ha, hq⟩ := minimum_bits oracle hn hb hs (by omega) hu
      (by omega : L ≤ 2*L)
    exact Nat.max_le_of_le_of_le hq
      (ih (small_cons hs hu ha) (by rw [List.length_cons]; omega))

private theorem maximize_bits (oracle : Decision n) {B L : Nat} {p : System n}
    {c : Point n} (hn : n ≤ L) (hb : B < 2 ^ L) (hs : Small L p)
    (hm : p.length + 1 + n ≤ 2*L + 2) (hc : size c < 2 ^ L) :
    (maximize oracle B L p c).maxBits ≤ queryBudget L := by
  have ha (i : Fin n) : (-c i).natAbs ≤ 2 ^ (2*L) := by
    rw [Int.natAbs_neg]
    have hpow : 2 ^ L ≤ 2 ^ (2*L) := Nat.pow_le_pow_right (by decide) (by omega)
    exact Nat.le_trans (coordinate_le_size c i) (by omega)
  obtain ⟨hv, hq⟩ := minimum_bits oracle hn hb hs (by omega) ha (Nat.le_refl (2*L))
  exact Nat.max_le_of_le_of_le hq (recover_bits oracle hn hb (small_cons hs ha hv)
    (List.finRange n) (by rw [List.length_cons, List.length_finRange]; omega))

/-- Every bounded decision instance in the adaptive search has polynomial
payload, including all coordinate cuts, objective cuts and ray constraints.
This bound does not depend on the responses to the queries. -/
theorem run_maxBits (oracle : Decision n) (p : Rational.System n) (c : Rational.Coeff n) :
    (run oracle p c).maxBits ≤ queryBudget (BitSize.input p c) := by
  let L := BitSize.input p c
  let s := Rational.clear p
  let q := improvement s (Rational.objective c)
  have hn : n ≤ L := BitSize.dimension_le p c
  have hm : p.length ≤ L := BitSize.row_count_le p c
  have hm₁ : s.length ≤ L := by simpa [s, Rational.clear] using hm
  have hm₂ : q.length ≤ L + 1 := by simpa [q, improvement] using hm₁
  have hm₃ : (Rational.clear p).length ≤ L := hm₁
  have hm₄ : (improvement (Rational.clear p) (Rational.objective c)).length ≤ L + 1 := hm₂
  obtain ⟨hp, hq⟩ := BitSize.bounds p c
  have hb₁ : bound s < 2 ^ L := hp.radius
  have hb₂ : bound q < 2 ^ L := hq.radius
  have hs := small_of_bound hb₁
  have ht := small_of_bound hb₂
  have hc : size (Rational.objective c) < 2 ^ L := by
    apply Nat.le_trans (BitSize.objective_bound c)
    apply Nat.pow_le_pow_right (by decide)
    unfold L BitSize.input
    omega
  exact Nat.max_le_of_le_of_le
    (Nat.max_le_of_le_of_le (query_le hn hb₁ hs (by omega)) (query_le hn hb₂ ht (by omega)))
    (Nat.max_le_of_le_of_le (maximize_bits oracle hn hb₁ hs (by omega) hc)
      (recover_bits oracle hn hb₂ ht (List.finRange n) (by rw [List.length_finRange]; omega)))

end IP.Recovery
