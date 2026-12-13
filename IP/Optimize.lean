import IP.Box
import IP.Rational

/-!
Linear maximization with certificates, following the recession test in §6.4.
The two finite searches use independently computed radii. Their correctness
applies to the original system in the entire integer lattice.
-/

namespace IP

inductive Answer (n : Nat) where
  | infeasible
  | optimal (x : Point n)
  | unbounded (x d : Point n)

variable {n : Nat}

instance : Repr (Answer n) where
  reprPrec
    | .infeasible, _ => "infeasible"
    | .optimal x, _ => "optimal " ++ repr (List.ofFn x)
    | .unbounded x d, _ =>
      "unbounded " ++ repr (List.ofFn x) ++ " + k * " ++ repr (List.ofFn d)

/-- The unbounded answer certifies both a ray and arbitrarily high values. -/
def Correct (p : System n) (c : Point n) : Answer n → Prop
  | .infeasible => ¬ ∃ x, Feasible p x
  | .optimal x => Feasible p x ∧ ∀ y, Feasible p y → dot c y ≤ dot c x
  | .unbounded x d => Feasible p x ∧ Ray p d ∧ 0 < dot c d ∧
      ∀ t : Int, ∃ y, Feasible p y ∧ t < dot c y

namespace Rational

def Correct (p : System n) (c : Coeff n) : Answer n → Prop
  | .infeasible => ¬ ∃ x, Feasible p x
  | .optimal x => Feasible p x ∧ ∀ y, Feasible p y → value c y ≤ value c x
  | .unbounded x d => Feasible p x ∧ Ray p d ∧ 0 < value c d ∧
      ∀ t : Rat, ∃ y, Feasible p y ∧ t < value c y

theorem correct_iff {p : System n} {c : Coeff n} {a : Answer n} :
    IP.Correct (clear p) (objective c) a ↔ Correct p c a := by
  cases a with
  | infeasible => simp [IP.Correct, Correct]
  | optimal x => simp [IP.Correct, Correct]
  | unbounded x d =>
    rw [IP.Correct, Correct, unbounded_iff, feasible_iff, ray_iff, positive_iff]

end Rational

private theorem dot_zero (a : Point n) : dot a (fun _ => 0) = 0 := by
  simpa using dot_smul a 0 a

/-- Every feasible integer point is a sum of an integer point in the search
box and a single integral recession direction, possibly zero. -/
theorem decompose {p : System n} {x : Point n} (hx : Feasible p x) :
    ∃ y d : Point n, Feasible p y ∧ InBox (bound p) y ∧ Ray p d ∧
      x = fun i => y i + d i := by
  induction x using (measure (size (n := n))).wf.induction with
  | h x ih =>
    by_cases hbox : InBox (bound p) x
    · refine ⟨x, fun _ => 0, hx, hbox, ?_, ?_⟩
      · intro r _
        exact Int.le_of_eq (dot_zero r.a)
      · simp
    · obtain ⟨d, hd, hy, hlt⟩ := reduce hx hbox
      obtain ⟨y, e, hf, hb, he, eq⟩ := ih _ hlt hy
      refine ⟨y, fun i => e i + d i, hf, hb, ?_, ?_⟩
      · intro r hr
        rw [dot_add]
        have := hd r hr
        have := he r hr
        omega
      · funext i
        change x i = y i + (e i + d i)
        have hi : x i - d i = y i + e i := congrFun eq i
        omega

theorem small_solution {p : System n} :
    (∃ x, Feasible p x ∧ InBox (bound p) x) ↔ ∃ x, Feasible p x := by
  constructor
  · rintro ⟨x, h, _⟩
    exact ⟨x, h⟩
  · rintro ⟨x, h⟩
    obtain ⟨y, _, hy, hb, _⟩ := decompose h
    exact ⟨y, hy, hb⟩

/-- Construct a point above any specified objective threshold. -/
theorem unbounded_of_ray {p : System n} {c x d : Point n} (hx : Feasible p x)
    (hd : Ray p d) (hc : 0 < dot c d) (t : Int) :
    ∃ y, Feasible p y ∧ t < dot c y := by
  let k := max 0 (t + 1 - dot c x)
  have hk : 0 ≤ k := Int.le_max_left _ _
  refine ⟨fun i => x i + k * d i, ?_, ?_⟩
  · intro r hr
    rw [dot_add, dot_smul]
    have := Int.mul_nonpos_of_nonneg_of_nonpos hk (hd r hr)
    have := hx r hr
    omega
  · rw [dot_add, dot_smul]
    have h := Int.mul_le_mul_of_nonneg_left (show 1 ≤ dot c d by omega) hk
    rw [Int.mul_one] at h
    have ht : t + 1 - dot c x ≤ k := Int.le_max_right _ _
    omega

/-- Homogeneous constraints plus the requirement of an integral gain of at least one. -/
def improvement (p : System n) (c : Point n) : System n :=
  ⟨fun i => -c i, -1⟩ :: p.map fun r => ⟨r.a, 0⟩

private theorem dot_neg (c x : Point n) : dot (fun i => -c i) x = -dot c x := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih, Int.neg_mul, Int.neg_add]

theorem improvement_iff {p : System n} {c d : Point n} :
    Feasible (improvement p c) d ↔ Ray p d ∧ 0 < dot c d := by
  simp [Feasible, improvement, dot_neg, Ray]
  rw [and_comm, show 1 ≤ dot c d ↔ 0 < dot c d by omega]

private def before (c x y : Point n) : Bool := decide (dot c y ≤ dot c x)

private def best (c x : Point n) (xs : List (Point n)) : Point n :=
  ((x :: xs).mergeSort (before c)).headD x

private theorem best_spec (c x : Point n) (xs : List (Point n)) :
    best c x xs ∈ x :: xs ∧ ∀ y ∈ x :: xs, dot c y ≤ dot c (best c x xs) := by
  have trans : ∀ a b d, before c a b = true → before c b d = true →
      before c a d = true := by
    simp only [before, decide_eq_true_eq]
    exact fun _ _ _ h k => Int.le_trans k h
  have total : ∀ a b, (before c a b || before c b a) = true := by
    simp only [before, Bool.or_eq_true, decide_eq_true_eq]
    exact fun _ _ => Int.le_total _ _
  have hs := List.sorted_mergeSort trans total (x :: xs)
  have hm (y : Point n) : y ∈ (x :: xs).mergeSort (before c) ↔ y ∈ x :: xs :=
    List.mem_mergeSort
  unfold best
  cases h : (x :: xs).mergeSort (before c) with
  | nil =>
    have hx := (hm x).mpr List.mem_cons_self
    rw [h] at hx
    contradiction
  | cons z zs =>
    rw [List.headD_cons]
    rw [h] at hs
    refine ⟨(hm z).mp (by rw [h]; exact List.mem_cons_self), ?_⟩
    intro y hy
    have hy' := (hm y).mpr hy
    rw [h] at hy'
    rcases List.mem_cons.mp hy' with rfl | hmem
    · exact Int.le_refl _
    · exact of_decide_eq_true ((List.pairwise_cons.mp hs).1 y hmem)

/-- Search for improving directions only after finding a feasible point. -/
def optimize (enum : System n → Nat → List (Point n)) (p : System n)
    (c : Point n) : Answer n :=
  match enum p (bound p) with
  | [] => .infeasible
  | x :: xs =>
    let q := improvement p c
    match enum q (bound q) with
    | d :: _ => .unbounded x d
    | [] => .optimal (best c x xs)

private theorem no_points {p : System n} {xs : List (Point n)}
    (h : ∀ {x : Point n}, x ∈ xs ↔ Feasible p x ∧ InBox (bound p) x)
    (he : xs = []) : ¬ ∃ x, Feasible p x := by
  intro hf
  obtain ⟨x, hx⟩ := small_solution.mpr hf
  have := h.mpr hx
  rw [he] at this
  contradiction

/-- Correctness of the shared maximization procedure for a complete bounded
enumeration. Each concrete solver discharges the enumeration obligation. -/
theorem optimize_correct (enum : System n → Nat → List (Point n))
    (h : ∀ {p : System n} {B : Nat} {x : Point n},
      x ∈ enum p B ↔ Feasible p x ∧ InBox B x)
    (p : System n) (c : Point n) : Correct p c (optimize enum p c) := by
  unfold optimize
  cases hp : enum p (bound p) with
  | nil => exact no_points (fun {_} => h) hp
  | cons x xs =>
    have hm {y : Point n} : y ∈ x :: xs ↔ Feasible p y ∧ InBox (bound p) y := by
      rw [← hp, h]
    dsimp only
    cases hq : enum (improvement p c) (bound (improvement p c)) with
    | cons d ds =>
      have hx := (hm.mp List.mem_cons_self).1
      have hd : d ∈ enum (improvement p c) (bound (improvement p c)) := by
        rw [hq]
        exact List.mem_cons_self
      obtain ⟨hr, hc⟩ := improvement_iff.mp (h.mp hd).1
      exact ⟨hx, hr, hc, unbounded_of_ray hx hr hc⟩
    | nil =>
      have hn := no_points (p := improvement p c) (fun {_} => h) hq
      obtain ⟨hb, hall⟩ := best_spec c x xs
      refine ⟨(hm.mp hb).1, ?_⟩
      intro y hy
      obtain ⟨z, d, hz, hz', hd, he⟩ := decompose hy
      have hc : ¬ 0 < dot c d := fun ht => hn ⟨d, improvement_iff.mpr ⟨hd, ht⟩⟩
      have hbest := hall z (hm.mpr ⟨hz, hz'⟩)
      change dot c y ≤ dot c (best c x xs)
      rw [he, dot_add]
      omega

end IP
