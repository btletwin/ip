import IP.Interval

/-!
Rank-one projections for the Gaussian recursion. Coordinates outside the
active list have already been substituted. Eliminating a hidden coordinate
pairs each upper bound with every lower bound, including the box faces.
Fourier–Motzkin elimination can leave projected values without an integral
lift. The fiber recursion checks those values exactly.
-/

namespace IP.Gaussian

variable {n : Nat}

def linear (axes : List (Fin n)) (a x : Point n) : Int :=
  (axes.map fun i => a i * x i).sum

def Valid (p : System n) (axes : List (Fin n)) (x : Point n) : Prop :=
  ∀ r ∈ p, linear axes r.a x ≤ r.b

def Inside (B : Nat) (axes : List (Fin n)) (x : Point n) : Prop :=
  ∀ i ∈ axes, (x i).natAbs ≤ B

@[simp] theorem linear_cons (i : Fin n) (axes : List (Fin n)) (a x : Point n) :
    linear (i :: axes) a x = a i * x i + linear axes a x := by
  simp [linear]

theorem valid_perm {as bs : List (Fin n)} (h : as.Perm bs) {p : System n} {x : Point n} :
    Valid p as x ↔ Valid p bs x := by
  have e (a : Point n) : linear as a x = linear bs a x := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp only [linear_cons, ih]
    | swap => simp only [linear_cons]; omega
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  simp only [Valid, e]

theorem inside_perm {as bs : List (Fin n)} (h : as.Perm bs) {B : Nat} {x : Point n} :
    Inside B as x ↔ Inside B bs x := by
  simp only [Inside, h.mem_iff]

/-- Intersect the visible axis with a lattice hyperplane. -/
def fixValue (p : System n) (i : Fin n) (z : Int) : System n :=
  p.map fun r => ⟨r.a, r.b - r.a i * z⟩

theorem valid_fiber {p : System n} {i : Fin n} {is : List (Fin n)} {x : Point n} :
    Valid (fixValue p i (x i)) is x ↔ Valid p (i :: is) x := by
  simp only [Valid, fixValue, List.forall_mem_map, linear_cons]
  constructor <;> intro h r hr <;> have := h r hr <;> omega

private def combine (i : Fin n) (r s : Row n) : Row n :=
  ⟨fun j => (-s.a i) * r.a j + r.a i * s.a j, (-s.a i) * r.b + r.a i * s.b⟩

private theorem combine_linear (i : Fin n) (r s : Row n) (is : List (Fin n)) (x : Point n) :
    linear is (combine i r s).a x =
      (-s.a i) * linear is r.a x + r.a i * linear is s.a x := by
  induction is with
  | nil => simp [linear]
  | cons j js ih =>
    rw [linear_cons, ih, linear_cons, linear_cons]
    simp only [combine, Int.add_mul, Int.mul_assoc, Int.mul_add]
    omega

/-- Rows are evaluated only on the surviving coordinates. The first list
also carries all rows whose eliminated coefficient was zero. -/
def eliminate (B : Nat) (p : System n) (i : Fin n) : System n :=
  (p.map fun r => ⟨r.a, r.b - min (r.a i * -(B : Int)) (r.a i * B)⟩) ++
    (p.filter fun r => decide (0 < r.a i)).flatMap fun r =>
      (p.filter fun s => decide (s.a i < 0)).map (combine i r)

theorem eliminate_valid {B : Nat} {p : System n} {i : Fin n} {is : List (Fin n)}
    {x : Point n} (h : Valid p (i :: is) x) (hi : (x i).natAbs ≤ B) :
    Valid (eliminate B p i) is x := by
  intro u hu
  rcases List.mem_append.mp hu with hu | hu
  · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hu
    have e := h r hr
    rw [linear_cons] at e
    have hl : min (r.a i * -(B : Int)) (r.a i * B) ≤ r.a i * x i := by
      rcases Int.le_total 0 (r.a i) with hp | hn
      · exact Int.le_trans (Int.min_le_left _ _) (Int.mul_le_mul_of_nonneg_left (by omega) hp)
      · exact Int.le_trans (Int.min_le_right _ _) (Int.mul_le_mul_of_nonpos_left hn (by omega))
    dsimp
    omega
  · obtain ⟨r, hr, hu⟩ := List.mem_flatMap.mp hu
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hu
    simp only [List.mem_filter, decide_eq_true_eq] at hr hs
    have h₁ := Int.mul_le_mul_of_nonneg_left (h r hr.1) (show 0 ≤ -s.a i by omega)
    have h₂ := Int.mul_le_mul_of_nonneg_left (h s hs.1) (Int.le_of_lt hr.2)
    rw [linear_cons, Int.mul_add, Int.neg_mul (s.a i) (r.a i * x i),
        Int.mul_left_comm (s.a i) (r.a i)] at h₁
    rw [linear_cons, Int.mul_add] at h₂
    rw [combine_linear]
    change _ ≤ (-s.a i) * r.b + r.a i * s.b
    omega

/-- Eliminate all hidden directions before rounding the visible interval. -/
def project (B : Nat) (p : System n) (i : Fin n) (hidden : List (Fin n)) :
    List (Int × Int) :=
  (hidden.foldl (eliminate B) p).map fun r => (r.a i, r.b)

theorem project_valid {B : Nat} {p : System n} {i : Fin n} {hidden : List (Fin n)}
    {x : Point n} (h : Valid p (hidden ++ [i]) x) (hb : Inside B (hidden ++ [i]) x) :
    Compatible (project B p i hidden) (x i) := by
  induction hidden generalizing p with
  | nil =>
    intro r hr
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hr
    simpa [linear] using h s hs
  | cons j js ih =>
    exact ih (eliminate_valid h (hb j List.mem_cons_self)) (fun k hk => hb k (.tail j hk))

/-- Integer hull of the projected interval, including constant rows. -/
def support (B : Nat) (p : System n) (i : Fin n) (hidden : List (Fin n)) : Slab :=
  clip (project B p i hidden) (full B)

def candidates (B : Nat) (p : System n) (i : Fin n) (hidden : List (Fin n)) : List Int :=
  (support B p i hidden).values

theorem candidates_bound {B : Nat} {p : System n} {i : Fin n} {is : List (Fin n)}
    {z : Int} (h : z ∈ candidates B p i is) : z.natAbs ≤ B :=
  in_full.mp (clip_subset (Slab.mem_values.mp h))

theorem candidates_complete {B : Nat} {p : System n} {i : Fin n} {is : List (Fin n)}
    {x : Point n} (h : Valid p (i :: is) x) (hb : Inside B (i :: is) x) :
    x i ∈ candidates B p i is := by
  have perm : (is ++ [i]).Perm (i :: is) := List.perm_append_singleton i is
  have hc := project_valid ((valid_perm perm).mpr h) ((inside_perm perm).mpr hb)
  exact Slab.mem_values.mpr (clip_contains (in_full.mpr (hb i List.mem_cons_self)) hc)

end IP.Gaussian
