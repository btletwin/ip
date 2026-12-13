import IP.IntegralFiber

/-!
# Lifting points of a higher-rank integer projection

A list of integer rows specifies the projection and its target values.
The algorithm gives coordinates on the entire integral fiber, or proves
it empty. Dependent rows can impose divisibility or consistency conditions.
Setting every target to zero computes coordinates on the saturated kernel.
-/

namespace IP.LatticeFiber

open IntegralFiber

variable {n k l : Nat}

/-- An integral affine parametrization and its induced action on constraints. -/
structure Embedding (n k : Nat) where
  lift : Point k → Point n
  coords : Point n → Point k
  row : Row n → Row k
  inverse : ∀ y, coords (lift y) = y
  evaluation : ∀ r y, dot r.a (lift y) - r.b = dot (row r).a y - (row r).b

private def identity (n : Nat) : Embedding n n where
  lift := id
  coords := id
  row := id
  inverse _ := rfl
  evaluation _ _ := rfl

private def compose (e : Embedding n k) (f : Embedding k l) : Embedding n l where
  lift y := e.lift (f.lift y)
  coords x := f.coords (e.coords x)
  row r := f.row (e.row r)
  inverse y := by rw [e.inverse, f.inverse]
  evaluation r y := (e.evaluation _ _).trans (f.evaluation _ _)

private def slice (c : Chart (n+1)) (u : Int) : Embedding (n+1) n where
  lift y := c.decode (Fin.cases u y)
  coords x i := c.encode x i.succ
  row := c.sliceRow u
  inverse y := by rw [c.encode_decode]; rfl
  evaluation := c.sliceRow_eval u

/-- Successful parameters have a unique representation for each point of the
fiber. Failure carries an inconsistency proof. Proof fields erase on execution. -/
inductive Result (n : Nat) (P : Point n → Prop) : Type where
  | empty (impossible : ∀ x, ¬ P x)
  | params (rank : Nat) (rank_le : rank ≤ n) (e : Embedding n rank)
      (range : ∀ x, P x ↔ ∃ y, e.lift y = x)

private def constantRow (r : Row n) (zero : ∀ x, dot r.a x = 0) :
    Result n (fun x => dot r.a x = r.b) :=
  match hb : r.b == 0 with
  | false => .empty fun x h => (beq_eq_false_iff_ne.mp hb) (h.symm.trans (zero x))
  | true => .params n (Nat.le_refl _) (identity n) fun x =>
      ⟨fun _ => ⟨x,rfl⟩, fun _ => (zero x).trans (eq_of_beq hb).symm⟩

private def one : {n : Nat} → (r : Row n) → Result n (fun x => dot r.a x = r.b)
  | 0, r => constantRow r fun _ => rfl
  | n+1, r =>
    let c := normalize r.a
    match hg : c.generator == 0 with
    | true => constantRow r fun x => by
        have h := c.normal (c.encode x)
        rw [c.decode_encode, eq_of_beq hg, Int.zero_mul] at h
        exact h
    | false =>
      match hd : decide (c.generator ∣ r.b) with
      | false => .empty fun x hx => (of_decide_eq_false hd) ((image_iff _ _).mp ⟨x,hx⟩)
      | true =>
        let u := r.b / c.generator
        .params n (Nat.le_succ _) (slice c.toChart u) fun x => by
          constructor
          · intro hx
            let y := c.encode x
            have hh := c.normal y
            rw [show c.decode y = x from c.decode_encode x, hx] at hh
            have hu : u = y 0 := Int.ediv_eq_of_eq_mul_right (beq_eq_false_iff_ne.mp hg) hh
            refine ⟨fun i => y i.succ, ?_⟩
            have he : Fin.cases u (fun i => y i.succ) = y := by
              rw [hu]
              funext i
              cases i using Fin.cases <;> rfl
            exact (congrArg c.decode he).trans (c.decode_encode x)
          · rintro ⟨y,rfl⟩
            have hh : c.generator * u = r.b := by
              rw [Int.mul_comm]
              exact Int.ediv_mul_cancel (of_decide_eq_true hd)
            change dot r.a (c.decode (Fin.cases u y)) = r.b
            rw [c.normal]
            exact hh

def Equations (p : System n) (x : Point n) := ∀ r ∈ p, dot r.a x = r.b

private def insert (r : Row n) {p : System n} : Result n (Equations p) → Result n (Equations (r::p))
  | .empty impossible => .empty fun x hx => impossible x fun s hs => hx s (.tail _ hs)
  | .params k hk e range =>
    let hrow (y : Point k) : dot (e.row r).a y = (e.row r).b ↔ dot r.a (e.lift y) = r.b := by
      have := e.evaluation r y
      omega
    match one (e.row r) with
    | .empty impossible => .empty fun x hx => by
        obtain ⟨y,rfl⟩ := (range x).mp (fun s hs => hx s (.tail _ hs))
        exact impossible y ((hrow y).mpr (hx _ List.mem_cons_self))
    | .params l hl f sub => .params l (Nat.le_trans hl hk) (compose e f) fun x => by
        constructor
        · intro hx
          obtain ⟨y,rfl⟩ := (range x).mp (fun s hs => hx s (.tail _ hs))
          obtain ⟨z,hz⟩ := (sub y).mp ((hrow y).mpr (hx _ List.mem_cons_self))
          exact ⟨z, congrArg e.lift hz⟩
        · rintro ⟨z,rfl⟩ s hs
          rcases List.mem_cons.mp hs with h | hs
          · subst s
            exact (hrow _).mp ((sub _).mpr ⟨z,rfl⟩)
          · exact (range _).mpr ⟨f.lift z,rfl⟩ s hs

/-- Compute integral coordinates on a fiber of any finite list of forms. -/
def solve : (p : System n) → Result n (Equations p)
  | [] => .params n (Nat.le_refl _) (identity n) fun x =>
      ⟨fun _ => ⟨x,rfl⟩, fun _ _ h => by contradiction⟩
  | r::rs => insert r (solve rs)

/-- Lift one specified value of the projection into the original lattice. -/
def witness (p : System n) : Option (Point n) :=
  match solve p with
  | .empty _ => none
  | .params _ _ e _ => some (e.lift (fun _ => 0))

theorem witness_spec (p : System n) :
    match witness p with
    | none => ¬ ∃ x, Equations p x
    | some x => Equations p x := by
  unfold witness
  cases solve p with
  | empty h => exact fun ⟨x,hx⟩ => h x hx
  | params k _ e h => exact (h _).mpr ⟨_,rfl⟩

/-- Columns of the direction basis in the original integer coordinates. -/
def Embedding.basis (e : Embedding n k) : LatticeSearch.Basis k n :=
  fun i j => (e.row ⟨LatticeSearch.unit j, 0⟩).a i

theorem Embedding.basis_expansion (e : Embedding n k) (y : Point k) (j : Fin n) :
    e.lift y j = e.lift (fun _ => 0) j + LatticeSearch.combine e.basis y j := by
  let r : Row n := ⟨LatticeSearch.unit j,0⟩
  have coeff (z : Point k) : e.lift z j = dot (e.row r).a z - (e.row r).b := by
    have h := e.evaluation r z
    simpa only [r, LatticeSearch.dot_swap (LatticeSearch.unit _) _, LatticeSearch.dot_unit,
      Int.sub_zero] using h
  have h0 : dot (e.row r).a (fun _ => 0) = 0 := by
    simpa only [Int.zero_mul] using dot_smul (e.row r).a 0 y
  change e.lift y j = e.lift (fun _ => 0) j + dot (e.row r).a y
  rw [coeff y, coeff (fun _ => 0), h0]
  omega

theorem Embedding.basis_independent (e : Embedding n k) {x y : Point k}
    (h : LatticeSearch.combine e.basis x = LatticeSearch.combine e.basis y) : x = y := by
  have he : e.lift x = e.lift y := by
    funext j
    rw [e.basis_expansion x j, h, ← e.basis_expansion]
  rw [← e.inverse x, he, e.inverse]

/-- A nonempty projected fiber is exactly a translate of the integer span of
the computed independent columns. No finite-index relaxation is taken. -/
theorem basis_range {p : System n} {k : Nat} {hk : k ≤ n} {e : Embedding n k}
    {hr : ∀ x, Equations p x ↔ ∃ y, e.lift y = x}
    (_ : solve p = .params k hk e hr) (x : Point n) :
    Equations p x ↔ ∃ y, x = fun j =>
      e.lift (fun _ => 0) j + LatticeSearch.combine e.basis y j := by
  rw [hr]
  constructor
  · rintro ⟨y,rfl⟩
    exact ⟨y, funext (e.basis_expansion y)⟩
  · rintro ⟨y,rfl⟩
    exact ⟨y, funext (e.basis_expansion y)⟩

/-- The integer kernel is saturated: divisibility of a point in the ambient
lattice preserves membership when its nonzero integer multiple is in the kernel. -/
theorem saturated (a : List (Point n)) (t : Int) (ht : t ≠ 0) (x : Point n) :
    Equations (a.map fun v => ⟨v,0⟩) (fun i => t * x i) ↔
      Equations (a.map fun v => ⟨v,0⟩) x := by
  simp [Equations, dot_smul, Int.mul_eq_zero, ht]

def Perp (a : List (Point n)) (x : Point n) := ∀ v ∈ a, dot v x = 0

structure KernelBasis (a : List (Point n)) where
  rank : Nat
  rank_le : rank ≤ n
  columns : LatticeSearch.Basis rank n
  independent : ∀ {x y}, LatticeSearch.combine columns x = LatticeSearch.combine columns y → x = y
  spans : ∀ x, Perp a x ↔ ∃ y, LatticeSearch.combine columns y = x

/-- Compute a basis of the full integer kernel, including its embedding in
the original coordinates. The origin always belongs to a homogeneous fiber. -/
def kernelBasis (a : List (Point n)) : KernelBasis a :=
  let rows : System n := a.map fun v => ⟨v,0⟩
  have perp (x : Point n) : Equations rows x ↔ Perp a x := by
    simp only [Equations, rows, List.forall_mem_map, Perp]
  have hz : Equations rows (fun _ => 0) := (perp _).mpr fun v _ => by
    simpa only [Int.zero_mul] using dot_smul v 0 v
  match solve rows with
  | .empty h => False.elim (h _ hz)
  | .params k hk e range => {
    rank := k
    rank_le := hk
    columns := e.basis
    independent := e.basis_independent
    spans := by
      intro x
      obtain ⟨z,hz'⟩ := (range _).mp hz
      have h0 (j : Fin n) := e.basis_expansion z j
      simp only [hz'] at h0
      rw [← perp, range]
      constructor
      · rintro ⟨y,rfl⟩
        refine ⟨fun i => y i - z i, ?_⟩
        funext j
        rw [e.basis_expansion y]
        change dot (fun i => e.basis i j) (fun i => y i - z i) = _
        rw [dot_sub]
        have := h0 j
        unfold LatticeSearch.combine at *
        omega
      · rintro ⟨y,rfl⟩
        refine ⟨fun i => z i + y i, ?_⟩
        funext j
        rw [e.basis_expansion]
        simp only [LatticeSearch.combine, dot_add]
        have := h0 j
        unfold LatticeSearch.combine at this
        omega }

/-- Compute the integer kernel of a basis of annihilating normals. -/
def saturation (a : List (Point n)) := kernelBasis (List.ofFn (kernelBasis a).columns)

end IP.LatticeFiber
