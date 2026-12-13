import IP.Basic

/-!
# Numerical recurrence for the Gaussian fiber tree

This module isolates the amortization argument in §§5.3–5.4 of the long
draft and §3.2 of the Gaussian fiber draft. It uses rational charges. A state
records the number of coordinates still hidden and still unfixed, together
with two measurements of the lattice potential. The factor `K` plays the
role of exp(C₂ A). Integer ticks measure progress in units of a lower bound
on the potential gained in a stretch.

The inductive recurrence specifies local numerical changes only. Its
constructors are independent of the coordinate solver. Realizing them by
lattice search, integration, and geometric covering is a separate problem.
-/

namespace IP.GaussianCost

/-- Powers of two as exact rationals. -/
def exp2 (j : Nat) : Rat := (2 : Rat)^j

private theorem exp2_add (i j : Nat) : exp2 (i+j) = exp2 i * exp2 j := by
  unfold exp2
  induction j with
  | zero => simp
  | succ j ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ _ j, Rat.mul_assoc]

private theorem exp2_mono {i j : Nat} (h : i ≤ j) : exp2 i ≤ exp2 j := by
  have e := Rat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Rat.natCast_pow, Rat.natCast_pow] at e
  exact e

private theorem exp2_nonneg (j : Nat) : 0 ≤ exp2 j :=
  Rat.le_of_lt (Rat.pow_pos (by decide : (0 : Rat) < 2))

/-- `2^c` pays for one dimension of local growth in Φ. `2^h` pays for
one dimension of loss in K. The parameter `t` sets the tick scale. -/
structure Budget where
  n : Nat
  J : Nat
  c : Nat
  h : Nat
  t : Nat

def Budget.unit (b : Budget) := b.t * (b.J + 1)^8

def Budget.maxDepth (b : Budget) := 2*b.n + 2*b.n*b.unit

def Budget.maxLevel (b : Budget) := exp2 (1 + 2*(b.c+b.h)*b.n)

structure State (b : Budget) where
  hidden : Nat
  free : Nat
  ticks : Nat
  K : Rat
  nested : hidden ≤ free
  ambient : free ≤ b.n
  tickBound : ticks ≤ b.n * b.unit
  lower : 1 ≤ K
  upper : K ≤ exp2 (b.h * b.n)

/-- Φ at the root, longest path in edges, node count, total Φ, and Φ
at any specified depth. -/
structure Report where
  phi : Rat
  depth : Nat
  nodes : Nat
  total : Rat
  level : Nat → Rat

def empty : Report := ⟨0, 0, 0, 0, fun _ => 0⟩

def merge (r s : Report) : Report :=
  ⟨r.phi + s.phi, max r.depth s.depth, r.nodes + s.nodes, r.total + s.total,
   fun i => r.level i + s.level i⟩

def forest (rs : List Report) : Report := rs.foldr merge empty

def node (φ : Rat) (r : Report) : Report :=
  ⟨φ, r.depth + 1, r.nodes + 1, φ + r.total, fun
    | 0 => φ
    | i + 1 => r.level i⟩

def leaf (φ : Rat) : Report :=
  ⟨φ, 0, 1, φ, fun
    | 0 => φ
    | _ + 1 => 0⟩

variable {b : Budget}

/-- The children of a rank-d branch share the same hidden data. Exposure
may lose up to d units of tick budget and a factor 2^(hd) in K. A stretch
earns at least one tick and pays for its increase of Φ through K. -/
inductive Recurrence : State b → Report → Prop where
  | stop {s : State b} {φ : Rat} (nonempty : 1 ≤ φ) : Recurrence s (leaf φ)
  | stretch {s u : State b} {φ : Rat} {r : Report}
      (nonempty : 1 ≤ φ) (hidden : s.hidden = u.hidden) (free : s.free = u.free)
      (progress : s.ticks < u.ticks) (price : r.phi * s.K ≤ φ * u.K)
      (child : Recurrence u r) : Recurrence s (node φ r)
  | expose {s u : State b} {φ : Rat} {d : Nat} {r : Report}
      (nonempty : 1 ≤ φ) (rank : 0 < d)
      (hidden : s.hidden = u.hidden + d) (free : s.free = u.free)
      (loss : s.ticks ≤ u.ticks + d*b.unit) (factor : s.K ≤ exp2 (b.h*d) * u.K)
      (price : r.phi ≤ exp2 (b.c*d) * φ)
      (child : Recurrence u r) : Recurrence s (node φ r)
  | branch {s u : State b} {φ : Rat} {d : Nat} {rs : List Report}
      (nonempty : 1 ≤ φ) (rank : 0 < d)
      (hidden : s.hidden = u.hidden) (free : s.free = u.free + d)
      (ticks : s.ticks = u.ticks) (factor : s.K = u.K)
      (price : (forest rs).phi ≤ exp2 (b.c*d) * φ)
      (children : ∀ r ∈ rs, Recurrence u r) : Recurrence s (node φ (forest rs))

/-- Count both the ticks still available and all future losses at exposures. -/
def State.fuel (s : State b) :=
  s.free + s.hidden + s.hidden*b.unit + (b.n*b.unit - s.ticks)

def State.exponent (s : State b) :=
  b.h*b.n + b.c*(s.hidden+s.free) + b.h*s.hidden

/-- The draft's discounted weight, rescaled by the same factor at every node. -/
def State.credit (s : State b) (φ : Rat) : Rat := φ * exp2 s.exponent / s.K

private theorem State.pos (s : State b) : 0 < s.K := by
  have := s.lower
  grind

private theorem frac_le {x y a d : Rat} (ha : 0 < a) (hd : 0 < d)
    (h : x*d ≤ y*a) : x/a ≤ y/d := by
  have eq : y/d*a = (y*a)/d := by simp only [Rat.div_def]; grind
  rw [← Rat.not_lt, Rat.lt_div_iff ha, eq, Rat.div_lt_iff hd, Rat.not_lt]
  exact h

private theorem State.pays (s : State b) {φ : Rat} (hφ : 0 ≤ φ) : φ ≤ s.credit φ := by
  have ha : s.K ≤ exp2 s.exponent :=
    Rat.le_trans s.upper (exp2_mono (by unfold exponent; omega))
  rw [credit, ← Rat.not_lt, Rat.div_lt_iff s.pos, Rat.not_lt]
  exact Rat.mul_le_mul_of_nonneg_left ha hφ

private theorem stretch_credit {s u : State b} {φ ψ : Rat}
    (hidden : s.hidden = u.hidden) (free : s.free = u.free)
    (price : ψ * s.K ≤ φ * u.K) :
    u.credit ψ ≤ s.credit φ := by
  apply frac_le u.pos s.pos
  have he : s.exponent = u.exponent := by simp only [State.exponent, hidden, free]
  rw [he]
  have := Rat.mul_le_mul_of_nonneg_right price (exp2_nonneg u.exponent)
  grind

/-- Simultaneously account for exposing e and fixing f dimensions. -/
private theorem move_credit {s u : State b} {φ ψ : Rat} {e f : Nat}
    (hφ : 1 ≤ φ) (hidden : s.hidden = u.hidden + e) (free : s.free = u.free + f)
    (factor : s.K ≤ exp2 (b.h*e) * u.K)
    (price : ψ ≤ exp2 (b.c*(e+f)) * φ) :
    u.credit ψ ≤ s.credit φ := by
  have he : s.exponent = u.exponent + b.c*(e+f) + b.h*e := by
    unfold State.exponent
    rw [hidden, free]
    grind
  have hp : 0 ≤ exp2 (b.c*(e+f)) * φ := Rat.mul_nonneg (exp2_nonneg _) (by grind)
  apply frac_le u.pos s.pos
  rw [he, exp2_add, exp2_add u.exponent]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_right price (exp2_nonneg _)) (Rat.le_of_lt s.pos))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left factor (Rat.mul_nonneg hp (exp2_nonneg _)))
  grind

private theorem move_fuel {s u : State b} {e f : Nat}
    (rank : 0 < e + f) (hidden : s.hidden = u.hidden + e) (free : s.free = u.free + f)
    (loss : s.ticks ≤ u.ticks + e*b.unit) : u.fuel < s.fuel := by
  have := u.tickBound
  unfold State.fuel
  rw [hidden, free, Nat.add_mul]
  omega

private structure Good (s : State b) (r : Report) : Prop where
  depth : r.depth ≤ s.fuel
  count : (r.nodes : Rat) ≤ r.total
  level : ∀ i, r.level i ≤ s.credit r.phi
  work : r.total ≤ ((s.fuel+1 : Nat) : Rat) * s.credit r.phi

private theorem Good.leaf_case (s : State b) {φ : Rat} (hφ : 1 ≤ φ) :
    Good s (leaf φ) := by
  have h := s.pays (φ := φ) (by grind)
  have h' : 0 ≤ s.credit φ := by grind
  refine ⟨Nat.zero_le _, hφ, ?_, ?_⟩
  · intro i
    cases i
    · exact h
    · exact h'
  · have := Rat.mul_nonneg (Rat.natCast_nonneg (a := s.fuel)) h'
    simp only [leaf, Rat.natCast_add, Rat.add_mul]
    change φ ≤ _ + (1 : Rat) * s.credit φ
    grind

private theorem Good.node_case {s u : State b} {φ : Rat} {r : Report}
    (child : Good u r) (hφ : 1 ≤ φ) (progress : u.fuel < s.fuel)
    (paid : u.credit r.phi ≤ s.credit φ) : Good s (node φ r) := by
  have h := s.pays (φ := φ) (by grind)
  have h' : 0 ≤ s.credit φ := by grind
  refine ⟨Nat.le_trans (Nat.succ_le_succ child.depth) progress, ?_, ?_, ?_⟩
  · have hc := child.count
    simp only [node, Rat.natCast_add]
    change (r.nodes : Rat) + 1 ≤ _
    grind
  · intro i
    cases i with
    | zero => exact h
    | succ i => exact Rat.le_trans (child.level i) paid
  · have h₁ := Rat.mul_le_mul_of_nonneg_left paid (Rat.natCast_nonneg (a := u.fuel+1))
    have h₂ := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr progress) h'
    have hw := Rat.le_trans child.work (Rat.le_trans h₁ h₂)
    simp only [node, Rat.natCast_add, Rat.add_mul]
    change φ + r.total ≤ _ + (1 : Rat) * s.credit φ
    grind

private theorem Good.forest_case {s : State b} {rs : List Report}
    (h : ∀ r ∈ rs, Good s r) : Good s (forest rs) := by
  induction rs with
  | nil =>
    constructor <;> simp [forest, empty, State.credit, Rat.div_def, Rat.le_refl]
  | cons r rs ih =>
    have h₁ := h r List.mem_cons_self
    have h₂ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have add : s.credit (r.phi + (forest rs).phi) =
        s.credit r.phi + s.credit (forest rs).phi := by
      simp only [State.credit, Rat.div_def, Rat.add_mul]
    change Good s (merge r (forest rs))
    refine ⟨Nat.max_le.mpr ⟨h₁.depth, h₂.depth⟩, ?_, ?_, ?_⟩
    · have := h₁.count
      have := h₂.count
      simp only [merge, Rat.natCast_add]
      grind
    · intro i
      have := h₁.level i
      have := h₂.level i
      simp only [merge, add]
      grind
    · have := h₁.work
      have := h₂.work
      simp only [merge, add, Rat.mul_add]
      grind

private theorem account {s : State b} {r : Report} (h : Recurrence s r) : Good s r := by
  induction h with
  | stop hφ => exact Good.leaf_case _ hφ
  | @stretch s u φ r hφ hidden free progress price _ ih =>
    apply Good.node_case ih hφ _ (stretch_credit hidden free price)
    have := u.tickBound
    unfold State.fuel
    rw [hidden, free]
    omega
  | @expose s u φ d r hφ rank hidden free loss factor price _ ih =>
    apply Good.node_case ih hφ
    · exact move_fuel (f := 0) rank hidden free loss
    · exact move_credit (f := 0) hφ hidden free factor price
  | @branch s u φ d rs hφ rank hidden free ticks factor price _ ih =>
    apply Good.node_case (Good.forest_case ih) hφ
    · apply move_fuel (e := 0) _ hidden free
      · simp [ticks]
      · simpa using rank
    · apply move_credit (e := 0) hφ hidden free
      · simp [factor, exp2, Rat.le_refl]
      · simpa using price

private theorem State.fuel_bound (s : State b) : s.fuel ≤ b.maxDepth := by
  have h := s.ambient
  have h' := s.nested
  have := Nat.mul_le_mul_right b.unit (Nat.le_trans h' h)
  unfold State.fuel Budget.maxDepth
  rw [Nat.mul_assoc]
  omega

private theorem State.credit_bound (s : State b) {φ : Rat} (root : φ ≤ 2) :
    s.credit φ ≤ b.maxLevel := by
  have hh := Nat.le_trans s.nested s.ambient
  have e : s.exponent ≤ 2*(b.c+b.h)*b.n := by
    have h₁ := Nat.mul_le_mul_left b.c (Nat.add_le_add hh s.ambient)
    have h₂ := Nat.mul_le_mul_left b.h hh
    unfold exponent
    grind
  rw [credit, ← Rat.not_lt, Rat.lt_div_iff s.pos, Rat.not_lt]
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_right root (exp2_nonneg _))
  apply Rat.le_trans (Rat.mul_le_mul_of_nonneg_left (exp2_mono e) (by decide : (0:Rat) ≤ 2))
  have h := Rat.mul_le_mul_of_nonneg_left s.lower (exp2_nonneg (1 + 2*(b.c+b.h)*b.n))
  unfold Budget.maxLevel
  rw [exp2_add 1] at h ⊢
  have h1 : exp2 1 = 2 := by simp [exp2]
  rw [h1, Rat.mul_one] at h
  rw [h1]
  exact h

/-- A concrete bound for the whole numerical tree, independent of all
branch ranks and arities. The per-level bound excludes the depth factor. -/
theorem tree_bound {s : State b} {r : Report} (h : Recurrence s r) (root : r.phi ≤ 2) :
    r.depth ≤ b.maxDepth ∧
    (∀ i, r.level i ≤ b.maxLevel) ∧
    (r.nodes : Rat) ≤ r.total ∧
    r.total ≤ ((b.maxDepth+1 : Nat) : Rat) * b.maxLevel := by
  have g := account h
  have hc := s.credit_bound root
  refine ⟨Nat.le_trans g.depth s.fuel_bound, fun i => Rat.le_trans (g.level i) hc,
    g.count, Rat.le_trans g.work ?_⟩
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_left hc Rat.natCast_nonneg)
    (Rat.mul_le_mul_of_nonneg_right
      (Rat.natCast_le_natCast.mpr (Nat.succ_le_succ s.fuel_bound)) (exp2_nonneg _))

end IP.GaussianCost
