import IP.Rational

/-!
# Lifting covers through a flag of projections

This is the algebraic acceptance step in §2.4 of the Gaussian fiber draft
and §2.2 of the nested projection draft. The ambient points and targets
are rational. A cover includes maps producing both lifts for every target.
The construction adds their lattice coefficients and mixes their body
points. It does not construct the input covers from analytic tests.
-/

namespace IP.Cover

variable {m n : Nat}

abbrev Vec (m : Nat) := Fin m → Rat
abbrev Block (m : Nat) := List (Fin m)

/-- Integral combinations in the current coordinates. The columns may
be skew, and the lifting argument needs no rank restriction. -/
structure Lattice (n m : Nat) where
  image : Point n → Vec m
  add : ∀ (x y : Point n) i, image (fun j => x j + y j) i = image x i + image y i

theorem Lattice.zero (L : Lattice n m) (i : Fin m) : L.image (fun _ => 0) i = 0 := by
  have h := L.add (fun _ => 0) (fun _ => 0) i
  simp only [Int.zero_add] at h
  grind

theorem Lattice.neg (L : Lattice n m) (x : Point n) (i : Fin m) :
    L.image (fun j => -x j) i = -L.image x i := by
  have h := L.add (fun j => -x j) x i
  rw [show (fun j => -x j + x j) = (fun _ => 0) by funext; omega, L.zero] at h
  grind

def standard (m : Nat) : Lattice m m where
  image z i := (z i : Rat)
  add x y i := Rat.intCast_add (x i) (y i)

def mix (u v : Rat) (x y : Vec m) : Vec m :=
  fun i => (u * x i + v * y i) / (u + v)

theorem mix_eq {u v : Rat} (h : 0 < u + v) (x y : Vec m) (i : Fin m) :
    (u + v) * mix u v x y i = u * x i + v * y i := by
  rw [mix, Rat.mul_comm, Rat.div_mul_cancel (Rat.ne_of_gt h)]

def Convex (K : Vec m → Prop) : Prop :=
  ∀ {u v : Rat}, 0 ≤ u → 0 ≤ v → 0 < u+v →
    ∀ {x y : Vec m}, K x → K y → K (mix u v x y)

def linear (a x : Vec m) : Rat := ((List.finRange m).map fun i => a i * x i).sum

def body (p : Rational.System m) (x : Vec m) : Prop :=
  ∀ r ∈ p, linear r.a x ≤ r.b

theorem linear_mix {u v : Rat} (h : 0 < u+v) (a x y : Vec m) :
    (u+v) * linear a (mix u v x y) = u * linear a x + v * linear a y := by
  unfold linear
  induction List.finRange m with
  | nil => simp [Rat.zero_add]
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    have := mix_eq h x y i
    grind

theorem body_convex (p : Rational.System m) : Convex (body p) := by
  intro u v hu hv h x y hx hy r hr
  apply Rat.le_of_mul_le_mul_left _ h
  rw [linear_mix h]
  have h₁ := Rat.mul_le_mul_of_nonneg_left (hx r hr) hu
  have h₂ := Rat.mul_le_mul_of_nonneg_left (hy r hr) hv
  rw [Rat.add_mul]
  grind

variable {K : Vec m → Prop} {L : Lattice n m} {V W : Block m} {u v : Rat}

/-- The projected target is met by a lattice vector and a scaled body
point. Both witnesses live in the original coordinates. -/
structure Projected (L : Lattice n m) (K : Vec m → Prop) (V : Block m) (u : Rat) where
  point : Vec m → Vec m
  coeff : Vec m → Point n
  inside : ∀ z, K (point z)
  hit : ∀ z, ∀ i ∈ V, z i = L.image (coeff z) i + u * point z i

/-- The new block is covered using a single fiber over `center`.
The correcting lattice vector vanishes on the previous projection. -/
structure Fiber (L : Lattice n m) (K : Vec m → Prop) (V W : Block m) (v : Rat) where
  center : Vec m
  cover : Projected L K W v
  fixed : ∀ z, ∀ i ∈ V, cover.point z i = center i
  kernel : ∀ z, ∀ i ∈ V, L.image (cover.coeff z) i = 0

/-- First reserve the contribution from the fixed visible coordinate
of the fiber. The second lift corrects the remaining error. -/
def compose (C : Projected L K V u) (F : Fiber L K V W v) (cv : Convex K)
    (hu : 0 ≤ u) (hv : 0 < v) : Projected L K (V ++ W) (u + v) := by
  have h : 0 < u+v := by grind
  let first (z : Vec m) : Vec m := fun i => z i - v * F.center i
  let rest (z : Vec m) : Vec m :=
    fun i => z i - L.image (C.coeff (first z)) i - u * C.point (first z) i
  refine ⟨fun z => mix u v (C.point (first z)) (F.cover.point (rest z)),
    fun z j => C.coeff (first z) j + F.cover.coeff (rest z) j,
    fun z => cv hu (Rat.le_of_lt hv) h (C.inside _) (F.cover.inside _), ?_⟩
  intro z i hi
  rw [L.add, mix_eq h]
  rcases List.mem_append.mp hi with hi | hi
  · rw [F.kernel _ i hi, F.fixed _ i hi]
    have h₁ := C.hit (first z) i hi
    dsimp only [first] at h₁ ⊢
    grind
  · have h₂ := F.cover.hit (rest z) i hi
    dsimp only [rest] at h₂ ⊢
    grind

/-- A point of K in the affine lattice with offset b. -/
structure Hit (L : Lattice n m) (K : Vec m → Prop) (b : Vec m) where
  point : Vec m
  coeff : Point n
  inside : K point
  affine : ∀ i, point i = b i + L.image coeff i

/-- Fill the unused scale with any point of K, obtained from the cover
itself. This works for a body that does not contain the origin. -/
def finish (C : Projected L K V u) (full : ∀ i, i ∈ V) (cv : Convex K)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (b : Vec m) : Hit L K b := by
  have eq : u + (1-u) = 1 := by grind
  have h : 0 < u + (1-u) := by grind
  let y := C.point b
  let z : Vec m := fun i => b i - (1-u) * y i
  refine ⟨mix u (1-u) (C.point z) y, fun j => -C.coeff z j,
    cv hu (by grind) h (C.inside _) (C.inside _), ?_⟩
  intro i
  rw [L.neg]
  have hm := mix_eq h (C.point z) y i
  rw [eq, Rat.one_mul] at hm
  have hc := C.hit z i (full i)
  dsimp only [z] at hc hm ⊢
  grind

/-- The lift for the standard lattice yields an integer witness for the
original rational rows, with no relaxation. -/
def integerPoint {p : Rational.System m} (a : Hit (standard m) (body p) (fun _ => 0)) :
    {x : Point m // Rational.Feasible p x} := by
  have he : a.point = fun i => (a.coeff i : Rat) := by
    funext i
    simpa only [standard, Rat.zero_add] using a.affine i
  have h := a.inside
  rw [he] at h
  exact ⟨a.coeff, h⟩

private theorem half_pos : (0 : Rat) < 1/2 := by
  rw [Rat.lt_div_iff (by decide), Rat.zero_mul]
  decide

private theorem half_add : (1 : Rat)/2 + 1/2 = 1 := by
  simp only [Rat.div_def]
  grind

/-- Gaussian acceptance uses exactly two half-body contributions. -/
def gaussianHit (C : Projected L K V (1/2)) (F : Fiber L K V W (1/2))
    (full : ∀ i, i ∈ V ++ W) (cv : Convex K) (b : Vec m) : Hit L K b :=
  finish (compose C F cv (Rat.le_of_lt half_pos) half_pos) full cv
    (Rat.add_nonneg (Rat.le_of_lt half_pos) (Rat.le_of_lt half_pos))
    (by rw [half_add]; exact Rat.le_refl) b

def gaussianPoint {p : Rational.System m}
    (C : Projected (standard m) (body p) V (1/2))
    (F : Fiber (standard m) (body p) V W (1/2)) (full : ∀ i, i ∈ V ++ W) :
    {x : Point m // Rational.Feasible p x} :=
  integerPoint (gaussianHit C F full (body_convex p) (fun _ => 0))

/-- Total scale through level j. -/
def used (j : Nat) : Rat := 1 - (1/2 : Rat)^j

theorem used_step (j : Nat) : used j + (1/2 : Rat)^(j+1) = used (j+1) := by
  simp only [used, Rat.pow_succ]
  have := half_add
  grind

theorem used_nonneg (j : Nat) : 0 ≤ used j := by
  induction j with
  | zero => simp only [used, Rat.pow_zero]; grind
  | succ j ih =>
    rw [← used_step]
    exact Rat.add_nonneg ih (Rat.le_of_lt (Rat.pow_pos half_pos))

theorem used_lt_one (j : Nat) : used j < 1 := by
  have h (x : Rat) (hx : 0 < x) : 1-x < 1 := by grind
  exact h _ (Rat.pow_pos half_pos)

/-- A flag starts at the point projection. Each fiber lives over the
previous block, and the block added at level j has scale 2^(-j). -/
inductive Flag (L : Lattice n m) (K : Vec m → Prop) : Nat → Block m → Type where
  | start (x : Vec m) (inside : K x) : Flag L K 0 []
  | step {j : Nat} {V W : Block m} (previous : Flag L K j V)
      (fiber : Fiber L K V W ((1/2 : Rat)^(j+1))) : Flag L K (j+1) (V ++ W)

def Flag.project (cv : Convex K) :
    {j : Nat} → {V : Block m} → Flag L K j V → Projected L K V (used j)
  | _, _, .start x inside =>
    ⟨fun _ => x, fun _ _ => 0, fun _ => inside, by simp⟩
  | _, _, .step previous F => by
    rw [← used_step]
    exact compose (Flag.project cv previous) F cv (used_nonneg _) (Rat.pow_pos half_pos)

def nestedHit {j : Nat} (chain : Flag L K j V) (full : ∀ i, i ∈ V) (cv : Convex K)
    (b : Vec m) : Hit L K b :=
  finish (chain.project cv) full cv (used_nonneg _) (Rat.le_of_lt (used_lt_one _)) b

def nestedPoint {p : Rational.System m} {j : Nat}
    (chain : Flag (standard m) (body p) j V) (full : ∀ i, i ∈ V) :
    {x : Point m // Rational.Feasible p x} :=
  integerPoint (nestedHit chain full (body_convex p) (fun _ => 0))

/-! ## Concrete local covers for translated boxes

A side of length at least 1/s projects to an interval covering at
scale s by integer translates. The floor construction provides both
kinds of input data used above for every rational translation.
-/

def Box (a : Vec m) (side : Rat) (x : Vec m) : Prop :=
  ∀ i, a i ≤ x i ∧ x i ≤ a i + side

theorem box_convex (a : Vec m) (side : Rat) : Convex (Box a side) := by
  intro u v hu hv h x y hx hy i
  constructor
  · apply Rat.le_of_mul_le_mul_left _ h
    rw [mix_eq h, Rat.add_mul]
    have := Rat.mul_le_mul_of_nonneg_left (hx i).1 hu
    have := Rat.mul_le_mul_of_nonneg_left (hy i).1 hv
    grind
  · apply Rat.le_of_mul_le_mul_left _ h
    rw [mix_eq h, Rat.add_mul]
    have := Rat.mul_le_mul_of_nonneg_left (hx i).2 hu
    have := Rat.mul_le_mul_of_nonneg_left (hy i).2 hv
    grind

private theorem floor_interval (a z s : Rat) (hs : 0 < s) :
    a ≤ (z - ((z - s*a).floor : Rat)) / s ∧
    (z - ((z - s*a).floor : Rat)) / s ≤ a + 1/s := by
  have h := Rat.floor_le (z - s*a)
  have h' := Rat.lt_floor_add_one (z - s*a)
  rw [Rat.intCast_add, show (↑(1:Int) : Rat) = 1 from rfl] at h'
  constructor
  · rw [← Rat.not_lt, Rat.div_lt_iff hs, Rat.not_lt, Rat.mul_comm a s]
    grind
  · rw [← Rat.not_lt, Rat.lt_div_iff hs, Rat.not_lt, Rat.add_mul,
      Rat.div_mul_cancel (Rat.ne_of_gt hs), Rat.mul_comm a s]
    grind

def boxCover (a : Vec m) (V : Block m) {s side : Rat} (hs : 0 < s) (width : 1/s ≤ side) :
    Projected (standard m) (Box a side) V s where
  point z i := (z i - ((z i - s*a i).floor : Rat)) / s
  coeff z i := (z i - s*a i).floor
  inside z i := by
    have h := floor_interval (a i) (z i) s hs
    exact ⟨h.1, Rat.le_trans h.2 (Rat.add_le_add_left.mpr width)⟩
  hit z i _ := by
    simp only [standard]
    rw [Rat.mul_comm s (_ / s), Rat.div_mul_cancel (Rat.ne_of_gt hs)]
    grind

private def restrict (a z : Vec m) (s : Rat) (W : Block m) (i : Fin m) : Rat :=
  let mask := min (W.filter fun j => j == i).length 1
  s*a i + (mask : Rat) * (z i - s*a i)

private theorem restrict_in (a z : Vec m) (s : Rat) {i : Fin m} (hi : i ∈ W) :
    restrict a z s W i = z i := by
  have e : 1 ≤ (W.filter fun j => j == i).length :=
    List.length_pos_iff_exists_mem.mpr ⟨i, List.mem_filter.mpr ⟨hi, by simp⟩⟩
  simp only [restrict, Nat.min_eq_right e, show ((1 : Nat) : Rat) = 1 from rfl]
  grind

private theorem restrict_out (a z : Vec m) (s : Rat) {i : Fin m} (hi : i ∉ W) :
    restrict a z s W i = s*a i := by
  have e : (W.filter fun j => j == i) = [] := by
    simp only [List.filter_eq_nil_iff, beq_iff_eq]
    exact fun j hj he => hi (he ▸ hj)
  simp [restrict, e, Rat.add_zero]

def boxFiber (a : Vec m) (V W : Block m) (disjoint : ∀ i ∈ V, i ∉ W)
    {s side : Rat} (hs : 0 < s) (width : 1/s ≤ side) :
    Fiber (standard m) (Box a side) V W s := by
  let C := boxCover a W hs width
  let target (z : Vec m) := restrict a z s W
  refine ⟨a, ⟨fun z => C.point (target z), fun z => C.coeff (target z),
    fun z => C.inside (target z), ?_⟩, ?_, ?_⟩
  · intro z i hi
    have h := C.hit (target z) i hi
    rw [show target z i = z i from restrict_in _ _ _ hi] at h
    exact h
  · intro z i hi
    simp only [C, boxCover, target, restrict_out a z s (disjoint i hi)]
    rw [show s*a i - s*a i = 0 by grind, show (0 : Rat).floor = 0 from Rat.floor_intCast 0,
      Rat.intCast_zero, show s*a i - 0 = s*a i by grind, Rat.mul_comm, Rat.mul_div_cancel
        (Rat.ne_of_gt hs)]
  · intro z i hi
    simp only [C, boxCover, target, restrict_out a z s (disjoint i hi), standard]
    rw [show s*a i - s*a i = 0 by grind, show (0 : Rat).floor = 0 from Rat.floor_intCast 0,
      Rat.intCast_zero]

end IP.Cover
