import Std

/-!
# Cost of the nested projection recurrence

We prove the numerical accounting in Proposition 2.1 of *Integer Programming
by Nested Projections* for finite trees with rational weights. A node carries
weight `Q ≥ 1`. The local premises are precisely a branch price `B^d` or a
transfer price `E_j^q` bounding the sum of child weights relative to `Q`.
The measure and amortized estimate are derived below. We allow arbitrary
positive ranks, numbers of children, and flag heights.

The geometric construction of those prices and the cost per unit weight
are separate from this recurrence. The results do not assert that the
coordinate solver in `IP.Nested` achieves these prices.
-/

namespace IP.NestedCost

/-! ## Rational arithmetic -/

theorem nonneg {a : Rat} (ha : 1 ≤ a) : 0 ≤ a :=
  Rat.le_trans (by decide : (0 : Rat) ≤ 1) ha

theorem add_mono {a b c d : Rat} (h : a ≤ b) (g : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr h) (Rat.add_le_add_left.mpr g)

theorem mul_mono {a b c d : Rat} (h : a ≤ b) (g : c ≤ d)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : a * c ≤ b * d :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_right h hc)
    (Rat.mul_le_mul_of_nonneg_left g hb)

theorem one_mul_le {a b : Rat} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b := by
  have aux := mul_mono ha hb (nonneg ha) (by decide)
  rwa [Rat.one_mul] at aux

theorem pow_ge_one {a : Rat} (ha : 1 ≤ a) (n : Nat) : 1 ≤ a^n := by
  induction n with
  | zero => rw [Rat.pow_zero]; exact Rat.le_refl
  | succ n ih => rw [Rat.pow_succ]; exact one_mul_le ih ha

theorem pow_add (a : Rat) (m n : Nat) : a^(m+n) = a^m * a^n := by
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ, Rat.mul_assoc]

theorem mul_pow (a b : Rat) (n : Nat) : (a*b)^n = a^n * b^n := by
  induction n with
  | zero => simp only [Rat.pow_zero, Rat.one_mul]
  | succ n ih =>
    rw [Rat.pow_succ, ih, Rat.pow_succ, Rat.pow_succ]
    grind

theorem pow_mono {a b : Rat} (ha : 0 ≤ a) (h : a ≤ b) (n : Nat) :
    a^n ≤ b^n := by
  induction n with
  | zero => rw [Rat.pow_zero, Rat.pow_zero]; exact Rat.le_refl
  | succ n ih =>
    rw [Rat.pow_succ, Rat.pow_succ]
    exact mul_mono ih h (Rat.pow_nonneg (Rat.le_trans ha h)) ha

/-! ## The flag and its transitions -/

/-- One multiplicative price per dimension moved. -/
structure Price where
  val : Rat
  ge : 1 ≤ val

/-- Each entry is the price at level `j` and the gap `k - m_{j-1}`.
At a branch all dimensions decrease equally, preserving all gaps. -/
abbrev Flag := List (Price × Nat)

def gaps : Flag → Nat
  | [] => 0
  | (_, g) :: fs => g + gaps fs

def premium : Flag → Rat
  | [] => 1
  | (e, g) :: fs => e.val^g * premium fs

def rank (k : Nat) (fs : Flag) : Nat := k + gaps fs

def reserve (B : Price) (k : Nat) (fs : Flag) : Rat :=
  B.val^k * premium fs

theorem premium_ge (fs : Flag) : 1 ≤ premium fs := by
  induction fs with
  | nil => exact Rat.le_refl
  | cons p fs ih => exact one_mul_le (pow_ge_one p.1.ge p.2) ih

theorem reserve_ge (B : Price) (k : Nat) (fs : Flag) : 1 ≤ reserve B k fs :=
  one_mul_le (pow_ge_one B.ge k) (premium_ge fs)

/-- A transfer decreases exactly one gap by `q`. The relation chooses any
level and records its own price. -/
inductive Transfer (q : Nat) (e : Price) : Flag → Flag → Prop where
  | here {g fs} : Transfer q e ((e, g + q) :: fs) ((e, g) :: fs)
  | later {fs fs' p} : Transfer q e fs fs' → Transfer q e (p :: fs) (p :: fs')

theorem Transfer.gap_eq {q e fs fs'} (h : Transfer q e fs fs') :
    gaps fs = gaps fs' + q := by
  induction h with
  | here => simp only [gaps]; omega
  | later _ ih => simp only [gaps, ih]; omega

theorem Transfer.price_eq {q e fs fs'} (h : Transfer q e fs fs') :
    premium fs = e.val^q * premium fs' := by
  induction h with
  | here => simp only [premium, pow_add]; grind
  | later _ ih => simp only [premium, ih]; grind

/-- Parameters are the old dimension and flag, the new dimension and flag,
and the allowed ratio of the sum of child weights to the parent weight. -/
inductive Move (B : Price) : Nat → Flag → Nat → Flag → Rat → Prop where
  | branch {d k fs} : 0 < d → Move B (k+d) fs k fs (B.val^d)
  | transfer {q k e fs fs'} : 0 < q → Transfer q e fs fs' →
      Move B k fs k fs' (e.val^q)

variable {B : Price} {k k' : Nat} {fs fs' : Flag} {r : Rat}

theorem Move.decrease (h : Move B k fs k' fs' r) :
    rank k' fs' + 1 ≤ rank k fs := by
  unfold rank
  cases h with
  | branch => omega
  | transfer hq ht => rw [ht.gap_eq]; omega

theorem Move.paid (h : Move B k fs k' fs' r) :
    reserve B k' fs' * r = reserve B k fs := by
  unfold reserve
  cases h with
  | branch => rw [pow_add]; grind
  | transfer _ ht => rw [ht.price_eq]; grind

/-! ## Trees and local prices -/

inductive Tree where
  | node (Q : Rat) (children : List Tree)

def Tree.weight : Tree → Rat
  | .node Q _ => Q

def Tree.total : Tree → Rat
  | .node Q cs => Q + (cs.map total).sum

def Tree.depth : Tree → Nat
  | .node _ cs => (cs.map (fun t => depth t + 1)).foldr max 0

def Tree.nodes : Tree → Nat
  | .node _ cs => 1 + (cs.map nodes).sum

/-- The only accounting inputs on a tree. There is no depth premise,
global weight premise or limit on the number of children. -/
inductive Local (B : Price) : Nat → Flag → Tree → Prop where
  | leaf {k fs Q} : 1 ≤ Q → Local B k fs (.node Q [])
  | step {k fs k' fs' r Q cs} : 1 ≤ Q →
      Move B k fs k' fs' r →
      (cs.map Tree.weight).sum ≤ r * Q →
      (∀ t ∈ cs, Local B k' fs' t) →
      Local B k fs (.node Q cs)

variable {t : Tree}

theorem Local.weight_ge (h : Local B k fs t) : 1 ≤ t.weight := by
  cases h with
  | leaf hQ => exact hQ
  | step hQ _ _ _ => exact hQ

private theorem max_le (cs : List Tree) (m : Nat)
    (h : ∀ t ∈ cs, t.depth + 1 ≤ m) :
    (cs.map fun t => t.depth + 1).foldr max 0 ≤ m := by
  induction cs with
  | nil => exact Nat.zero_le _
  | cons a cs ih =>
    simp only [List.map_cons, List.foldr_cons, Nat.max_le]
    exact ⟨h a List.mem_cons_self, ih (fun t ht => h t (.tail _ ht))⟩

theorem Local.depth_le (h : Local B k fs t) : t.depth ≤ rank k fs := by
  induction h with
  | leaf => rw [Tree.depth]; exact Nat.zero_le _
  | step _ hm _ _ ih =>
    rw [Tree.depth]
    exact max_le _ _ fun t ht => Nat.le_trans (Nat.succ_le_succ (ih t ht)) hm.decrease

private theorem sum_nodes_le (cs : List Tree)
    (h : ∀ t ∈ cs, (t.nodes : Rat) ≤ t.total) :
    ((cs.map Tree.nodes).sum : Nat) ≤ (cs.map Tree.total).sum := by
  induction cs with
  | nil => exact Rat.le_refl
  | cons a cs ih =>
    rw [List.map_cons, List.sum_cons, Rat.natCast_add, List.map_cons, List.sum_cons]
    exact add_mono (h a List.mem_cons_self) (ih (fun t ht => h t (.tail _ ht)))

theorem Local.nodes_le (h : Local B k fs t) : (t.nodes : Rat) ≤ t.total := by
  induction h with
  | leaf hQ =>
    simp only [Tree.nodes, Tree.total, List.map_nil, List.sum_nil, Nat.add_zero, Rat.add_zero]
    exact hQ
  | step hQ _ _ _ ih =>
    rw [Tree.nodes, Tree.total, Rat.natCast_add]
    exact add_mono hQ (sum_nodes_le _ ih)

private theorem sum_le (cs : List Tree) (a : Rat) (f : Tree → Rat)
    (h : ∀ t ∈ cs, f t ≤ a * t.weight) :
    (cs.map f).sum ≤ a * (cs.map Tree.weight).sum := by
  induction cs with
  | nil =>
    simp only [List.map_nil, List.sum_nil, Rat.mul_zero]
    exact Rat.le_refl
  | cons t ts ih =>
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons, Rat.mul_add]
    exact add_mono (h t List.mem_cons_self) (ih fun u hu => h u (.tail _ hu))

private theorem own_weight {Q : Rat} (hQ : 1 ≤ Q) (B : Price) (k : Nat) (fs : Flag) :
    Q ≤ reserve B k fs * Q := by
  have h := Rat.mul_le_mul_of_nonneg_right (reserve_ge B k fs) (nonneg hQ)
  rwa [Rat.one_mul] at h

/-- The sum of Q at any given distance from the root. -/
def Tree.level : Nat → Tree → Rat
  | 0, t => t.weight
  | d+1, .node _ cs => (cs.map (level d)).sum

theorem Local.level_le (h : Local B k fs t) (d : Nat) :
    Tree.level d t ≤ reserve B k fs * t.weight := by
  induction h generalizing d with
  | leaf hQ =>
    cases d with
    | zero => exact own_weight hQ _ _ _
    | succ d => exact Rat.le_trans (nonneg hQ) (own_weight hQ _ _ _)
  | @step k fs k' fs' r Q cs hQ hm hsum _ ih =>
    cases d with
    | zero => exact own_weight hQ _ _ _
    | succ d =>
      rw [Tree.level, Tree.weight]
      refine Rat.le_trans (sum_le cs (reserve B k' fs') _ (fun u hu => ih u hu d)) ?_
      have hp := Rat.mul_le_mul_of_nonneg_left hsum (nonneg (reserve_ge B k' fs'))
      rwa [← Rat.mul_assoc, hm.paid] at hp

/-- Global cost before substituting the initial gaps. -/
theorem Local.total_le (h : Local B k fs t) :
    t.total ≤ ((rank k fs : Rat) + 1) * (reserve B k fs * t.weight) := by
  induction h with
  | @leaf k fs Q hQ =>
    simp only [Tree.total, Tree.weight, List.map_nil, List.sum_nil]
    rw [Rat.add_mul, Rat.one_mul, Rat.add_comm _ (reserve _ _ _ * _)]
    exact add_mono (own_weight hQ B k fs) (Rat.mul_nonneg Rat.natCast_nonneg
      (Rat.mul_nonneg (nonneg (reserve_ge B k fs)) (nonneg hQ)))
  | @step k fs k' fs' r Q cs hQ hm hsum kids ih =>
    rw [Tree.total, Tree.weight, Rat.add_mul, Rat.one_mul, Rat.add_comm _ (reserve _ _ _ * _)]
    refine add_mono (own_weight hQ B k fs) ?_
    have h₁ : (rank k' fs' : Rat) + 1 ≤ rank k fs := by
      have hx := Rat.natCast_le_natCast.mpr hm.decrease
      rw [Rat.natCast_add] at hx
      exact hx
    have hc (u : Tree) (hu : u ∈ cs) :
        u.total ≤ ((rank k fs : Rat) * reserve B k' fs') * u.weight := by
      rw [Rat.mul_assoc]
      exact Rat.le_trans (ih u hu) (Rat.mul_le_mul_of_nonneg_right h₁
        (Rat.mul_nonneg (nonneg (reserve_ge B k' fs')) (nonneg (kids u hu).weight_ge)))
    refine Rat.le_trans (sum_le cs _ _ hc) ?_
    have hv := Rat.mul_le_mul_of_nonneg_left hsum
      (Rat.mul_nonneg (Rat.natCast_nonneg (a := rank k fs)) (nonneg (reserve_ge B k' fs')))
    rwa [Rat.mul_assoc _ _ (r * Q), ← Rat.mul_assoc (reserve _ _ _), hm.paid] at hv

/-! ## The initial flag -/

/-- All proper images are points at the root, so all gaps equal `n`. -/
def root (n : Nat) (es : List Price) : Flag :=
  es.map fun e => (e, n)

def product : List Price → Rat
  | [] => 1
  | e :: es => e.val * product es

theorem product_ge (es : List Price) : 1 ≤ product es := by
  induction es with
  | nil => exact Rat.le_refl
  | cons e es ih => exact one_mul_le e.ge ih

theorem root_rank (es : List Price) (n : Nat) :
    rank n (root n es) = (es.length + 1) * n := by
  suffices gaps (root n es) = es.length * n by
    rw [rank, this, Nat.succ_mul, Nat.add_comm]
  induction es with
  | nil => simp [gaps, root]
  | cons e es ih =>
    change n + gaps (root n es) = (es.length + 1) * n
    rw [ih, Nat.succ_mul, Nat.add_comm]

theorem root_reserve (B : Price) (es : List Price) (n : Nat) :
    reserve B n (root n es) = B.val^n * (product es)^n := by
  suffices premium (root n es) = (product es)^n by rw [reserve, this]
  induction es with
  | nil =>
    change 1 = (1 : Rat)^n
    induction n with
    | zero => rfl
    | succ n ih => rw [Rat.pow_succ, ← ih, Rat.mul_one]
  | cons e es ih =>
    change e.val^n * premium (root n es) = (e.val * product es)^n
    rw [ih, mul_pow]

variable {es : List Price} {n : Nat}

theorem depth_bound (h : Local B n (root n es) t) :
    t.depth ≤ (es.length + 1) * n := by
  rw [← root_rank]
  exact h.depth_le

theorem level_bound (h : Local B n (root n es) t) (hQ : t.weight ≤ 3) (d : Nat) :
    Tree.level d t ≤ 3 * B.val^n * (product es)^n := by
  have hx := Rat.mul_le_mul_of_nonneg_left hQ (nonneg (reserve_ge B n (root n es)))
  refine Rat.le_trans (h.level_le d) (Rat.le_trans hx ?_)
  rw [root_reserve, Rat.mul_comm _ 3, ← Rat.mul_assoc]
  exact Rat.le_refl

/-- Sum over every node, with the actual finite product of local prices. -/
theorem total_bound (h : Local B n (root n es) t) (hQ : t.weight ≤ 3) :
    t.total ≤ (((es.length + 1) * n + 1 : Nat) : Rat) * 3 * B.val^n * (product es)^n := by
  refine Rat.le_trans h.total_le ?_
  have hp := Rat.mul_le_mul_of_nonneg_left hQ (nonneg (reserve_ge B n (root n es)))
  have hp' := Rat.mul_le_mul_of_nonneg_left hp
    (Rat.natCast_nonneg (a := rank n (root n es) + 1))
  rw [Rat.natCast_add] at hp'
  refine Rat.le_trans hp' ?_
  rw [root_rank, root_reserve, Rat.natCast_add]
  grind

/-! ## A uniform bound for summable prices -/

/-- An elementary finite majorant for the per-level prices.
With `x = 1/2`, level `j` has price at most `1 + C/2^j` starting at `j = 1`. -/
def Geometric (C : Nat) : Rat → List Price → Prop
  | _, [] => True
  | x, e :: es => e.val ≤ 1 + (C : Rat) * x ∧ Geometric C (x/2) es

theorem bernoulli (x : Rat) (hx : 0 ≤ x) (C : Nat) :
    1 + (C : Rat) * x ≤ (1+x)^C := by
  induction C with
  | zero =>
    change 1 + (0 : Rat) * x ≤ (1+x)^0
    rw [Rat.zero_mul, Rat.add_zero, Rat.pow_zero]
    exact Rat.le_refl
  | succ C ih =>
    rw [Rat.pow_succ, Rat.natCast_add]
    change 1 + ((C : Rat) + 1) * x ≤ _
    refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right ih (Rat.add_nonneg (by decide) hx))
    have hxx := Rat.mul_nonneg (Rat.natCast_nonneg (a := C)) (Rat.mul_nonneg hx hx)
    grind

private theorem telescope (x : Rat) (hx : 0 ≤ x) (hsmall : 2*x ≤ 1) :
    (1+x)*(1+4*(x/2)) ≤ 1+4*x := by
  have h₂ := Rat.mul_le_mul_of_nonneg_left hsmall hx
  rw [show (4 : Rat) * (x/2) = 2*x by grind]
  grind

theorem geometric_product {C : Nat} {x : Rat} (h : Geometric C x es)
    (hx : 0 ≤ x) (hsmall : 2*x ≤ 1) :
    product es ≤ (1 + 4*x)^C := by
  induction es generalizing x with
  | nil =>
    apply pow_ge_one
    have h4 := Rat.mul_nonneg (by decide : (0 : Rat) ≤ 4) hx
    grind
  | cons e es ih =>
    obtain ⟨he, hrest⟩ := h
    have half : 2*(x/2) = x := by grind
    have hhalf : 0 ≤ x/2 := by grind
    have htail := ih hrest hhalf (by rw [half]; grind)
    have hhead := Rat.le_trans he (bernoulli x hx C)
    rw [product]
    refine Rat.le_trans (mul_mono hhead htail
      (Rat.le_trans (nonneg e.ge) hhead) (nonneg (product_ge es))) ?_
    rw [← mul_pow]
    exact pow_mono (Rat.mul_nonneg (Rat.add_nonneg (by decide) hx)
      (Rat.add_nonneg (by decide) (Rat.mul_nonneg (by decide) hhalf))) (telescope x hx hsmall) C

theorem product_bound {C : Nat} (hg : Geometric C (1/2) es) :
    product es ≤ (3 : Rat)^C := by
  have hx : (0 : Rat) ≤ 1/2 := by grind
  have hs : (2 : Rat)*(1/2) ≤ 1 := by grind
  have hp := geometric_product hg hx hs
  rwa [show (1 : Rat) + 4*(1/2) = 3 by grind] at hp

/-- The exponential base is independent of flag height. The theorem is
about the numerical recurrence for the specified class of local prices. -/
theorem single_exponential {C : Nat} (h : Local B n (root n es) t)
    (hQ : t.weight ≤ 3) (hg : Geometric C (1/2) es) :
    t.total ≤ (((es.length + 1) * n + 1 : Nat) : Rat) * 3 * (B.val * 3^C)^n := by
  refine Rat.le_trans (total_bound h hQ) ?_
  rw [mul_pow B.val, ← Rat.mul_assoc]
  exact Rat.mul_le_mul_of_nonneg_left
    (pow_mono (nonneg (product_ge es)) (product_bound hg) n)
    (Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg (by decide))
      (Rat.pow_nonneg (nonneg B.ge)))

end IP.NestedCost
