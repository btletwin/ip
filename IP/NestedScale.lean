import IP.NestedCost

/-!
# Summing the transfer scales

This module proves a finite, rational version of the scale calculation
in §2.3 of *Integer Programming by Nested Projections*. A level is indexed
by `j ≥ 1`, its central factor by `A`, and its exterior factors by `z_b`
for `b = 1, 2, ...`. The parameter `G` bounds the product `H T` of the two
scale constants. We encode the central bound by its integral power
`A^(32^(j-1))`, and dominate the exponential tail by a power of two.

The input to the calculation consists of numbers. No lattice search,
covering hypothesis, or geometric subroutine is invoked.
-/

namespace IP.NestedCost

/-- Exact value of `2^(-j)`. -/
def decay (j : Nat) : Rat := (1/2 : Rat)^j

theorem decay_pos (j : Nat) : 0 < decay j :=
  Rat.pow_pos (by grind : (0 : Rat) < 1/2)

theorem decay_nonneg (j : Nat) : 0 ≤ decay j :=
  Rat.le_of_lt (decay_pos j)

theorem decay_add (i j : Nat) : decay (i+j) = decay i * decay j :=
  pow_add _ _ _

theorem decay_succ (i : Nat) : decay (i+1) = decay i / 2 := by
  rw [decay_add, show decay 1 = (1/2 : Rat) from Rat.pow_one _]
  grind

theorem decay_cancel (j : Nat) : (2 : Rat)^j * decay j = 1 := by
  unfold decay
  rw [← mul_pow, show (2 : Rat) * (1/2) = 1 by grind]
  induction j with
  | zero => rfl
  | succ j ih => rw [Rat.pow_succ, ih, Rat.one_mul]

theorem decay_mono {i j : Nat} (h : i ≤ j) : decay j ≤ decay i := by
  induction h with
  | refl => exact Rat.le_refl
  | @step j _ ih =>
    rw [decay_succ]
    have h₁ := decay_nonneg j
    have h₂ : (2 : Rat)*(decay j / 2) = decay j := by grind
    grind

private theorem pow_le_exp {a : Rat} (ha : 1 ≤ a) {i j : Nat} (h : i ≤ j) : a^i ≤ a^j := by
  induction h with
  | refl => exact Rat.le_refl
  | @step j _ ih =>
    rw [Rat.pow_succ]
    have g := Rat.mul_le_mul_of_nonneg_left ha (Rat.pow_nonneg (n := j) (nonneg ha))
    rw [Rat.mul_one] at g
    exact Rat.le_trans ih g

private theorem pow_reflect {a b : Rat} {m : Nat} (hm : 0 < m) (hb : 0 ≤ b)
    (h : a^m ≤ b^m) : a ≤ b := by
  cases m with
  | zero => omega
  | succ m =>
    apply Rat.not_lt.mp
    intro hlt
    have ha : 0 < a := by grind
    have h₁ := Rat.mul_le_mul_of_nonneg_right (pow_mono hb (Rat.le_of_lt hlt) m) hb
    have h₂ := Rat.mul_lt_mul_of_pos_left hlt (Rat.pow_pos (n := m) ha)
    rw [Rat.pow_succ, Rat.pow_succ] at h
    exact (Rat.not_lt.mpr (Rat.le_trans h h₁)) h₂

private theorem pow_mul (a : Rat) (i j : Nat) : a^(i*j) = (a^i)^j := by
  induction j with
  | zero => rw [Nat.mul_zero, Rat.pow_zero, Rat.pow_zero]
  | succ j ih => rw [Nat.mul_succ, pow_add, ih, Rat.pow_succ]

/-- The logarithm of the undamped central factor grows at most linearly
in the transfer level. -/
private theorem central_growth (G j : Nat) (hj : 0 < j) :
    G * 2^j * (j+1) * 32^j ≤ (128*G)^j := by
  have h₁ : G ≤ G^j := Nat.le_self_pow (Nat.ne_of_gt hj) _
  have h₂ : j+1 ≤ 2^j := Nat.lt_two_pow_self
  rw [show 128 * G = G*2*2*32 by omega, Nat.mul_pow, Nat.mul_pow, Nat.mul_pow]
  exact Nat.mul_le_mul_right _
    (Nat.mul_le_mul (Nat.mul_le_mul_right _ h₁) h₂)

private theorem exponent_gap (k : Nat) : 2^k * (k+1) ≤ 32^k := by
  have hk : k+1 ≤ 2^k := Nat.lt_two_pow_self
  refine Nat.le_trans (Nat.mul_le_mul_left (2^k) hk) ?_
  rw [← Nat.mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

/-- Damping by the exponent `32^(-(j-1))` leaves a summable price. -/
theorem central_price {A : Rat} {G j : Nat} (hj : 0 < j)
    (ha : A^(32^(j-1)) ≤ ((G * 2^j * (j+1) * 32^j : Nat) : Rat)) :
    A ≤ 1 + ((256*G : Nat) : Rat) * decay j := by
  cases j with
  | zero => omega
  | succ k =>
    let u := ((256*G : Nat) : Rat) * decay (k+1)
    have hu : 0 ≤ u := Rat.mul_nonneg Rat.natCast_nonneg (decay_nonneg _)
    have hv : 1 ≤ 1 + u := by grind
    have hp : ((128*G : Nat) : Rat) ≤ (1+u)^(2^k) := by
      apply Rat.le_trans _ (bernoulli u hu (2^k))
      have h₀ : (((2^k : Nat) : Rat)) * u = ((128*G : Nat) : Rat) := by
        unfold u
        rw [Rat.natCast_pow, decay_succ, show 256*G = (128*G)*2 by omega, Rat.natCast_mul]
        have hcancel := decay_cancel k
        change (2 : Rat)^k * ((((128*G : Nat) : Rat) * 2) * (decay k / 2)) = _
        grind
      rw [h₀]
      grind
    apply pow_reflect (Nat.pow_pos (by decide : 0 < 32)) (nonneg hv)
    have hg := Rat.natCast_le_natCast.mpr (central_growth G (k+1) hj)
    rw [Rat.natCast_pow] at hg
    refine Rat.le_trans (Rat.le_trans ha hg)
      (Rat.le_trans (pow_mono Rat.natCast_nonneg hp (k+1)) ?_)
    rw [← pow_mul]
    exact pow_le_exp hv (exponent_gap k)

/-! ## Outer scales -/

/-- The term at exterior scale `b` includes the multiplicity factor `F`.
The factor `2^(b a_{j-1})` has been enlarged to `2^b`. The last factor is
a dyadic upper envelope for the exponential tail. -/
def Outer (F j : Nat) : Nat → List Rat → Prop
  | _, [] => True
  | b, z :: zs =>
    0 ≤ z ∧ z ≤ (F : Rat) * 2^b * decay ((j+1) * 2^b) ∧ Outer F j (b+1) zs

private theorem tail_exponent (j b : Nat) : j + (b+1) + (b+1) ≤ (j+1)*2^(b+1) := by
  have hp : b+1 ≤ 2^b := Nat.lt_two_pow_self
  have hj := Nat.le_mul_of_pos_right j (Nat.pow_pos (n := b+1) (by decide : 0 < 2))
  rw [Nat.succ_mul, Nat.pow_succ]
  rw [Nat.pow_succ] at hj
  omega

theorem outer_price {F j b : Nat} {z : Rat}
    (hz : z ≤ (F : Rat) * 2^(b+1) * decay ((j+1)*2^(b+1))) :
    z ≤ (F : Rat) * decay j * decay (b+1) := by
  have h := decay_mono (tail_exponent j b)
  have g := Rat.mul_le_mul_of_nonneg_left h (Rat.mul_nonneg (Rat.natCast_nonneg (a := F))
    (Rat.pow_nonneg (n := b+1) (by decide : (0 : Rat) ≤ 2)))
  refine Rat.le_trans (Rat.le_trans hz g) ?_
  rw [decay_add, decay_add]
  have hx : (F : Rat) * 2^(b+1) * (decay j * decay (b+1) * decay (b+1)) =
      (F : Rat) * decay j * decay (b+1) * ((2 : Rat)^(b+1) * decay (b+1)) := by grind
  rw [hx, decay_cancel, Rat.mul_one]
  exact Rat.le_refl

theorem outer_sum {F j b : Nat} {zs : List Rat} (h : Outer F j (b+1) zs) :
    (∀ z ∈ zs, 0 ≤ z) ∧ zs.sum ≤ (F : Rat) * decay j * decay b := by
  induction zs generalizing b with
  | nil =>
    exact ⟨by simp, Rat.mul_nonneg
      (Rat.mul_nonneg Rat.natCast_nonneg (decay_nonneg _)) (decay_nonneg _)⟩
  | cons z zs ih =>
    obtain ⟨hn, hz, ht⟩ := h
    obtain ⟨hp, he⟩ := ih ht
    refine ⟨List.forall_mem_cons.mpr ⟨hn, hp⟩, ?_⟩
    rw [List.sum_cons]
    refine Rat.le_trans (add_mono (outer_price hz) he) ?_
    have half (x : Rat) : x/2 + x/2 = x := by grind
    rw [← Rat.mul_add, decay_succ, half]
    exact Rat.le_refl

private theorem sum_nonneg (zs : List Rat) (hz : ∀ z ∈ zs, 0 ≤ z) : 0 ≤ zs.sum := by
  induction zs with
  | nil => exact Rat.le_refl
  | cons z zs ih =>
    rw [List.sum_cons]
    exact Rat.add_nonneg (hz z List.mem_cons_self) (ih (fun u hu => hz u (.tail _ hu)))

private theorem pow_super {x y : Rat} (hx : 0 ≤ x) (hy : 0 ≤ y)
    {q : Nat} (hq : 0 < q) : x^q + y^q ≤ (x+y)^q := by
  cases q with
  | zero => omega
  | succ k =>
    clear hq
    induction k with
    | zero => rw [Rat.pow_one, Rat.pow_one, Rat.pow_one]; exact Rat.le_refl
    | succ k ih =>
      rw [Rat.pow_succ x (k+1), Rat.pow_succ y (k+1), Rat.pow_succ _ (k+1)]
      refine Rat.le_trans ?_ (Rat.mul_le_mul_of_nonneg_right ih (Rat.add_nonneg hx hy))
      have h₁ := Rat.mul_nonneg (Rat.pow_nonneg (n := k+1) hx) hy
      have h₂ := Rat.mul_nonneg (Rat.pow_nonneg (n := k+1) hy) hx
      grind

/-- Combining exterior contributions before taking the rank power absorbs
all scales into a single per-dimension price. -/
theorem sum_powers {q : Nat} (hq : 0 < q) (zs : List Rat) (hz : ∀ z ∈ zs, 0 ≤ z) :
    (zs.map fun z => z^q).sum ≤ zs.sum^q := by
  induction zs with
  | nil =>
    simp only [List.map_nil, List.sum_nil]
    exact Rat.pow_nonneg Rat.le_refl
  | cons z zs ih =>
    obtain ⟨h, ht⟩ := List.forall_mem_cons.mp hz
    rw [List.map_cons, List.sum_cons, List.sum_cons]
    exact Rat.le_trans (add_mono Rat.le_refl (ih ht)) (pow_super h (sum_nonneg zs ht) hq)

/-! ## Combining the central piece with the tail -/

/-- Uniform coefficient in the bound on the transfer price. -/
def coefficient (G F : Nat) : Nat := 256*G + F + 256*G*F

private theorem combine (D F : Nat) (x : Rat) (hx : 0 ≤ x) (hu : x ≤ 1) :
    (1 + (D : Rat)*x) * (1 + (F : Rat)*x) ≤ 1 + ((D+F+D*F : Nat) : Rat) * x := by
  simp only [Rat.natCast_add, Rat.natCast_mul]
  have hprod := Rat.mul_nonneg (Rat.natCast_nonneg (a := D)) (Rat.natCast_nonneg (a := F))
  have h := Rat.mul_le_mul_of_nonneg_left hu (Rat.mul_nonneg hprod hx)
  grind

/-- A per-dimension price at level `j`. -/
def scalePrice (G F j : Nat) : Price :=
  ⟨1 + (coefficient G F : Rat) * decay j, by
    have := Rat.mul_nonneg (Rat.natCast_nonneg (a := coefficient G F)) (decay_nonneg j)
    grind⟩

/-- Numerical estimates on one transfer. -/
structure Scales (G F j : Nat) where
  positive : 0 < j
  central : Rat
  central_nonneg : 0 ≤ central
  growth : central^(32^(j-1)) ≤ ((G * 2^j * (j+1) * 32^j : Nat) : Rat)
  terms : List Rat
  tail : Outer F j 1 terms

/-- The initial ratio in §2.3 with one central contribution and one term
per exterior scale. -/
def Scales.ratio {G F j : Nat} (s : Scales G F j) (q : Nat) : Rat :=
  s.central^q * (1 + (s.terms.map fun z => z^q).sum)

/-- No loss proportional to the number of scales is needed. -/
theorem Scales.ratio_le {G F j q : Nat} (s : Scales G F j) (hq : 0 < q) :
    s.ratio q ≤ (scalePrice G F j).val^q := by
  obtain ⟨hz, hs⟩ := outer_sum (b := 0) s.tail
  rw [show decay 0 = 1 by rfl, Rat.mul_one] at hs
  have h₁ : 1 + (s.terms.map fun z => z^q).sum ≤ (1 + s.terms.sum)^q := by
    have ho : 1^q = (1 : Rat) := by
      clear hq
      induction q with
      | zero => rfl
      | succ q ih => rw [Rat.pow_succ, Rat.mul_one]; exact ih
    have h₂ := sum_powers hq (1 :: s.terms) (List.forall_mem_cons.mpr ⟨by decide, hz⟩)
    rwa [List.map_cons, List.sum_cons, List.sum_cons, ho] at h₂
  unfold ratio
  refine Rat.le_trans (Rat.mul_le_mul_of_nonneg_left h₁ (Rat.pow_nonneg s.central_nonneg)) ?_
  rw [← mul_pow]
  have h₀ := Rat.add_nonneg (by decide : (0 : Rat) ≤ 1) (sum_nonneg _ hz)
  apply pow_mono (Rat.mul_nonneg s.central_nonneg h₀)
  have ha := central_price s.positive s.growth
  have hp := mul_mono ha (Rat.add_le_add_left.mpr hs) (Rat.le_trans s.central_nonneg ha) h₀
  exact Rat.le_trans hp (combine (256*G) F (decay j) (decay_nonneg j)
    (decay_mono (Nat.zero_le j)))

/-- Construct the flag in increasing order of level. -/
def prices (G F : Nat) : Nat → Nat → List Price
  | _, 0 => []
  | j, h+1 => scalePrice G F j :: prices G F (j+1) h

theorem prices_length (G F j h : Nat) : (prices G F j h).length = h := by
  induction h generalizing j with
  | zero => rfl
  | succ h ih => simp [prices, ih]

theorem prices_geometric (G F j h : Nat) :
    Geometric (coefficient G F) (decay j) (prices G F j h) := by
  induction h generalizing j with
  | zero => exact True.intro
  | succ h ih =>
    refine ⟨Rat.le_refl, ?_⟩
    have ht := ih (j+1)
    rwa [decay_succ] at ht

/-! ## Tree bound from the scale calculation -/

/-- A tree generated from the numerical branch and transfer estimates.
The transfer constructor uses the full finite scale sum. -/
inductive ScaleTree (B : Price) (G F : Nat) : Nat → Flag → Tree → Prop where
  | leaf {k fs Q} : 1 ≤ Q → ScaleTree B G F k fs (.node Q [])
  | branch {k d fs Q cs} : 1 ≤ Q → 0 < d →
      (cs.map Tree.weight).sum ≤ B.val^d * Q →
      (∀ t ∈ cs, ScaleTree B G F k fs t) →
      ScaleTree B G F (k+d) fs (.node Q cs)
  | transfer {k q j fs fs' Q cs} (s : Scales G F j) : 1 ≤ Q → 0 < q →
      Transfer q (scalePrice G F j) fs fs' →
      (cs.map Tree.weight).sum ≤ s.ratio q * Q →
      (∀ t ∈ cs, ScaleTree B G F k fs' t) →
      ScaleTree B G F k fs (.node Q cs)

variable {B : Price} {G F n h : Nat} {t : Tree}

theorem ScaleTree.local_estimate {fs : Flag} (ht : ScaleTree B G F n fs t) :
    Local B n fs t := by
  induction ht with
  | leaf hQ => exact .leaf hQ
  | branch hQ hd hs _ ih => exact .step hQ (.branch hd) hs ih
  | transfer s hQ hq ht hs _ ih =>
    have hp := Rat.mul_le_mul_of_nonneg_right (s.ratio_le hq) (nonneg hQ)
    exact .step hQ (.transfer hq ht) (Rat.le_trans hs hp) ih

/-- Height-independent exponential base from the rational scale bounds.
Both the tree node count and the sum of node weights are controlled. -/
theorem scale_tree_bound (ht : ScaleTree B G F n (root n (prices G F 1 h)) t)
    (hQ : t.weight ≤ 3) :
    t.depth ≤ (h+1)*n ∧ (t.nodes : Rat) ≤ t.total ∧
      t.total ≤ (((h+1)*n+1 : Nat) : Rat) * 3 * (B.val * 3^(coefficient G F))^n := by
  have hl := ht.local_estimate
  have hd := depth_bound hl
  have hg := prices_geometric G F 1 h
  rw [decay, Rat.pow_one] at hg
  have hb := single_exponential hl hQ hg
  rw [prices_length] at hd hb
  exact ⟨hd, hl.nodes_le, hb⟩

end IP.NestedCost
