import IP.Basic

/-!
A constructive finite search bound for signed, potentially unbounded systems.

Along the segment from zero to an integral feasible point, simultaneously round
coordinates and nonnegative slacks down. A repeated vector of row values gives
an integral recession direction that can be subtracted without leaving the
system. Large coordinates strictly shrink. This replaces the polyhedral
small-witness argument in §6.1 of the longer integer programming manuscript.
-/

namespace IP

variable {n : Nat}

/-- Sum of the absolute values of the coordinates. -/
def size (x : Point n) : Nat :=
  ((List.finRange n).map fun i => (x i).natAbs).sum

namespace Box

/-- The two sides of the interval containing the rounded row values. -/
def lower (r : Row n) : Nat :=
  (-r.b).toNat + ((List.finRange n).map fun i => (r.a i).toNat).sum

def upper (r : Row n) : Nat :=
  r.b.toNat + ((List.finRange n).map fun i => (-(r.a i)).toNat).sum

/-- Number of possible labels for a row, bounded using its coefficients. -/
def radix (r : Row n) : Nat := lower r + upper r + 1

theorem radix_eq (r : Row n) : radix r = r.b.natAbs + size r.a + 1 := by
  unfold radix lower upper size
  induction List.finRange n with
  | nil => simp only [List.map_nil, List.sum_nil]; omega
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons]
    omega

/-- The number of label vectors available to the rounding argument. -/
def capacity : System n → Nat
  | [] => 1
  | r :: p => radix r * capacity p

theorem capacity_pos (p : System n) : 0 < capacity p := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons r _ ih => exact Nat.mul_pos (Nat.succ_pos _) ih

end Box

/-- The product of the row radices minus one. An empty system has radius zero. -/
def bound (p : System n) : Nat := Box.capacity p - 1

namespace Box

private theorem injective_length (f : Nat → Nat) (xs ys : List Nat) (hd : xs.Nodup)
    (hm : ∀ x ∈ xs, f x ∈ ys)
    (hi : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    obtain ⟨hn, hd⟩ := List.nodup_cons.mp hd
    have ha := hm a List.mem_cons_self
    have hm' : ∀ x ∈ xs, f x ∈ ys.erase (f a) := by
      intro x hx
      have ne : f x ≠ f a := by
        intro he
        have ex := hi x (.tail _ hx) a List.mem_cons_self he
        exact hn (ex ▸ hx)
      exact (List.mem_erase_of_ne ne).mpr (hm x (.tail _ hx))
    have h := ih _ hd hm' (fun x hx y hy => hi x (.tail _ hx) y (.tail _ hy))
    have hpos := List.length_pos_of_mem ha
    rw [List.length_erase_of_mem ha] at h
    rw [List.length_cons]
    omega

private theorem collision (B : Nat) (f : Nat → Nat) (hb : ∀ t ≤ B, f t < B) :
    ∃ t u : Nat, t < u ∧ u ≤ B ∧ f t = f u := by
  suffices ∃ t ∈ List.range (B + 1), ∃ u ∈ List.range (B + 1), t < u ∧ f t = f u by
    obtain ⟨t, _, u, hu, htu, he⟩ := this
    exact ⟨t, u, htu, Nat.le_of_lt_succ (List.mem_range.mp hu), he⟩
  apply Decidable.byContradiction
  intro h
  have hm : ∀ x ∈ List.range (B + 1), f x ∈ List.range B := by
    simp only [List.mem_range]
    exact fun x hx => hb x (by omega)
  have hi : ∀ x ∈ List.range (B + 1), ∀ y ∈ List.range (B + 1), f x = f y → x = y := by
    simp only [List.mem_range]
    intro x hx y hy he
    have hxy : ¬ x < y := fun hlt =>
      h ⟨x, List.mem_range.mpr hx, y, List.mem_range.mpr hy, hlt, he⟩
    have hyx : ¬ y < x := fun hlt =>
      h ⟨y, List.mem_range.mpr hy, x, List.mem_range.mpr hx, hlt, he.symm⟩
    omega
  have hlen := injective_length f _ _ List.nodup_range hm hi
  simp only [List.length_range] at hlen
  omega

/-- Encode a vector of row labels by mixed radix. -/
private def code (f : Row n → Nat) : System n → Nat
  | [] => 0
  | r :: p => f r + radix r * code f p

private theorem code_lt (f : Row n → Nat) (hf : ∀ r, f r < radix r) (p : System n) :
    code f p < capacity p := by
  induction p with
  | nil => exact Nat.zero_lt_one
  | cons r p ih =>
    have h := Nat.mul_le_mul_left (radix r) (Nat.succ_le_of_lt ih)
    rw [Nat.mul_succ] at h
    simp only [code, capacity]
    have := hf r
    omega

private theorem code_eq {f g : Row n → Nat} (hf : ∀ r, f r < radix r)
    (hg : ∀ r, g r < radix r) (p : System n) (he : code f p = code g p) :
    ∀ r ∈ p, f r = g r := by
  induction p with
  | nil => simp
  | cons r p ih =>
    simp only [code] at he
    have hr := congrArg (· % radix r) he
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hf r),
      Nat.mod_eq_of_lt (hg r)] at hr
    rw [hr] at he
    have hp := ih (Nat.mul_left_cancel (Nat.succ_pos _) (Nat.add_left_cancel he))
    intro s hs
    rcases List.mem_cons.mp hs with h | h
    · exact h ▸ hr
    · exact hp s h

/-- Bounds on a product with a fractional-part numerator in [0,B]. -/
private theorem signed_mul (a y B : Int) (hy : 0 ≤ y) (hB : y ≤ B) :
    -(B * ((-a).toNat : Int)) ≤ a * y ∧ a * y ≤ B * (a.toNat : Int) := by
  have aux (c : Int) : c * y ≤ B * (c.toNat : Int) := by
    have h := Int.mul_le_mul_of_nonneg_right (show c ≤ (c.toNat : Int) by omega) hy
    have h' := Int.mul_le_mul_of_nonneg_left hB (Int.natCast_nonneg c.toNat)
    rw [Int.mul_comm B]
    exact Int.le_trans h h'
  have h := aux (-a)
  rw [Int.neg_mul] at h
  exact ⟨by omega, aux a⟩

private theorem signed_dot (a z : Point n) (B : Int)
    (hz : ∀ i, 0 ≤ z i ∧ z i ≤ B) :
    -(B * (((List.finRange n).map fun i => (-(a i)).toNat).sum : Int)) ≤ dot a z ∧
    dot a z ≤ B * (((List.finRange n).map fun i => (a i).toNat).sum : Int) := by
  unfold dot
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    have h := signed_mul (a i) (z i) B (hz i).1 (hz i).2
    simp only [List.map_cons, List.sum_cons, Int.natCast_add, Int.mul_add]
    omega

private def rounded (x : Point n) (B t : Int) : Point n := fun i => t * x i / B

private def residual (x : Point n) (B t : Int) : Point n := fun i => t * x i % B

private def value (x : Point n) (B t : Int) (r : Row n) : Int :=
  (t * r.b - dot r.a (residual x B t)) / B

private theorem value_range (x : Point n) (r : Row n) {B t : Int}
    (hb : 0 < B) (ht : 0 ≤ t) (htb : t ≤ B) :
    -(lower r : Int) ≤ value x B t r ∧ value x B t r ≤ (upper r : Int) := by
  have hd := signed_dot r.a (residual x B t) B (by
    intro i
    exact ⟨Int.emod_nonneg _ (by omega), Int.le_of_lt (Int.emod_lt_of_pos _ hb)⟩)
  have hc := signed_mul r.b t B ht htb
  rw [Int.mul_comm r.b] at hc
  have hlo : B * -(lower r : Int) ≤ t * r.b - dot r.a (residual x B t) := by
    rw [Int.mul_neg, lower, Int.natCast_add, Int.mul_add]
    omega
  have hhi : t * r.b - dot r.a (residual x B t) ≤ B * (upper r : Int) := by
    rw [upper, Int.natCast_add, Int.mul_add]
    omega
  have hl := Int.ediv_le_ediv hb hlo
  have hu := Int.ediv_le_ediv hb hhi
  rw [Int.mul_ediv_cancel_left _ (by omega)] at hl hu
  exact ⟨hl, hu⟩

/-- A rounded row value equals the row evaluated on the rounded coordinates
plus the rounded slack. -/
private theorem value_eq (x : Point n) (r : Row n) {B : Int} (hb : 0 < B) (t : Int) :
    value x B t r = dot r.a (rounded x B t) + t * (r.b - dot r.a x) / B := by
  have hres : residual x B t =
      fun i => t * x i - B * rounded x B t i := by
    funext i
    unfold residual rounded
    have := Int.emod_add_mul_ediv (t * x i) B
    omega
  unfold value
  rw [hres, dot_sub, dot_smul, dot_smul]
  have he : t * r.b - (t * dot r.a x - B * dot r.a (rounded x B t)) =
      t * (r.b - dot r.a x) + B * dot r.a (rounded x B t) := by
    rw [Int.mul_sub]
    omega
  rw [he, Int.add_mul_ediv_left _ _ (by omega), Int.add_comm]

private def label (x : Point n) (B t : Int) (r : Row n) : Nat :=
  (value x B t r + lower r).toNat

private theorem repeated_value (p : System n) (x : Point n) :
    ∃ t u : Int, 0 ≤ t ∧ t < u ∧ u ≤ (capacity p : Int) ∧
      ∀ r ∈ p, value x (capacity p) t r = value x (capacity p) u r := by
  have hb : 0 < (capacity p : Int) := by have := capacity_pos p; omega
  have hl (t : Nat) (ht : t ≤ capacity p) (r : Row n) :
      label x (capacity p) t r < radix r := by
    have := value_range x r hb (Int.natCast_nonneg t) (Int.ofNat_le.mpr ht)
    unfold label radix
    omega
  obtain ⟨t, u, htu, hu, he⟩ := collision (capacity p)
    (fun i => code (label x (capacity p) i) p)
    (fun i hi => code_lt _ (hl i hi) p)
  have ht : t ≤ capacity p := by omega
  refine ⟨t, u, by omega, by omega, by omega, ?_⟩
  intro r hr
  have hh := code_eq (hl t ht) (hl u hu) p he r hr
  have h1 := value_range x r hb (Int.natCast_nonneg t) (Int.ofNat_le.mpr ht)
  have h2 := value_range x r hb (Int.natCast_nonneg u) (Int.ofNat_le.mpr hu)
  unfold label at hh
  omega

/-- Slack increments are nonnegative and at most the original slack. -/
private theorem increment {B t u a : Int}
    (hb : 0 < B) (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ B) (ha : 0 ≤ a) :
    0 ≤ u * a / B - t * a / B ∧ u * a / B - t * a / B ≤ a := by
  have h1 := Int.ediv_nonneg (Int.mul_nonneg ht ha) (Int.le_of_lt hb)
  have h2 := Int.ediv_le_ediv hb
    (Int.mul_le_mul_of_nonneg_right (Int.le_of_lt htu) ha)
  have h3 := Int.ediv_le_ediv hb (Int.mul_le_mul_of_nonneg_right hu ha)
  rw [Int.mul_ediv_cancel_left _ (by omega)] at h3
  omega

/-- Subtracting an increment moves a coordinate toward zero. It moves by
at least one unit for every coordinate of magnitude at least B. -/
private theorem shrink {B t u : Int} (x : Int)
    (hb : 0 < B) (ht : 0 ≤ t) (htu : t < u) (hu : u ≤ B) :
    (x - (u * x / B - t * x / B)).natAbs ≤ x.natAbs ∧
      ((x.natAbs : Int) ≥ B →
       (x - (u * x / B - t * x / B)).natAbs < x.natAbs) := by
  have hstep : t + 1 ≤ u := by omega
  rcases Int.le_total 0 x with hx | hx
  · obtain ⟨h1, h2⟩ := increment hb ht htu hu hx
    refine ⟨by omega, ?_⟩
    intro hh
    have hm := Int.mul_le_mul_of_nonneg_right hstep hx
    rw [Int.add_mul, Int.one_mul] at hm
    have hh' := Int.ediv_le_ediv hb
      (show t * x + B * 1 ≤ u * x by rw [Int.mul_one]; omega)
    rw [Int.add_mul_ediv_left _ _ (by omega)] at hh'
    omega
  · have h1 := Int.ediv_le_ediv hb (Int.mul_le_mul_of_nonpos_right ht hx)
    rw [Int.zero_mul, Int.zero_ediv] at h1
    have h2 := Int.ediv_le_ediv hb
      (Int.mul_le_mul_of_nonpos_right (Int.le_of_lt htu) hx)
    have h3 := Int.ediv_le_ediv hb (Int.mul_le_mul_of_nonpos_right hu hx)
    rw [Int.mul_ediv_cancel_left _ (by omega)] at h3
    refine ⟨by omega, ?_⟩
    intro hh
    have hm := Int.mul_le_mul_of_nonpos_right hstep hx
    rw [Int.add_mul, Int.one_mul] at hm
    have hh' := Int.ediv_le_ediv hb
      (show u * x + B * 1 ≤ t * x by rw [Int.mul_one]; omega)
    rw [Int.add_mul_ediv_left _ _ (by omega)] at hh'
    omega

end Box

private theorem size_lt {x y : Point n} (hle : ∀ i, (y i).natAbs ≤ (x i).natAbs)
    (hstrict : ∃ i, (y i).natAbs < (x i).natAbs) : size y < size x := by
  have aux (l : List (Fin n)) :
      (l.map fun i => (y i).natAbs).sum ≤ (l.map fun i => (x i).natAbs).sum ∧
      ((∃ i ∈ l, (y i).natAbs < (x i).natAbs) →
       (l.map fun i => (y i).natAbs).sum < (l.map fun i => (x i).natAbs).sum) := by
    induction l with
    | nil => simp
    | cons i l ih =>
      simp only [List.map_cons, List.sum_cons]
      refine ⟨Nat.add_le_add (hle i) ih.1, ?_⟩
      rintro ⟨j, hj, hj'⟩
      rcases List.mem_cons.mp hj with rfl | h
      · exact Nat.add_lt_add_of_lt_of_le hj' ih.1
      · exact Nat.add_lt_add_of_le_of_lt (hle i) (ih.2 ⟨j, h, hj'⟩)
  obtain ⟨i, hi⟩ := hstrict
  exact (aux (List.finRange n)).2 ⟨i, by simp [List.finRange, List.mem_ofFn], hi⟩

open Box in
/-- A feasible point outside the search box decomposes into a strictly
smaller feasible point and an integral direction of recession. -/
theorem reduce {p : System n} {x : Point n} (h : Feasible p x)
    (hx : ¬ InBox (bound p) x) :
    ∃ d : Point n, Ray p d ∧ Feasible p (fun i => x i - d i) ∧
      size (fun i => x i - d i) < size x := by
  have hb : 0 < (capacity p : Int) := by have := capacity_pos p; omega
  obtain ⟨t, u, ht, htu, hu, he⟩ := repeated_value p x
  let d : Point n := fun i => rounded x (capacity p) u i - rounded x (capacity p) t i
  have hd (r : Row n) (hr : r ∈ p) :
      dot r.a d ≤ 0 ∧ dot r.a (fun i => x i - d i) ≤ r.b := by
    simp only [d, dot_sub]
    have hv := he r hr
    rw [value_eq x r hb t, value_eq x r hb u] at hv
    have hs := increment hb ht htu hu (Int.sub_nonneg.mpr (h r hr))
    omega
  refine ⟨d, fun r hr => (hd r hr).1, fun r hr => (hd r hr).2, ?_⟩
  apply size_lt (fun i => (shrink (x i) hb ht htu hu).1)
  apply Decidable.byContradiction
  intro hn
  apply hx
  intro i
  have hi : ¬ (x i - d i).natAbs < (x i).natAbs := fun hit => hn ⟨i, hit⟩
  have hi' := (shrink (x i) hb ht htu hu).2
  unfold bound
  unfold d rounded at hi
  omega

end IP
