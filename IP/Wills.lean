import IP.Basic

/-!
For an interval of length `width` at metric scale `t = 1/q`, the Wills
weight is `1 + t * width` and its logarithmic derivative is
`t * width / (1 + t * width)`. We use these closed forms from Section 1
of the Gaussian fiber draft. The results below concern the interval model
and products of intervals. No integral or sampling oracle is needed.
-/

namespace IP.Gaussian

/-- Numerator of the interval weight with denominator `q`. -/
def mass (q width : Nat) : Nat := q + width

def normalized (q width : Nat) : Rat := (mass q width : Rat) / q

def slope (q width : Nat) : Rat := (width : Rat) / mass q width

theorem normalized_eq {q : Nat} (hq : 0 < q) (width : Nat) :
    normalized q width = 1 + (width : Rat) / q := by
  have := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hq))
  simp only [normalized, mass, Rat.natCast_add, Rat.div_def]
  grind

/-- The exact change in weight at any positive inverse scale `d`.
For `q = 2*d` the multiplicative price is precisely `1 + slope q width`. -/
theorem price {q d : Nat} (hq : 0 < q) (hd : 0 < d) (width : Nat) :
    normalized d width =
      normalized q width * (1 + ((q : Rat) / d - 1) * slope q width) := by
  have h₁ := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hq))
  have h₂ := Rat.inv_mul_cancel _ (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))
  have h₃ := Rat.inv_mul_cancel _ (Rat.ne_of_gt
    (Rat.natCast_pos.mpr (show 0 < q + width by omega)))
  simp only [normalized, mass, slope, Rat.div_def, Rat.natCast_add] at *
  grind

theorem doubling_price {d : Nat} (hd : 0 < d) (width : Nat) :
    normalized d width = normalized (2*d) width * (1 + slope (2*d) width) := by
  have e : (((2*d : Nat) : Rat) / d) = (2 : Rat) := by
    rw [Rat.natCast_mul, Rat.mul_div_cancel (Rat.ne_of_gt (Rat.natCast_pos.mpr hd))]
    rfl
  have hp := price (show 0 < 2*d by omega) hd width
  rw [e, show (2 : Rat) - 1 = 1 by grind, Rat.one_mul] at hp
  exact hp

private theorem threshold {q k : Nat} (hq : 0 < q) (hk : 0 < k) (width : Nat) :
    1 / (k : Rat) < slope q width ↔ q + width < width * k := by
  have hm := Rat.natCast_pos.mpr (show 0 < q + width by omega)
  rw [slope, mass, Rat.lt_div_iff' hm, Rat.div_def, Rat.one_mul, ← Rat.div_def,
    Rat.div_lt_iff (Rat.natCast_pos.mpr hk), ← Rat.natCast_mul, Rat.natCast_lt_natCast]

theorem slope_le_half_iff {q : Nat} (hq : 0 < q) (width : Nat) :
    slope q width ≤ 1 / 2 ↔ width ≤ q := by
  change slope q width ≤ 1 / ((2 : Nat) : Rat) ↔ width ≤ q
  rw [← Rat.not_lt, threshold hq (show 0 < 2 by decide)]
  omega

/-- Batch dyadic stretches, rounding the final inverse scale down.
The target inverse scale is at least the width, capped at the initial
inverse scale and with a lower limit of one for point fibers. -/
def stretch (q width : Nat) : Nat := q / 2 ^ (q / max 1 width).log2

private theorem stretch_idle {q width : Nat} (h : q < max 1 width) :
    stretch q width = q := by
  simp [stretch, Nat.div_eq_of_lt h, Nat.log2_zero]

private theorem stretch_lower {q width : Nat} (h : max 1 width ≤ q) :
    max 1 width ≤ stretch q width := by
  have hm : 0 < max 1 width := by omega
  have hs := Nat.log2_self_le (Nat.ne_of_gt (Nat.div_pos h hm))
  unfold stretch
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), Nat.mul_comm]
  exact (Nat.le_div_iff_mul_le hm).mp hs

theorem stretch_bounds (q width : Nat) (hq : 0 < q) :
    1 ≤ stretch q width ∧ stretch q width ≤ q := by
  refine ⟨?_, Nat.div_le_self _ _⟩
  rcases Nat.lt_or_ge q (max 1 width) with h | h
  · rw [stretch_idle h]
    exact hq
  · exact Nat.le_trans (by omega : 1 ≤ max 1 width) (stretch_lower h)

/-- An actual change starts at a small logarithmic derivative. -/
theorem stretch_active {q width : Nat} (hq : 0 < q) (h : stretch q width < q) :
    slope q width ≤ 1 / 2 := by
  rw [slope_le_half_iff hq]
  rcases Nat.lt_or_ge q (max 1 width) with h' | h'
  · rw [stretch_idle h'] at h
    omega
  · omega

private theorem stretch_upper (q width : Nat) : stretch q width < 2 * max 1 width := by
  have hm : 0 < max 1 width := by omega
  rcases Nat.lt_or_ge q (max 1 width) with h | h
  · rw [stretch_idle h]
    omega
  · have hlog := (Nat.log2_lt (Nat.ne_of_gt (Nat.div_pos h hm))).mp
      (Nat.lt_succ_self _)
    rw [Nat.div_lt_iff_lt_mul hm, Nat.pow_succ] at hlog
    unfold stretch
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    grind

/-- On nondegenerate intervals the dyadic rule is exactly the test
that the logarithmic derivative is at most one third. -/
theorem stretch_iff {q width : Nat} (hq : 0 < q) (hw : 0 < width) :
    stretch q width < q ↔ slope q width ≤ 1 / 3 := by
  change stretch q width < q ↔ slope q width ≤ 1 / ((3 : Nat) : Rat)
  rw [← Rat.not_lt, threshold hq (show 0 < 3 by decide)]
  constructor
  · intro h h'
    have hd : q / max 1 width < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
    have he : (q / max 1 width).log2 = 0 := by
      rcases Nat.eq_zero_or_pos (q / max 1 width) with h₀ | h₁
      · rw [h₀, Nat.log2_zero]
      · exact Nat.eq_zero_of_le_zero
          (Nat.le_of_lt_succ ((Nat.log2_lt (Nat.ne_of_gt h₁)).mpr hd))
    simp [stretch, he] at h
  · have := stretch_upper q width
    omega

/-- Every nondegenerate fiber finishes with logarithmic derivative above 1/3. -/
theorem stretch_terminal {q width : Nat} (hq : 0 < q) (hw : 0 < width) :
    1 / 3 < slope (stretch q width) width := by
  change 1 / ((3 : Nat) : Rat) < slope (stretch q width) width
  rw [threshold (stretch_bounds q width hq).1 (show 0 < 3 by decide)]
  have := stretch_upper q width
  omega

/-- The entire batch costs at most a factor of two in the interval weight. -/
theorem stretch_cost {q : Nat} (hq : 0 < q) (width : Nat) :
    normalized (stretch q width) width ≤ 2 * normalized q width := by
  have hs : 0 < stretch q width := (stretch_bounds q width hq).1
  have hfrac (a b c d : Rat) : a * (b / c) * d = (a * b * d) / c := by
    simp only [Rat.div_def]
    grind
  rw [normalized, normalized, ← Rat.not_lt, Rat.lt_div_iff (Rat.natCast_pos.mpr hs),
    hfrac, Rat.div_lt_iff (Rat.natCast_pos.mpr hq), Rat.not_lt]
  change (mass (stretch q width) width : Rat) * q ≤
    ((2 : Nat) : Rat) * mass q width * stretch q width
  rw [← Rat.natCast_mul, ← Rat.natCast_mul, ← Rat.natCast_mul, Rat.natCast_le_natCast]
  unfold mass
  rcases Nat.lt_or_ge q (max 1 width) with h | h
  · rw [stretch_idle h]
    grind
  · have hw : width ≤ stretch q width := Nat.le_trans (by omega) (stretch_lower h)
    have := Nat.mul_le_mul_right q hw
    grind

/-- A positive integer inverse scale even in dimension zero. -/
def rootScale (n B : Nat) : Nat := 10 * n * (B + 1) + 1

def massProduct (q : Nat) : List Nat → Nat
  | [] => 1
  | w :: ws => mass q w * massProduct q ws

private theorem massProduct_pos {q : Nat} (hq : 0 < q) (ws : List Nat) :
    0 < massProduct q ws := by
  induction ws with
  | nil => exact Nat.zero_lt_one
  | cons w _ ih => exact Nat.mul_pos (Nat.add_pos_left hq w) ih

/-- In a box, multiplying the weight by the sum of the scaled widths
dominates the entire excess over one. Denominators are cleared. -/
private theorem massProduct_excess (q : Nat) (ws : List Nat) :
    massProduct q ws * q ≤ q ^ (ws.length + 1) + massProduct q ws * ws.sum := by
  induction ws with
  | nil => simp [massProduct]
  | cons w ws ih =>
    have := Nat.mul_le_mul_right q ih
    simp only [massProduct, mass, List.length_cons, List.sum_cons]
    rw [Nat.pow_succ q (ws.length + 1)]
    grind

private theorem width_sum (ws : List Nat) (B : Nat) (hw : ∀ w ∈ ws, w ≤ 2*B) :
    ws.sum ≤ ws.length * (2*B) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    have h₁ := hw w List.mem_cons_self
    have h₂ := ih (fun x hx => hw x (List.mem_cons_of_mem _ hx))
    rw [List.sum_cons, List.length_cons, Nat.succ_mul]
    omega

/-- With widths bounded by `2B`, the root box has normalized weight below two. -/
theorem root_bound (widths : List Nat) (B : Nat) (hw : ∀ w ∈ widths, w ≤ 2 * B) :
    massProduct (rootScale widths.length B) widths <
      2 * (rootScale widths.length B)^widths.length := by
  let q := rootScale widths.length B
  have hq : 0 < q := Nat.zero_lt_succ _
  have hs : 2 * widths.sum < q := by
    have := width_sum widths B hw
    unfold q rootScale
    grind
  have h₁ := massProduct_excess q widths
  rw [Nat.pow_succ] at h₁
  have h₂ := Nat.mul_lt_mul_of_pos_left hs (massProduct_pos hq widths)
  apply (Nat.mul_lt_mul_right hq).mp
  change massProduct q widths * q < 2 * q^widths.length * q
  grind

end IP.Gaussian
