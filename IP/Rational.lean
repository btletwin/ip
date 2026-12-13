import IP.Basic

/-!
Exact rational inputs. Each inequality and the objective are multiplied by
their own positive least common denominator. This preserves the original
integer coordinates of solutions and improving directions.
-/

namespace IP.Rational

abbrev Coeff (n : Nat) := Fin n → Rat

structure Row (n : Nat) where
  a : Coeff n
  b : Rat

abbrev System (n : Nat) := List (Row n)

variable {n : Nat}

def value (c : Coeff n) (x : Point n) : Rat :=
  ((List.finRange n).map fun i => c i * (x i : Rat)).sum

def Feasible (p : System n) (x : Point n) : Prop :=
  ∀ r ∈ p, value r.a x ≤ r.b

def Ray (p : System n) (d : Point n) : Prop :=
  ∀ r ∈ p, value r.a d ≤ 0

def common : List Rat → Nat
  | [] => 1
  | q :: qs => Nat.lcm q.den (common qs)

theorem common_pos (qs : List Rat) : 0 < common qs := by
  induction qs with
  | nil => exact Nat.zero_lt_one
  | cons q _ ih => exact Nat.lcm_pos q.den_pos ih

private theorem den_dvd {q : Rat} {qs : List Rat} (h : q ∈ qs) :
    q.den ∣ common qs := by
  induction qs with
  | nil => contradiction
  | cons r rs ih =>
    rcases List.mem_cons.mp h with rfl | hm
    · exact Nat.dvd_lcm_left _ _
    · exact Nat.dvd_trans (ih hm) (Nat.dvd_lcm_right _ _)

def factor (c : Coeff n) (b : Rat) : Nat :=
  common (b :: (List.finRange n).map c)

theorem factor_pos (c : Coeff n) (b : Rat) : 0 < (factor c b : Rat) :=
  Rat.natCast_pos.mpr (common_pos _)

private def scale (k : Nat) (q : Rat) : Int :=
  (k / q.den : Nat) * q.num

private theorem cast_scale {q : Rat} {k : Nat} (h : q.den ∣ k) :
    (scale k q : Rat) = (k : Rat) * q := by
  have hq : (q.den : Rat) * q = q.num := by
    rw [Rat.mul_comm]
    have hd : (q.num : Rat) / q.den = q := by rw [← Rat.mkRat_eq_div, Rat.mkRat_self]
    have hmul := Rat.div_mul_cancel (a := (q.num : Rat)) (b := (q.den : Rat))
      (fun h0 => q.den_nz (Rat.natCast_eq_zero_iff.mp h0))
    rw [hd] at hmul
    exact hmul
  unfold scale
  rw [Rat.intCast_mul, Rat.intCast_natCast, ← hq, ← Rat.mul_assoc,
    ← Rat.natCast_mul, Nat.div_mul_cancel h]

private def scaled (c : Coeff n) (b : Rat) : Point n :=
  let k := factor c b
  fun i => scale k (c i)

private theorem cast_dot (c : Coeff n) (b : Rat) (x : Point n) :
    (dot (scaled c b) x : Rat) = (factor c b : Rat) * value c x := by
  have hc (i : Fin n) : (scaled c b i : Rat) = (factor c b : Rat) * c i := by
    apply cast_scale
    apply den_dvd
    apply List.mem_cons_of_mem
    apply List.mem_map.mpr
    refine ⟨i, ?_, rfl⟩
    apply List.mem_iff_getElem.mpr
    exact ⟨i.val, by simp, by simp⟩
  unfold dot value
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, Rat.intCast_add, Rat.intCast_mul,
      hc, ih, Rat.mul_add, Rat.mul_assoc]

def clearRow (r : Row n) : IP.Row n :=
  ⟨scaled r.a r.b, scale (factor r.a r.b) r.b⟩

def clear (p : System n) : IP.System n := p.map clearRow

def objective (c : Coeff n) : Point n := scaled c 0

private theorem cancel {a b k : Rat} (hk : 0 < k) : k * a ≤ k * b ↔ a ≤ b :=
  ⟨fun h => Rat.le_of_mul_le_mul_left h hk,
   fun h => Rat.mul_le_mul_of_nonneg_left h (Rat.le_of_lt hk)⟩

private theorem clearRow_iff (r : Row n) (x : Point n) :
    dot (clearRow r).a x ≤ (clearRow r).b ↔ value r.a x ≤ r.b := by
  have hb : r.b.den ∣ factor r.a r.b := den_dvd List.mem_cons_self
  unfold clearRow
  rw [← Rat.intCast_le_intCast, cast_dot, cast_scale hb, cancel (factor_pos _ _)]

@[simp] theorem feasible_iff {p : System n} {x : Point n} :
    IP.Feasible (clear p) x ↔ Feasible p x := by
  simp [IP.Feasible, Feasible, clear, clearRow_iff]

private theorem clearRay_iff (r : Row n) (d : Point n) :
    dot (clearRow r).a d ≤ 0 ↔ value r.a d ≤ 0 := by
  unfold clearRow
  rw [← Rat.intCast_nonpos, cast_dot, ← Rat.not_lt, Rat.mul_pos_iff_of_pos_left
    (factor_pos _ _), Rat.not_lt]

@[simp] theorem ray_iff {p : System n} {d : Point n} :
    IP.Ray (clear p) d ↔ Ray p d := by
  simp [IP.Ray, Ray, clear, clearRay_iff]

theorem objective_value (c : Coeff n) (x : Point n) :
    (dot (objective c) x : Rat) = (factor c 0 : Rat) * value c x := cast_dot _ _ _

@[simp] theorem order_iff {c : Coeff n} {x y : Point n} :
    dot (objective c) x ≤ dot (objective c) y ↔ value c x ≤ value c y := by
  rw [← Rat.intCast_le_intCast, objective_value, objective_value, cancel (factor_pos _ _)]

@[simp] theorem positive_iff {c : Coeff n} {d : Point n} :
    0 < dot (objective c) d ↔ 0 < value c d := by
  rw [← Rat.intCast_pos, objective_value, Rat.mul_pos_iff_of_pos_left (factor_pos _ _)]

theorem unbounded_iff {p : System n} {c : Coeff n} :
    (∀ t : Int, ∃ x, IP.Feasible (clear p) x ∧ t < dot (objective c) x) ↔
    (∀ t : Rat, ∃ x, Feasible p x ∧ t < value c x) := by
  constructor
  · intro h t
    obtain ⟨x, hx, ht⟩ := h ((factor c 0 : Rat) * t).floor
    rw [Rat.floor_lt_iff, objective_value, Rat.mul_lt_mul_left (factor_pos _ _)] at ht
    exact ⟨x, feasible_iff.mp hx, ht⟩
  · intro h t
    obtain ⟨x, hx, ht⟩ := h ((t : Rat) / (factor c 0 : Rat))
    rw [Rat.div_lt_iff' (factor_pos _ _), ← objective_value, Rat.intCast_lt_intCast] at ht
    exact ⟨x, feasible_iff.mpr hx, ht⟩

end IP.Rational
