import IPGeometry.Scales

/-!
# Gaussian fiber tree with real section masses

This is the numerical argument of §§5.3–5.4 of the long draft. The local
data consist of a section mass Φ and one real determinant potential per
scale. The global discount, bound on the number of stretches, and total
mass bound are proved here. The recurrence itself does not produce lattice
blocks or prove the geometric estimates needed for those local data.
-/

noncomputable section

namespace IPGeometry.GaussianTree

open Real Finset IPGeometry.Scales

/-- B is the base of the local exposure and branch estimates. C₁ is the
lattice search constant, C₂ the coefficient in the log-growth estimate,
and c the scalar in the stretch 1+c δ_J. -/
structure Parameters where
  n : ℕ
  J : ℕ
  B : ℝ
  C₁ : ℝ
  C₂ : ℝ
  c : ℝ
  base : 1 ≤ B
  search : 1 ≤ C₁
  slope : 0 ≤ C₂
  small : 0 < c
  small' : c ≤ 1

namespace Parameters

variable (p : Parameters)

def R := ratio p.C₁
def M := coefficient p.C₁ p.R
def unit := tickCost p.C₁ p.R p.c * (p.J+1)^8
def maxDepth := 2*p.n + 2*p.n*p.unit
def constant := 2 * (log p.B + p.C₂ * p.M)
def maxLevel := 2 * exp (p.constant * p.n)

theorem R_le : 128 ≤ p.R := (ratio_spec p.C₁).1

theorem M_nonneg : 0 ≤ p.M := coefficient_nonneg p.search p.R_le

theorem scale_bound (d : ℕ) :
    ∑ i ∈ range p.J, delta (i+1) * (d * log (2*p.C₁*b p.R (i+1))) ≤ d * p.M :=
  rank_charge p.search p.R_le d p.J

end Parameters

/-- Profile index i is scale i+1. The pointwise inequalities encode the
local determinant bounds in (5.1), prior to summation. -/
structure State (p : Parameters) where
  hidden : ℕ
  free : ℕ
  profile : ℕ → ℝ
  nested : hidden ≤ free
  ambient : free ≤ p.n
  nonneg : ∀ i < p.J, 0 ≤ profile i
  bound : ∀ i < p.J, profile i ≤ p.n * log (2*p.C₁*b p.R (i+1))

variable {p : Parameters}

namespace State

def A (s : State p) := ∑ i ∈ range p.J, delta (i+1) * s.profile i

theorem A_nonneg (s : State p) : 0 ≤ s.A :=
  Finset.sum_nonneg fun i hi => mul_nonneg (delta_pos _).le (s.nonneg i (mem_range.mp hi))

theorem A_le (s : State p) : s.A ≤ p.n * p.M :=
  le_trans (Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (s.bound i (mem_range.mp hi)) (delta_pos _).le) (p.scale_bound _)

variable {s u : State p}

/-- One scale gains at least s in the draft's notation. Other scales
are nondecreasing under dual contraction. -/
theorem A_gain {i : ℕ} (hi : i < p.J)
    (mono : ∀ j < p.J, s.profile j ≤ u.profile j)
    (gain : s.profile i + step p.c p.J ≤ u.profile i) :
    s.A + step p.c p.J * delta (i+1) ≤ u.A := by
  have h := Finset.single_le_sum
    (f := fun j => delta (j+1) * (u.profile j - s.profile j))
    (fun j hj => mul_nonneg (delta_pos _).le (sub_nonneg.mpr (mono j (mem_range.mp hj))))
    (mem_range.mpr hi)
  have hg := mul_le_mul_of_nonneg_left
    (show step p.c p.J ≤ u.profile i - s.profile i by linarith) (delta_pos (i+1)).le
  simp only [mul_sub, Finset.sum_sub_distrib] at h hg
  unfold A
  linarith

/-- Projecting away d dimensions costs at most d times the uniform
coefficient of the schedule. -/
theorem A_loss {d : ℕ} (loss : ∀ i < p.J,
    s.profile i - u.profile i ≤ d * log (2*p.C₁*b p.R (i+1))) :
    s.A ≤ u.A + d * p.M := by
  have h : ∑ i ∈ range p.J, delta (i+1) * (s.profile i - u.profile i) ≤ d * p.M :=
    le_trans (Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
      (loss i (mem_range.mp hi)) (delta_pos _).le) (p.scale_bound d)
  simp only [mul_sub, Finset.sum_sub_distrib] at h
  unfold A
  linarith

def progress (s : State p) := ticks p.c p.J s.A

theorem progress_bound (s : State p) : s.progress ≤ p.n * p.unit := by
  unfold progress Parameters.unit
  rw [← Nat.mul_assoc]
  exact ticks_bound p.small _ _ s.A_le

/-- The hidden coordinates can each lose one unit of ticks on exposure. -/
def fuel (s : State p) :=
  s.free + s.hidden + s.hidden*p.unit + (p.n*p.unit - s.progress)

theorem fuel_bound (s : State p) : s.fuel ≤ p.maxDepth := by
  have := s.ambient
  have := s.nested
  have := Nat.mul_le_mul_right p.unit (s.nested.trans s.ambient)
  unfold fuel Parameters.maxDepth
  rw [Nat.mul_assoc]
  omega

/-- A rescaling of the logarithmic discount in §5.4 that uses separate
charges for fixed and exposed coordinates. -/
def exponent (s : State p) :=
  ((s.free : ℝ) + s.hidden) * log p.B +
  p.C₂ * (((p.n : ℝ) + s.hidden) * p.M - s.A)

def credit (s : State p) (φ : ℝ) := φ * exp s.exponent

theorem exponent_nonneg (s : State p) : 0 ≤ s.exponent := by
  have h : s.A ≤ ((p.n : ℝ) + s.hidden) * p.M := by
    rw [add_mul]
    exact s.A_le.trans (le_add_of_nonneg_right (mul_nonneg (by positivity) p.M_nonneg))
  exact add_nonneg (mul_nonneg (by positivity) (log_nonneg p.base))
    (mul_nonneg p.slope (sub_nonneg.mpr h))

theorem pays (s : State p) {φ : ℝ} (hφ : 0 ≤ φ) : φ ≤ s.credit φ :=
  le_mul_of_one_le_right hφ (Real.one_le_exp_iff.mpr s.exponent_nonneg)

theorem exponent_bound (s : State p) : s.exponent ≤ p.constant * p.n := by
  have hf : (s.free : ℝ) ≤ p.n := by exact_mod_cast s.ambient
  have hh : (s.hidden : ℝ) ≤ p.n := by exact_mod_cast s.nested.trans s.ambient
  have h₁ := mul_le_mul_of_nonneg_right (add_le_add hf hh) (log_nonneg p.base)
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (add_le_add_right hh (p.n : ℝ)) p.M_nonneg) p.slope
  have h₃ := mul_nonneg p.slope s.A_nonneg
  unfold exponent Parameters.constant
  linarith

theorem credit_bound (s : State p) {φ : ℝ} (root : φ ≤ 2) : s.credit φ ≤ p.maxLevel :=
  mul_le_mul root (exp_le_exp.mpr s.exponent_bound) (exp_pos _).le (by norm_num)

theorem stretch_credit {i : ℕ} {φ ψ : ℝ} (hφ : 1 ≤ φ) (hψ : 1 ≤ ψ)
    (hidden : s.hidden = u.hidden) (free : s.free = u.free)
    (gain : s.A + step p.c p.J * delta (i+1) ≤ u.A)
    (price : log (ψ/φ) ≤ p.C₂ * step p.c p.J * delta (i+1)) :
    u.credit ψ ≤ s.credit φ := by
  have hφ' : 0 < φ := by linarith
  have hψ' : 0 < ψ := by linarith
  unfold credit
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hψ'.ne' (exp_pos _).ne', Real.log_mul hφ'.ne' (exp_pos _).ne',
    Real.log_exp, Real.log_exp]
  rw [Real.log_div hψ'.ne' hφ'.ne'] at price
  unfold exponent
  rw [hidden, free]
  linarith [mul_le_mul_of_nonneg_left gain p.slope]

theorem move_credit {φ ψ : ℝ} {e f : ℕ} (hφ : 1 ≤ φ)
    (hidden : s.hidden = u.hidden + e) (free : s.free = u.free + f)
    (loss : s.A ≤ u.A + e * p.M) (price : ψ ≤ p.B^(e+f) * φ) :
    u.credit ψ ≤ s.credit φ := by
  have he : ((e+f : ℕ) : ℝ) * log p.B + u.exponent ≤ s.exponent := by
    unfold exponent
    rw [hidden, free]
    push_cast
    linarith [mul_le_mul_of_nonneg_left loss p.slope]
  have hp : 0 < p.B := lt_of_lt_of_le zero_lt_one p.base
  calc
    u.credit ψ ≤ (p.B^(e+f) * φ) * exp u.exponent :=
      mul_le_mul_of_nonneg_right price (exp_pos _).le
    _ = φ * exp (((e+f : ℕ) : ℝ) * log p.B + u.exponent) := by
      rw [exp_add, ← log_pow, exp_log (by positivity)]
      ring
    _ ≤ s.credit φ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr he) (by linarith)

theorem stretch_fuel {i : ℕ} (hi : i < p.J)
    (hidden : s.hidden = u.hidden) (free : s.free = u.free)
    (gain : s.A + step p.c p.J * delta (i+1) ≤ u.A) : u.fuel < s.fuel := by
  have ht : s.progress < u.progress :=
    ticks_gain p.small p.small' hi s.A_nonneg gain
  have := u.progress_bound
  unfold fuel
  rw [hidden, free]
  omega

theorem move_fuel {e f : ℕ} (rank : 0 < e+f)
    (hidden : s.hidden = u.hidden + e) (free : s.free = u.free + f)
    (loss : s.A ≤ u.A + e * p.M) : u.fuel < s.fuel := by
  have ht : s.progress ≤ u.progress + e * p.unit := by
    unfold progress Parameters.unit
    rw [← Nat.mul_assoc]
    exact ticks_loss p.small e p.J u.A_nonneg loss
  have := u.progress_bound
  unfold fuel
  rw [hidden, free, Nat.add_mul]
  omega

end State

/-- A report records root mass, height in edges, number of retained
nodes, total mass and the mass at each depth. -/
structure Report where
  phi : ℝ
  depth : ℕ
  nodes : ℕ
  total : ℝ
  level : ℕ → ℝ

namespace Report

def zero : Report := ⟨0, 0, 0, 0, fun _ => 0⟩

def merge (r s : Report) : Report :=
  ⟨r.phi + s.phi, max r.depth s.depth, r.nodes + s.nodes, r.total + s.total,
   fun i => r.level i + s.level i⟩

def forest (rs : List Report) : Report := rs.foldr merge zero

def node (φ : ℝ) (r : Report) : Report :=
  ⟨φ, r.depth+1, r.nodes+1, φ+r.total, fun
    | 0 => φ
    | i+1 => r.level i⟩

def leaf (φ : ℝ) : Report :=
  ⟨φ, 0, 1, φ, fun
    | 0 => φ
    | _+1 => 0⟩

end Report

open Report

/-- Local changes in Φ and A. A branch may have any finite arity and
shares the unchanged hidden data across its children. -/
inductive Recurrence : State p → Report → Prop where
  | stop {s : State p} {φ : ℝ} (nonempty : 1 ≤ φ) : Recurrence s (leaf φ)
  | stretch {s u : State p} {φ : ℝ} {i : ℕ} {r : Report}
      (nonempty : 1 ≤ φ) (scale : i < p.J)
      (hidden : s.hidden = u.hidden) (free : s.free = u.free)
      (gain : s.A + step p.c p.J * delta (i+1) ≤ u.A)
      (price : log (r.phi / φ) ≤ p.C₂ * step p.c p.J * delta (i+1))
      (child : Recurrence u r) : Recurrence s (node φ r)
  | expose {s u : State p} {φ : ℝ} {d : ℕ} {r : Report}
      (nonempty : 1 ≤ φ) (rank : 0 < d)
      (hidden : s.hidden = u.hidden+d) (free : s.free = u.free)
      (loss : s.A ≤ u.A + d*p.M) (price : r.phi ≤ p.B^d * φ)
      (child : Recurrence u r) : Recurrence s (node φ r)
  | branch {s u : State p} {φ : ℝ} {d : ℕ} {rs : List Report}
      (nonempty : 1 ≤ φ) (rank : 0 < d)
      (hidden : s.hidden = u.hidden) (free : s.free = u.free+d) (same : s.A = u.A)
      (price : (forest rs).phi ≤ p.B^d * φ)
      (children : ∀ r ∈ rs, Recurrence u r) : Recurrence s (node φ (forest rs))

theorem Recurrence.one_le {s : State p} {r : Report} (h : Recurrence s r) : 1 ≤ r.phi := by
  cases h <;> simp only [leaf, node] <;> assumption

private structure Good (s : State p) (r : Report) : Prop where
  depth : r.depth ≤ s.fuel
  count : (r.nodes : ℝ) ≤ r.total
  level : ∀ i, r.level i ≤ s.credit r.phi
  work : r.total ≤ ((s.fuel : ℝ)+1) * s.credit r.phi

private theorem Good.leaf_case (s : State p) {φ : ℝ} (hφ : 1 ≤ φ) :
    Good s (leaf φ) := by
  have h := s.pays (φ := φ) (by linarith)
  have h' : 0 ≤ s.credit φ := by linarith
  refine ⟨Nat.zero_le _, by simpa [leaf] using hφ, ?_, ?_⟩
  · intro i
    cases i
    · exact h
    · exact h'
  · exact h.trans (le_mul_of_one_le_left h' (by simp))

private theorem Good.node_case {s u : State p} {φ : ℝ} {r : Report}
    (child : Good u r) (hφ : 1 ≤ φ) (progress : u.fuel < s.fuel)
    (paid : u.credit r.phi ≤ s.credit φ) : Good s (node φ r) := by
  have h := s.pays (φ := φ) (by linarith)
  have h' : 0 ≤ s.credit φ := by linarith
  refine ⟨Nat.le_trans (Nat.succ_le_succ child.depth) progress, ?_, ?_, ?_⟩
  · simp only [node, Nat.cast_add, Nat.cast_one]
    linarith [child.count]
  · intro i
    cases i with
    | zero => exact h
    | succ i => exact (child.level i).trans paid
  · have h₁ : (u.fuel : ℝ) + 1 ≤ s.fuel := by exact_mod_cast progress
    have hw := child.work.trans (mul_le_mul_of_nonneg_left paid (by positivity))
    have hw' := hw.trans (mul_le_mul_of_nonneg_right h₁ h')
    simp only [node]
    linarith

private theorem Good.forest_case {s : State p} {rs : List Report}
    (h : ∀ r ∈ rs, Good s r) : Good s (forest rs) := by
  induction rs with
  | nil =>
    constructor <;> simp [forest, Report.zero, State.credit]
  | cons r rs ih =>
    have h₁ := h r List.mem_cons_self
    have h₂ := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have add : s.credit (r.phi + (forest rs).phi) =
        s.credit r.phi + s.credit (forest rs).phi := add_mul _ _ _
    change Good s (merge r (forest rs))
    refine ⟨Nat.max_le.mpr ⟨h₁.depth, h₂.depth⟩, ?_, ?_, ?_⟩
    · simp only [merge, Nat.cast_add]
      exact add_le_add h₁.count h₂.count
    · intro i
      simp only [merge, add]
      exact add_le_add (h₁.level i) (h₂.level i)
    · simp only [merge, add, mul_add]
      exact add_le_add h₁.work h₂.work

private theorem account {s : State p} {r : Report} (h : Recurrence s r) : Good s r := by
  induction h with
  | stop hφ => exact Good.leaf_case _ hφ
  | stretch hφ scale hidden free gain price child ih =>
    exact Good.node_case ih hφ (State.stretch_fuel scale hidden free gain)
      (State.stretch_credit hφ child.one_le hidden free gain price)
  | expose hφ rank hidden free loss price _ ih =>
    exact Good.node_case ih hφ (State.move_fuel (f := 0) rank hidden free loss)
      (State.move_credit (f := 0) hφ hidden free loss price)
  | branch hφ rank hidden free same price _ ih =>
    apply Good.node_case (Good.forest_case ih) hφ
    · apply State.move_fuel (e := 0) _ hidden free
      · simp [same]
      · simpa using rank
    · apply State.move_credit (e := 0) hφ hidden free
      · simp [same]
      · simpa using price

/-- Height at most 2n + 2n·⌈2M/c⌉·(J+1)^8. Each level costs at most
2 exp(2(log B + C₂ M)n), with the same exponential factor for all J. -/
theorem tree_bound {s : State p} {r : Report} (h : Recurrence s r) (root : r.phi ≤ 2) :
    r.depth ≤ p.maxDepth ∧
    (∀ i, r.level i ≤ p.maxLevel) ∧
    (r.nodes : ℝ) ≤ r.total ∧
    r.total ≤ ((p.maxDepth : ℝ)+1) * p.maxLevel := by
  have g := account h
  have hc := s.credit_bound root
  refine ⟨g.depth.trans s.fuel_bound, fun i => (g.level i).trans hc,
    g.count, g.work.trans ?_⟩
  have hs : (s.fuel : ℝ) ≤ p.maxDepth := by exact_mod_cast s.fuel_bound
  exact (mul_le_mul_of_nonneg_left hc (by positivity)).trans
    (mul_le_mul_of_nonneg_right (add_le_add_right hs 1) (by unfold Parameters.maxLevel; positivity))

/-- The low-slope test and a quadratic remainder imply the stretch price.
The coefficient C₂ can be fixed at 2+Kc for a uniform error constant K. -/
theorem Recurrence.of_derivative {s u : State p} {φ m K : ℝ} {i : ℕ} {r : Report}
    (nonempty : 1 ≤ φ) (scale : i < p.J)
    (hidden : s.hidden = u.hidden) (free : s.free = u.free)
    (mono : ∀ j < p.J, s.profile j ≤ u.profile j)
    (gain : s.profile i + step p.c p.J ≤ u.profile i)
    (slope : m ≤ 2 * delta (i+1)) (hK : 0 ≤ K) (size : 2 + K*p.c ≤ p.C₂)
    (error : |log (r.phi / φ) - step p.c p.J * m| ≤ K * (step p.c p.J)^2)
    (child : Recurrence u r) : Recurrence s (node φ r) := by
  apply Recurrence.stretch nonempty scale hidden free (State.A_gain scale mono gain) _ child
  have hs : 0 ≤ step p.c p.J :=
    (mul_nonneg (div_nonneg p.small.le (by norm_num)) (delta_pos _).le).trans
      (step_bounds p.small p.small' p.J).1
  have h₁ := (abs_le.mp error).2
  have h₂ := mul_le_mul_of_nonneg_left slope hs
  have h₃ := quadratic_cost p.small p.small' (Nat.succ_le_of_lt scale) hK
  have h₄ := mul_le_mul_of_nonneg_right size (mul_nonneg hs (delta_pos (i+1)).le)
  linarith only [h₁, h₂, h₃, h₄]

/-- The numerical occupancy allowance B^d Φ is uniformly bounded, even
after adding these allowances across all nodes at the same depth. -/
theorem enumeration_bound {s : State p} {r : Report} (h : Recurrence s r)
    (root : r.phi ≤ 2) (i : ℕ) {d : ℕ} (hd : d ≤ p.n) :
    p.B^d * r.level i ≤ 2 * exp ((log p.B + p.constant) * p.n) := by
  have h₁ := (tree_bound h root).2.1 i
  have hp : 0 < p.B := lt_of_lt_of_le zero_lt_one p.base
  calc
    _ ≤ p.B^d * p.maxLevel := mul_le_mul_of_nonneg_left h₁ (by positivity)
    _ ≤ p.B^p.n * p.maxLevel := mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ p.base hd) (by unfold Parameters.maxLevel; positivity)
    _ = _ := by
      unfold Parameters.maxLevel
      rw [add_mul, exp_add, mul_comm (log p.B), ← log_pow, exp_log (by positivity)]
      ring

end IPGeometry.GaussianTree
