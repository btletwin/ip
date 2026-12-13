import IPGeometry.GaussianTree

/-!
# Work and size of finite Gaussian fiber trees

Each node stores its local section mass and an integer count of local
work. Its report, including the total mass and number of nodes, is
computed from the tree. The geometric checks in `Valid` are scale-wise.
The cost model enters separately in `Priced`.
-/

namespace IPGeometry.GaussianExecution

open Real IPGeometry.GaussianTree IPGeometry.Scales

/-- Hold the analytic constants fixed as dimension and scale count vary. -/
def atSize (p : Parameters) (n J : ℕ) : Parameters := { p with n, J }

/-- A branch with no retained children is allowed. A terminal solver call
has depth zero, and each recursive step adds one to the maximum depth. -/
inductive Tree where
  | leaf (phi : ℝ) (localWork : ℕ)
  | node (phi : ℝ) (localWork : ℕ) (children : List Tree)

namespace Tree

def children : Tree → List Tree
  | .leaf _ _ => []
  | .node _ _ cs => cs

noncomputable def report : Tree → Report
  | .leaf φ _ => Report.leaf φ
  | .node φ _ cs => Report.node φ (Report.forest (cs.map report))

def work : Tree → ℕ
  | .leaf _ w => w
  | .node _ w cs => w + (cs.map work).sum

theorem single_report (φ : ℝ) (w : ℕ) (t : Tree) :
    (node φ w [t]).report = Report.node φ t.report := by
  have he : Report.merge t.report Report.zero = t.report := by
    simp [Report.merge, Report.zero]
  rw [report]
  exact congrArg (Report.node φ) he

end Tree

variable {p : Parameters}

/-- The local mass changes and scale-by-scale determinant inequalities.
Every retained child is checked. Stretch and exposure have a single child,
and a branch can produce any finite list of children. -/
inductive Valid : State p → Tree → Prop where
  | stop {s : State p} {φ : ℝ} {w : ℕ} (nonempty : 1 ≤ φ) :
      Valid s (.leaf φ w)
  | stretch {s u : State p} {φ : ℝ} {w i : ℕ} {t : Tree}
      (nonempty : 1 ≤ φ) (scale : i < p.J)
      (hidden : s.hidden = u.hidden) (free : s.free = u.free)
      (mono : ∀ j < p.J, s.profile j ≤ u.profile j)
      (gain : s.profile i + step p.c p.J ≤ u.profile i)
      (price : log (t.report.phi / φ) ≤ p.C₂ * step p.c p.J * delta (i+1))
      (child : Valid u t) : Valid s (.node φ w [t])
  | expose {s u : State p} {φ : ℝ} {w d : ℕ} {t : Tree}
      (nonempty : 1 ≤ φ) (rank : 0 < d)
      (hidden : s.hidden = u.hidden + d) (free : s.free = u.free)
      (loss : ∀ j < p.J, s.profile j - u.profile j ≤ d * log (2*p.C₁*b p.R (j+1)))
      (price : t.report.phi ≤ p.B^d * φ)
      (child : Valid u t) : Valid s (.node φ w [t])
  | branch {s u : State p} {φ : ℝ} {w d : ℕ} {cs : List Tree}
      (nonempty : 1 ≤ φ) (rank : 0 < d)
      (hidden : s.hidden = u.hidden) (free : s.free = u.free + d)
      (same : ∀ j < p.J, s.profile j = u.profile j)
      (price : (Report.forest (cs.map Tree.report)).phi ≤ p.B^d * φ)
      (children : ∀ t ∈ cs, Valid u t) : Valid s (.node φ w cs)

/-- Each local operation count is bounded by the rate times its own mass. -/
inductive Priced (rate : ℝ) : Tree → Prop where
  | leaf {φ : ℝ} {w : ℕ} : (w : ℝ) ≤ rate * φ → Priced rate (.leaf φ w)
  | node {φ : ℝ} {w : ℕ} {cs} : (w : ℝ) ≤ rate * φ →
      (∀ t ∈ cs, Priced rate t) → Priced rate (.node φ w cs)

variable {t : Tree} {rate : ℝ}

theorem Valid.toRecurrence {s : State p} (h : Valid s t) : Recurrence s t.report := by
  induction h with
  | stop hφ => rw [Tree.report]; exact .stop hφ
  | stretch hφ scale hidden free mono gain price _ ih =>
    rw [Tree.single_report]
    exact .stretch hφ scale hidden free (State.A_gain scale mono gain) price ih
  | expose hφ rank hidden free loss price _ ih =>
    rw [Tree.single_report]
    exact .expose hφ rank hidden free (State.A_loss loss) price ih
  | branch hφ rank hidden free same price _ ih =>
    rw [Tree.report]
    refine .branch hφ rank hidden free ?_ price ?_
    · exact Finset.sum_congr rfl fun i hi => congrArg (delta (i+1) * ·)
        (same i (Finset.mem_range.mp hi))
    · intro r hr
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hr
      exact ih u hu

private theorem forest_work (cs : List Tree)
    (h : ∀ t ∈ cs, (t.work : ℝ) ≤ rate * t.report.total) :
    ((cs.map Tree.work).sum : ℕ) ≤ rate * (Report.forest (cs.map Tree.report)).total := by
  induction cs with
  | nil => simp [Report.forest, Report.zero]
  | cons v vs ih =>
    obtain ⟨hv, hvs⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    change _ ≤ rate * (v.report.total + (Report.forest (vs.map Tree.report)).total)
    rw [mul_add]
    exact add_le_add hv (ih hvs)

theorem Priced.work_le (h : Priced rate t) : (t.work : ℝ) ≤ rate * t.report.total := by
  induction h with
  | leaf hφ => simpa [Tree.work, Tree.report, Report.leaf] using hφ
  | node hφ _ ih =>
    simp only [Tree.work, Tree.report, Report.node, Nat.cast_add, mul_add]
    exact add_le_add hφ (forest_work _ ih)

/-! ## Fixed exponential coefficient and polynomial degree -/

private theorem dyadic (m : ℕ) : m ≤ 2^(m.log2+1) := by
  rcases Nat.eq_zero_or_pos m with h|h
  · rw [h]; exact Nat.zero_le _
  · exact Nat.le_of_lt ((Nat.log2_lt h.ne').mp (Nat.lt_succ_self _))

/-- A binary exponent for the maximum level mass, independent of n and J. -/
noncomputable def baseExponent (p : Parameters) : ℕ := ⌈exp p.constant⌉₊.log2 + 1

private noncomputable def depthCoeff (p : Parameters) : ℕ :=
  6 + 4 * tickCost p.C₁ p.R p.c * 3^8

/-- Absorb the fixed coefficient of the degree-nine depth bound using
the fact that the input size parameter is at least two. -/
noncomputable def basePoly (p : Parameters) : ℕ := (depthCoeff p).log2 + 1 + 9

theorem level_bound (p : Parameters) (n J : ℕ) :
    (atSize p n J).maxLevel ≤ 2 * (2 : ℝ)^(baseExponent p*n) := by
  have he : exp p.constant ≤ (2 : ℝ)^baseExponent p := by
    refine (Nat.le_ceil _).trans ?_
    unfold baseExponent
    exact_mod_cast dyadic ⌈exp p.constant⌉₊
  change 2 * exp (p.constant * (n : ℝ)) ≤ _
  rw [mul_comm p.constant, exp_nat_mul, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (exp_pos _).le he n) (by norm_num)

private theorem overhead (p : Parameters) {n L J : ℕ} (k : ℕ)
    (hn : n ≤ L) (hJ : J ≤ L+4) :
    ((atSize p n J).maxDepth+1)*2 ≤ (L+k+2)^basePoly p := by
  let m := L+k+2
  let c := tickCost p.C₁ p.R p.c
  have hm : 2 ≤ m := by unfold m; omega
  have hn' : n ≤ m := by unfold m; omega
  have hJ' : J+1 ≤ 3*m := by unfold m; omega
  have hpow : m ≤ m^9 := by
    simpa using Nat.pow_le_pow_right (n := m) (by omega) (show 1 ≤ 9 by decide)
  have hc : depthCoeff p ≤ m^((depthCoeff p).log2+1) :=
    (dyadic _).trans (Nat.pow_le_pow_left hm _)
  change (2*n + 2*n*(c*(J+1)^8)+1)*2 ≤ m^basePoly p
  calc
    _ ≤ (2*m + 2*m*(c*(3*m)^8)+1)*2 := by gcongr
    _ = (4*m+2) + 4*c*3^8*m^9 := by ring
    _ ≤ 6*m^9 + 4*c*3^8*m^9 := Nat.add_le_add_right (by omega) _
    _ = depthCoeff p * m^9 := by rw [depthCoeff, add_mul]
    _ ≤ m^((depthCoeff p).log2+1) * m^9 := Nat.mul_le_mul_right _ hc
    _ = m^basePoly p := by rw [basePoly, ← pow_add]

/-- Combine the depth bound with the uniform bound on the mass at
a level. The optional extra input length k can be set to zero. -/
theorem mass_bound {n L J : ℕ} (k : ℕ) {s : State (atSize p n J)}
    (hn : n ≤ L) (hJ : J ≤ L+4) (h : Valid s t) (root : t.report.phi ≤ 2) :
    t.report.total ≤ ((2^(baseExponent p*n) * (L+k+2)^(basePoly p) : ℕ) : ℝ) := by
  have hb := (tree_bound h.toRecurrence root).2.2.2
  have hc : ((((atSize p n J).maxDepth : ℝ)+1)*2) ≤ ((L+k+2 : ℕ) : ℝ)^basePoly p := by
    exact_mod_cast overhead p k hn hJ
  refine hb.trans ?_
  refine (mul_le_mul_of_nonneg_left (level_bound p n J) (by positivity)).trans ?_
  rw [← mul_assoc, mul_comm, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_le_mul_of_nonneg_left hc (by positivity)

theorem size_bound {n L J : ℕ} (k : ℕ) {s : State (atSize p n J)}
    (hn : n ≤ L) (hJ : J ≤ L+4) (h : Valid s t) (root : t.report.phi ≤ 2) :
    t.report.depth ≤ (atSize p n J).maxDepth ∧
    t.report.nodes ≤ 2^(baseExponent p*n) * (L+k+2)^(basePoly p) := by
  have hg := tree_bound h.toRecurrence root
  refine ⟨hg.1, ?_⟩
  exact_mod_cast hg.2.2.1.trans (mass_bound k hn hJ h root)

private theorem work_bound {n m a b u v : ℕ}
    (hm : t.report.total ≤ ((2^(u*n) * m^v : ℕ) : ℝ))
    (hw : Priced ((2 : ℝ)^(a*n) * (m : ℝ)^b) t) :
    t.work ≤ 2^((u+a)*n) * m^(v+b) := by
  have hr : 0 ≤ (2 : ℝ)^(a*n) * (m : ℝ)^b := by positivity
  have hh := hw.work_le.trans (mul_le_mul_of_nonneg_left hm hr)
  calc
    t.work ≤ (2^(a*n) * m^b) * (2^(u*n) * m^v) := by exact_mod_cast hh
    _ = 2^((u+a)*n) * m^(v+b) := by
      rw [add_mul u, pow_add, pow_add _ v]
      ring

/-- Total work with a fixed exponential coefficient and polynomial
degree. The local geometric and computational checks are independent
obligations on the execution tree of a solver. -/
theorem execution_bound {n L k a b J : ℕ} {s : State (atSize p n J)}
    (hn : n ≤ L) (hJ : J ≤ L+4) (h : Valid s t) (root : t.report.phi ≤ 2)
    (hw : Priced ((2 : ℝ)^(a*n) * ((L+k+2 : ℕ) : ℝ)^b) t) :
    t.report.depth ≤ (atSize p n J).maxDepth ∧
    t.report.nodes ≤ 2^(baseExponent p*n) * (L+k+2)^(basePoly p) ∧
    t.work ≤ 2^((baseExponent p+a)*n) * (L+k+2)^(basePoly p+b) := by
  obtain ⟨hd, hn'⟩ := size_bound k hn hJ h root
  refine ⟨hd, hn', ?_⟩
  exact work_bound (mass_bound k hn hJ h root) hw

end IPGeometry.GaussianExecution
