import IPGeometry.Nested

/-!
# Work and size of finite nested projection trees

Each node stores a section profile and an integer count of work done there.
The predicates `Valid` and `Priced` are separate. The first checks the
local geometric inequalities used by (2.3)–(2.4) and the section lower
bounds. The second checks the local work estimate at each node. The counts
of nodes, lengths of paths and total work are conclusions of the analysis.
-/

namespace IPGeometry.NestedExecution

open IPGeometry.Nested
open IP.NestedCost (Flag rank prices coefficient)

/-- A finite recursion tree with local work in the chosen cost model. -/
inductive Tree where
  | node (profile : Sections) (localWork : ℕ) (children : List Tree)

namespace Tree

def profile : Tree → Sections
  | .node U _ _ => U

def nodes : Tree → ℕ
  | .node _ _ cs => 1 + (cs.map nodes).sum

def work : Tree → ℕ
  | .node _ w cs => w + (cs.map work).sum

noncomputable def mass (s : Finset ℕ) : Tree → ℝ
  | .node U _ cs => Q s U + (cs.map (mass s)).sum

end Tree

/-- Length, in edges, of any path starting at the root. -/
inductive Path : Tree → ℕ → Prop where
  | here (t : Tree) : Path t 0
  | down {U w cs t d} : t ∈ cs → Path t d → Path (.node U w cs) (d+1)

/-- Local geometric conditions. Section bounds on every occupied level
are at least one. A nonterminal step is either a block branch or a
transfer with an explicit list of central and exterior pieces. -/
inductive Valid (p : Params) (s : Finset ℕ) : ℕ → Flag → Tree → Prop where
  | leaf {k fs U w} : (∀ i ∈ s, 1 ≤ U.val i) → Valid p s k fs (.node U w [])
  | node {k fs k' fs' U w cs} : (∀ i ∈ s, 1 ≤ U.val i) →
      Step p s k fs k' fs' U (cs.map Tree.profile) →
      (∀ t ∈ cs, Valid p s k' fs' t) → Valid p s k fs (.node U w cs)

/-- The computational obligation concerns the work at each node alone. -/
inductive Priced (s : Finset ℕ) (rate : ℝ) : Tree → Prop where
  | node {U} {w : ℕ} {cs} : (w : ℝ) ≤ rate * Q s U →
      (∀ t ∈ cs, Priced s rate t) → Priced s rate (.node U w cs)

variable {s : Finset ℕ} {p : Params} {k : ℕ} {fs : Flag} {t : Tree}

theorem Valid.toRun (h : Valid p s k fs t) : Run p s k fs t.profile (t.mass s) := by
  induction h with
  | leaf => simpa [Tree.mass, Tree.profile] using (Run.leaf (p := p) (s := s)
      (k := _) (fs := _) (U := _))
  | @node k fs k' fs' U w cs _ hs _ ih =>
    let kids := cs.map (fun u => (u.profile, u.mass s))
    have hm : Step p s k fs k' fs' U (kids.map Prod.fst) := by
      simpa [kids, List.map_map, Function.comp_def] using hs
    have hk : ∀ x ∈ kids, Run p s k' fs' x.1 x.2 := by
      intro x hx
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
      exact ih u hu
    simpa [Tree.mass, Tree.profile, kids, List.map_map, Function.comp_def] using
      Run.node kids hm hk

theorem Valid.path_le (h : Valid p s k fs t) : ∀ d, Path t d → d ≤ rank k fs := by
  induction h with
  | leaf =>
    intro d hd
    cases hd with
    | here => exact Nat.zero_le _
    | down hx _ => cases hx
  | node _ hs _ ih =>
    intro d hd
    cases hd with
    | here => exact Nat.zero_le _
    | down hx hpath =>
      obtain ⟨_, hm, _⟩ := hs.price
      exact (Nat.succ_le_succ (ih _ hx _ hpath)).trans hm.decrease

private theorem sum_le {rate : ℝ} {f : Tree → ℕ} (cs : List Tree)
    (h : ∀ t ∈ cs, (f t : ℝ) ≤ rate * t.mass s) :
    ((cs.map f).sum : ℕ) ≤ rate * (cs.map (Tree.mass s)).sum := by
  induction cs with
  | nil => simp
  | cons u us ih =>
    obtain ⟨hu, hus⟩ := List.forall_mem_cons.mp h
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, mul_add]
    exact add_le_add hu (ih hus)

theorem Valid.nodes_le (h : Valid p s k fs t) : (t.nodes : ℝ) ≤ t.mass s := by
  induction h with
  | leaf hu => simpa [Tree.nodes, Tree.mass] using Q_ge_one hu
  | @node k fs k' fs' U w cs hu _ _ ih =>
    have hc := sum_le (s := s) (rate := 1) (f := Tree.nodes) cs (by simpa using ih)
    rw [one_mul] at hc
    simp only [Tree.nodes, Tree.mass, Nat.cast_add, Nat.cast_one]
    exact add_le_add (Q_ge_one hu) hc

theorem Priced.work_le {rate : ℝ} (h : Priced s rate t) :
    (t.work : ℝ) ≤ rate * t.mass s := by
  induction h with
  | node hw _ ih =>
    simp only [Tree.work, Tree.mass, Nat.cast_add, mul_add]
    exact add_le_add hw (sum_le _ ih)

/-- This dimension-independent integer dominates the base-2 logarithm
of the combined branch and transfer factor. -/
def baseExponent (p : Params) : ℕ :=
  (⌈p.B.val⌉₊).log2 + 1 + 2 * coefficient p.G p.F

theorem base_le (p : Params) :
    (p.B.val : ℝ) * 3^(coefficient p.G p.F) ≤ (2 : ℝ)^baseExponent p := by
  have hc : (1 : ℚ) ≤ ↑⌈p.B.val⌉₊ := p.B.ge.trans (Nat.le_ceil _)
  have hn : 1 ≤ ⌈p.B.val⌉₊ := by exact_mod_cast hc
  have hb : (p.B.val : ℝ) ≤ ↑⌈p.B.val⌉₊ := by exact_mod_cast Nat.le_ceil p.B.val
  have hp : ⌈p.B.val⌉₊ < 2^((⌈p.B.val⌉₊).log2 + 1) :=
    (Nat.log2_lt (Nat.ne_of_gt hn)).mp (Nat.lt_succ_self _)
  have h₂ : (p.B.val : ℝ) ≤ 2^((⌈p.B.val⌉₊).log2 + 1) :=
    hb.trans (by exact_mod_cast hp.le)
  rw [baseExponent, pow_add, pow_mul]
  exact mul_le_mul h₂ (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by positivity)
    (by positivity)

private theorem overhead (n L k : ℕ) :
    ((n*L+2)*n+1)*2 ≤ 2^(2*n)*(L+k+2)^2 := by
  calc
    ((n*L+2)*n+1)*2 = (n*n*L+(2*n+1))*2 := by ring
    _ ≤ ((n+1)^2*(L+k)+(n+1)^2*2)*(L+k+2) := by
      have hi : n*n ≤ (n+1)^2 := by nlinarith
      have hj : 2*n+1 ≤ (n+1)^2*2 := by nlinarith
      exact Nat.mul_le_mul (Nat.add_le_add (Nat.mul_le_mul hi (by omega)) hj) (by omega)
    _ = (n+1)^2*(L+k+2)^2 := by ring
    _ ≤ (2^n)^2*(L+k+2)^2 := by
      have h : n+1 ≤ 2^n := Nat.lt_two_pow_self
      gcongr
    _ = 2^(2*n)*(L+k+2)^2 := by rw [← pow_mul, Nat.mul_comm n 2]

theorem mass_bound {n L : ℕ} (k : ℕ)
    (h : Valid p (Finset.range (height n L + 1)) n
      (IP.NestedCost.root n (prices p.G p.F 1 (height n L))) t)
    (hproper : ∀ i < height n L, t.profile.val i = 1)
    (htop : t.profile.val (height n L) ≤ ((2 : ℝ)^L)^n) :
    t.mass (Finset.range (height n L + 1)) ≤
      ((2^((baseExponent p+2)*n) * (L+k+2)^2 : ℕ) : ℝ) := by
  have hB : 0 ≤ (p.B.val : ℝ) := by exact_mod_cast IP.NestedCost.nonneg p.B.ge
  have ho : ((((n*L+2)*n : ℕ) : ℝ) + 1) * 2 ≤
      (2 : ℝ)^(2*n) * ((L+k+2 : ℕ) : ℝ)^2 := by exact_mod_cast overhead n L k
  refine (scheduled_bound h.toRun hproper htop).trans ?_
  refine (mul_le_mul ho (pow_le_pow_left₀ (by positivity) (base_le p) n)
    (by positivity) (by positivity)).trans_eq ?_
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, add_mul, pow_add, pow_mul]
  ring

/-- At the scheduled root, local section bounds alone suffice to bound
each path and the number of nodes. Here `k` is an optional additional
size parameter. It can be set to zero. -/
theorem size_bound {n L : ℕ} (k : ℕ)
    (h : Valid p (Finset.range (height n L + 1)) n
      (IP.NestedCost.root n (prices p.G p.F 1 (height n L))) t)
    (hproper : ∀ i < height n L, t.profile.val i = 1)
    (htop : t.profile.val (height n L) ≤ ((2 : ℝ)^L)^n) :
    (∀ d, Path t d → d ≤ (height n L + 1)*n) ∧
    t.nodes ≤ 2^((baseExponent p+2)*n) * (L+k+2)^2 := by
  constructor
  · have hd := h.path_le
    rwa [IP.NestedCost.root_rank, IP.NestedCost.prices_length] at hd
  · exact_mod_cast h.nodes_le.trans (mass_bound k h hproper htop)

/-- The dimension coefficient and polynomial degree depend only on
`p, a, b`. A concrete solver must supply the geometric and local work
estimates for the trees that it generates. -/
theorem execution_bound {n L a b : ℕ}
    (h : Valid p (Finset.range (height n L + 1)) n
      (IP.NestedCost.root n (prices p.G p.F 1 (height n L))) t)
    (hproper : ∀ i < height n L, t.profile.val i = 1)
    (htop : t.profile.val (height n L) ≤ ((2 : ℝ)^L)^n)
    (hw : Priced (Finset.range (height n L + 1))
      ((2 : ℝ)^(a*n) * ((L+k+2 : ℕ) : ℝ)^b) t) :
    (∀ d, Path t d → d ≤ (height n L + 1)*n) ∧
    t.nodes ≤ 2^((baseExponent p+2)*n) * (L+k+2)^2 ∧
    t.work ≤ 2^((baseExponent p+2+a)*n) * (L+k+2)^(b+2) := by
  obtain ⟨hd, hn⟩ := size_bound k h hproper htop
  refine ⟨hd, hn, ?_⟩
  have hh := hw.work_le.trans
    (mul_le_mul_of_nonneg_left (mass_bound k h hproper htop) (by positivity))
  calc
    t.work ≤ (2^(a*n) * (L+k+2)^b) * (2^((baseExponent p+2)*n) * (L+k+2)^2) := by
      exact_mod_cast hh
    _ = 2^((baseExponent p+2+a)*n) * (L+k+2)^(b+2) := by
      rw [add_mul (baseExponent p+2), pow_add, pow_add _ b]
      ring

end IPGeometry.NestedExecution
