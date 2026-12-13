import Mathlib.Analysis.Convex.Basic
import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Composing real covers along a flag

Acceptance in §2.4 of the Gaussian fiber draft and §2.2 of the nested
projection draft. The lifting step is algebraic. It applies to arbitrary
real vector spaces, without a rank, discreteness, or interior hypothesis.

A projected cover at scale u and a cover of one affine fiber at scale v
give a full cover at scale u+v. For a longer flag, each step covers just
the next quotient of the remaining subspace. A total scale at most one
produces a body point in each affine lattice coset.
-/

noncomputable section
namespace IPGeometry.Compose

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]

/-- Translates of the scaled body by Λ cover the ambient space. -/
def Covers (Λ : AddSubgroup E) (K : Set E) (s : ℝ) : Prop :=
  ∀ z : E, ∃ l ∈ Λ, ∃ x ∈ K, z = l + s • x

/-- Coverage modulo the subspace of directions still to be handled. -/
def CoversMod (Λ : AddSubgroup E) (K : Set E) (S : Submodule ℝ E) (s : ℝ) : Prop :=
  ∀ z : E, ∃ l ∈ Λ, ∃ x ∈ K, z - (l + s • x) ∈ S

/-- The subgroup of correction vectors, in the coordinates of S. -/
def restricted (Λ : AddSubgroup E) (S : Submodule ℝ E) : AddSubgroup S :=
  Λ.comap S.subtype.toAddMonoidHom

/-- Section of K in the affine space c+S, translated into S. -/
def slice (K : Set E) (S : Submodule ℝ E) (c : E) : Set S :=
  {y | c + (y : E) ∈ K}

variable {Λ : AddSubgroup E} {K : Set E} {S T : Submodule ℝ E} {u v : ℝ} {c : E}

theorem coversMod_bot : CoversMod Λ K ⊥ u ↔ Covers Λ K u := by
  simp only [CoversMod, Submodule.mem_bot, sub_eq_zero, Covers]

/-- A cover downstairs gives matching projections with witnesses upstairs. -/
theorem projected {p : E →ₗ[ℝ] F}
    (h : Covers (Λ.map p.toAddMonoidHom) (p '' K) u) :
    CoversMod Λ K (LinearMap.ker p) u := by
  intro z
  obtain ⟨l, hl, x, hx, he⟩ := h (p z)
  obtain ⟨m, hm, rfl⟩ := AddSubgroup.mem_map.mp hl
  obtain ⟨y, hy, rfl⟩ := hx
  refine ⟨m, hm, y, hy, ?_⟩
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_add, map_smul]
  exact he

theorem projected_iff {p : E →ₗ[ℝ] F} (hp : Function.Surjective p) :
    Covers (Λ.map p.toAddMonoidHom) (p '' K) u ↔ CoversMod Λ K (LinearMap.ker p) u := by
  refine ⟨projected, fun h z => ?_⟩
  obtain ⟨w, rfl⟩ := hp z
  obtain ⟨l, hl, x, hx, he⟩ := h w
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero, map_add, map_smul] at he
  exact ⟨p l, AddSubgroup.mem_map.mpr ⟨l, hl, rfl⟩, p x, ⟨x, hx, rfl⟩, he⟩

theorem quotient_iff :
    Covers (Λ.map S.mkQ.toAddMonoidHom) (S.mkQ '' K) u ↔ CoversMod Λ K S u := by
  rw [projected_iff S.mkQ_surjective, Submodule.ker_mkQ]

private theorem mix (cv : Convex ℝ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    {x y : E} (hx : x ∈ K) (hy : y ∈ K) :
    ∃ w ∈ K, (u+v) • w = u • x + v • y := by
  rcases (add_nonneg hu hv).eq_or_lt with hz | hp
  · have he : u = 0 := by linarith
    have hf : v = 0 := by linarith
    exact ⟨x, hx, by simp [he,hf]⟩
  · refine ⟨(u/(u+v)) • x + (v/(u+v)) • y,
      cv hx hy (div_nonneg hu hp.le) (div_nonneg hv hp.le) ?_, ?_⟩
    · rw [← add_div, div_self hp.ne']
    · rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hp.ne',
        mul_div_cancel₀ _ hp.ne']

/-- The first lift reserves v times the section offset. Its residual is
in S, where the next lift covers it modulo T. -/
theorem extend (cv : Convex ℝ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (first : CoversMod Λ K S u)
    (next : CoversMod (restricted Λ S) (slice K S c) (T.comap S.subtype) v) :
    CoversMod Λ K T (u+v) := by
  intro z
  obtain ⟨l, hl, x, hx, hr⟩ := first (z - v • c)
  obtain ⟨m, hm, y, hy, he⟩ := next ⟨_, hr⟩
  have h : z - v • c - (l + u • x) - ((m:E) + v • (y:E)) ∈ T := he
  obtain ⟨w, hw, hw'⟩ := mix cv hu hv hx (show c + (y:E) ∈ K from hy)
  refine ⟨l + (m:E), Λ.add_mem hl hm, w, hw, ?_⟩
  rw [hw', smul_add]
  have eq : z - (l + (m:E) + (u • x + (v • c + v • (y:E)))) =
      z - v • c - (l + u • x) - ((m:E) + v • (y:E)) := by abel
  rwa [eq]

/-- A quotient cover and one actual kernel section cover the full body. -/
theorem compose {p : E →ₗ[ℝ] F} (cv : Convex ℝ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (first : Covers (Λ.map p.toAddMonoidHom) (p '' K) u)
    (fiber : Covers (restricted Λ (LinearMap.ker p)) (slice K (LinearMap.ker p) c) v) :
    Covers Λ K (u+v) := by
  apply coversMod_bot.mp
  apply extend (c := c) cv hu hv (projected first)
  rw [Submodule.comap_bot, Submodule.ker_subtype, coversMod_bot]
  exact fiber

/-- Coverage is monotone in the scale even for a body far from the origin.
The unused weight is placed on any one point obtained from the cover. -/
theorem Covers.enlarge (h : Covers Λ K u) (cv : Convex ℝ K) (hu : 0 ≤ u) (huv : u ≤ v) :
    Covers Λ K v := by
  obtain ⟨_, _, y, hy, _⟩ := h 0
  intro z
  obtain ⟨l, hl, x, hx, he⟩ := h (z - (v-u) • y)
  obtain ⟨w, hw, hw'⟩ := mix cv hu (sub_nonneg.mpr huv) hx hy
  rw [show u+(v-u) = v by linarith] at hw'
  refine ⟨l, hl, w, hw, ?_⟩
  rw [hw', ← add_assoc]
  exact sub_eq_iff_eq_add.mp he

/-- Every affine coset contains a point of the original body. -/
theorem Covers.hit (h : Covers Λ K u) (cv : Convex ℝ K) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (b : E) : ∃ l ∈ Λ, b + l ∈ K := by
  obtain ⟨l, hl, x, hx, he⟩ := h.enlarge cv hu hu' b
  refine ⟨-l, Λ.neg_mem hl, ?_⟩
  rw [he, one_smul, show l+x+-l = x by abel]
  exact hx

theorem Covers.coefficients {G : Type*} [AddGroup G] {A : G →+ E}
    (h : Covers A.range K u) (cv : Convex ℝ K) (hu : 0 ≤ u)
    (hu' : u ≤ 1) (b : E) : ∃ z : G, b + A z ∈ K := by
  obtain ⟨l, hl, he⟩ := h.hit cv hu hu' b
  obtain ⟨z, rfl⟩ := AddMonoidHom.mem_range.mp hl
  exact ⟨z, he⟩


/-- Full Gaussian acceptance uses two half-body covers. The body and its
section may both be translated. -/
theorem halves {p : E →ₗ[ℝ] F} (cv : Convex ℝ K)
    (first : Covers (Λ.map p.toAddMonoidHom) (p '' K) (1/2))
    (fiber : Covers (restricted Λ (LinearMap.ker p)) (slice K (LinearMap.ker p) c) (1/2)) :
    Covers Λ K 1 := by
  have h := compose cv (by norm_num) (by norm_num) first fiber
  rwa [show (1:ℝ)/2 + 1/2 = 1 by norm_num] at h

/-- A flag starts with no visible coordinates and zero cost. Each step
covers a quotient of the previous residual subspace by the next one.
The final real index records exactly the sum of the scales. -/
inductive Flag (Λ : AddSubgroup E) (K : Set E) : Submodule ℝ E → ℝ → Prop where
  | start (point : K.Nonempty) : Flag Λ K ⊤ 0
  | step {S T : Submodule ℝ E} {u v : ℝ} (previous : Flag Λ K S u)
      (descend : T ≤ S) (hv : 0 ≤ v) (c : E)
      (fiber : CoversMod (restricted Λ S) (slice K S c) (T.comap S.subtype) v) :
      Flag Λ K T (u+v)

theorem Flag.nonneg (h : Flag Λ K S u) : 0 ≤ u := by
  induction h with
  | start => exact le_rfl
  | step _ _ hv _ _ ih => exact add_nonneg ih hv

theorem Flag.project (h : Flag Λ K S u) (cv : Convex ℝ K) : CoversMod Λ K S u := by
  induction h with
  | start hn =>
    obtain ⟨x, hx⟩ := hn
    exact fun _ => ⟨0, Λ.zero_mem, x, hx, Submodule.mem_top⟩
  | step prev _ hv _ fiber ih => exact extend cv prev.nonneg hv ih fiber

theorem Flag.full (h : Flag Λ K ⊥ u) (cv : Convex ℝ K) : Covers Λ K u :=
  coversMod_bot.mp (h.project cv)

theorem Flag.hit (h : Flag Λ K ⊥ u) (cv : Convex ℝ K) (hu : u ≤ 1) (b : E) :
    ∃ l ∈ Λ, b + l ∈ K :=
  (h.full cv).hit cv h.nonneg hu b

/-- Build a flag from an indexed family of local quotient covers. -/
theorem Flag.of_layers (D : ℕ → Submodule ℝ E) (s : ℕ → ℝ) (y : ℕ → E) (j : ℕ)
    (hn : K.Nonempty) (h₀ : D 0 = ⊤)
    (step : ∀ i < j, D (i+1) ≤ D i ∧ 0 ≤ s i ∧
      CoversMod (restricted Λ (D i)) (slice K (D i) (y i))
        ((D (i+1)).comap (D i).subtype) (s i)) :
    Flag Λ K (D j) (∑ i ∈ Finset.range j, s i) := by
  induction j with
  | zero =>
    rw [h₀, Finset.range_zero, Finset.sum_empty]
    exact .start hn
  | succ j ih =>
    obtain ⟨hd, hs, hf⟩ := step j (Nat.lt_succ_self _)
    rw [Finset.sum_range_succ]
    exact .step (ih fun i hi => step i (Nat.lt_succ_of_lt hi)) hd hs _ hf

/-- The nested schedule reserves half the remaining weight at every
layer. No convergence or infinite-flag assumption is involved. -/
theorem dyadic_sum (j : ℕ) :
    ∑ i ∈ Finset.range j, (1/2 : ℝ)^(i+1) = 1 - (1/2 : ℝ)^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

theorem nested (D : ℕ → Submodule ℝ E) (y : ℕ → E) (j : ℕ)
    (hn : K.Nonempty) (h₀ : D 0 = ⊤) (hj : D j = ⊥)
    (step : ∀ i < j, D (i+1) ≤ D i ∧
      CoversMod (restricted Λ (D i)) (slice K (D i) (y i))
        ((D (i+1)).comap (D i).subtype) ((1/2 : ℝ)^(i+1))) :
    Flag Λ K ⊥ (1 - (1/2 : ℝ)^j) := by
  rw [← dyadic_sum, ← hj]
  exact Flag.of_layers D (fun i => (1/2 : ℝ)^(i+1)) y j hn h₀ fun i hi =>
    ⟨(step i hi).1, by positivity, (step i hi).2⟩

/-- In any affine lattice generated by n real vectors, a completed flag
produces integer coefficients. -/
theorem Flag.integers {n : ℕ} {A : (Fin n → ℤ) →+ E} (h : Flag A.range K ⊥ u)
    (cv : Convex ℝ K) (hu : u ≤ 1) (b : E) :
    ∃ z : Fin n → ℤ, b + A z ∈ K :=
  (h.full cv).coefficients cv h.nonneg hu b

end IPGeometry.Compose
