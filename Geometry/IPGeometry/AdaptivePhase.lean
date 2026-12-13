import IPGeometry.AdaptiveMain
import IPGeometry.PhasePrefix
import IPGeometry.DualBasis

/-!
# Determinant stopping for the sampled index-two phase

The rational dual basis determines the squared primal covolume. Each
admissible mask quadruples it, so the stopping index can be computed
before sampling. The trace records exactly the masks chosen on the word.
-/

open IP.BitMachine (Bits)
open IP.LatticeSearch (Move moves Phase)
open IPGeometry.RationalCost (Entries inverse)
open IPGeometry.DualMove (columns dualBasis)
open scoped Matrix

namespace IPGeometry.Search

variable {n : ℕ}

/-- Integer squared covolume for an input with integral primal Gram matrix. -/
def gramSeed (A : Entries n) : ℕ := ⌊(Matrix.of (inverse A)).det ^ 2⌋.toNat

/-- First strict crossing in a bounded sequence `D, 4*D, ...`. -/
def crossing (threshold : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | j+1, D => if threshold < D then 0 else crossing threshold j (4*D) + 1

private theorem crossing_eq {T D k fuel : ℕ} (h : Phase T D k) (enough : k ≤ fuel) :
    crossing T fuel D = k := by
  induction h generalizing fuel with
  | stop above => cases fuel <;> simp [crossing, above]
  | change below _ ih =>
    cases fuel with
    | zero => omega
    | succ f => simp [crossing, not_lt.mpr below, ih (Nat.le_of_succ_le_succ enough)]

def phaseBudget (m T : ℕ) := m*(m+2+IP.BitSize.bits T)

def phaseLength (m T : ℕ) (A : Entries n) : ℕ :=
  crossing (IndexTwo.cutoff m T) (phaseBudget m T + 1) (gramSeed A)

theorem phaseLength_spec {m T : ℕ} {A : Entries n} (hp : 0 < gramSeed A) :
    Phase (IndexTwo.cutoff m T) (gramSeed A) (phaseLength m T A) ∧
      phaseLength m T A ≤ phaseBudget m T + 1 := by
  obtain ⟨i, run⟩ := IP.LatticeSearch.phase_exists (IndexTwo.cutoff m T) (gramSeed A) hp
  have bound : i ≤ phaseBudget m T + 1 :=
    IP.LatticeSearch.phase_bound run hp (IndexTwo.cutoff_bound m T)
  rw [phaseLength, crossing_eq run bound]
  exact ⟨run,bound⟩

private theorem selected_exists (hn : 0 < n) (A : Entries n) (J k : ℕ) (w : Bits) :
    ∃ a, chooseMove A J k w = some a := IP.LatticeSearch.pick_exists _ hn

/-- The actual chosen mask, with its admissibility certificate erased at runtime. -/
def selectedMask (hn : 0 < n) (A : Entries n) (J k : ℕ) (w : Bits) : {a // a ∈ moves n} :=
  match h : chooseMove A J k w with
  | some a => ⟨a,(IP.LatticeSearch.pick_best h).1⟩
  | none => False.elim (by obtain ⟨a,ha⟩ := selected_exists hn A J k w; simp [h] at ha)

theorem selectedMask_spec (hn : 0 < n) (A : Entries n) (J k : ℕ) (w : Bits) :
    chooseMove A J k w = some (selectedMask hn A J k w).val := by
  unfold selectedMask
  split
  · assumption
  · obtain ⟨a,ha⟩ := selected_exists hn A J k w
    simp_all

def masksOn (hn : 0 < n) (J k : ℕ) : ℕ → Entries n → Bits → List {a // a ∈ moves n}
  | 0, _, _ => []
  | i+1, A, w =>
    let a := selectedMask hn A J k (w.take (block n J k))
    a :: masksOn hn J k i (columns a.val A) (w.drop (block n J k))

private theorem masks_length (hn : 0 < n) (J k i : ℕ) (A : Entries n) (w : Bits) :
    (masksOn hn J k i A w).length = i := by
  induction i generalizing A w with
  | zero => rfl
  | succ i ih => simp [masksOn, ih]

/-- The recorded masks reproduce the rational endpoint of the sampled walk. -/
theorem masks_endpoint (hn : 0 < n) (J k i : ℕ) (A : Entries n) (w : Bits) :
    (masksOn hn J k i A w).foldl (fun B a => columns a.val B) A = walk J k i A w := by
  induction i generalizing A w with
  | zero => rfl
  | succ i ih =>
    rw [masksOn, List.foldl_cons, ih]
    rw [walk_succ,advance,selectedMask_spec hn]

/-- The input determines both the step budget and the requested confidence. -/
def phaseMasks (hn : 0 < n) (m T k : ℕ) (A : Entries n) (w : Bits) :=
  let J := phaseBudget m T
  let i := phaseLength m T A
  masksOn hn J (confidence k i) i A w

theorem phase_endpoint (hn : 0 < n) (m T k : ℕ) (A : Entries n) (w : Bits) :
    let i := phaseLength m T A
    (phaseMasks hn m T k A w).foldl (fun B a => columns a.val B) A =
      state (phaseBudget m T) k i i A w := masks_endpoint ..

theorem phase_retention {A : Entries n} {e : DualMove.Basis n} (hn : 0 < n)
    (he : Represents A e) (m T k : ℕ) (hp : 0 < gramSeed A) :
    let J := phaseBudget m T
    let i := phaseLength m T A
    (Sampling.rejects (wordLength n J k i) (fun w => ¬ ∀ t ≤ i, RetainedAt J k i t A e w)).length *
      2^k ≤ 2^wordLength n J k i :=
  adaptive_prefixes hn he _ _ _ (phaseLength_spec hp).2

section Geometry

open Module IPGeometry.Prefix

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {b : Basis (Fin n) ℝ E}

/-- The primal endpoint is interpreted using precisely the sampled masks. -/
noncomputable def primalEndpoint (b : Basis (Fin n) ℝ E) (xs : List {a // a ∈ moves n}) :=
  xs.foldl (fun v a => IndexTwo.replacement v a.property) b

private theorem coordinates_step (u : OrthonormalBasis (Fin n) ℝ E) {e : DualMove.Basis n}
    (coordinates : ∀ i j, u.repr (b i) j = dualBasis e i j) (a : {a // a ∈ moves n}) :
    ∀ i j, u.repr (IndexTwo.replacement b a.property i) j = dualBasis (DualMove.family e a.val) i j := by
  intro i j
  rw [← (DualMove.dual (DualMove.dualBasis_dual e) a.val).eq_dualBasis,
    DualMove.primal_valid _ a.property, IndexTwo.replacement_apply,
    ← Int.cast_smul_eq_zsmul ℝ, map_add, map_smul]
  change u.repr (b i) j + _ * u.repr (b a.val.pivot) j = _
  rw [coordinates, coordinates]
  rfl

private theorem masks_dual (u : OrthonormalBasis (Fin n) ℝ E) (xs : List {a // a ∈ moves n})
    {A : Entries n} {e : DualMove.Basis n} (he : Represents A e)
    (coordinates : ∀ i j, u.repr (b i) j = dualBasis e i j) :
    ∃ f : DualMove.Basis n, Represents (xs.foldl (fun B a => columns a.val B) A) f ∧
      ∀ i j, u.repr (primalEndpoint b xs i) j = dualBasis f i j := by
  induction xs generalizing A e b with
  | nil => exact ⟨e,he,coordinates⟩
  | cons a xs ih =>
    exact ih (DualMove.columns_cast a.val he) (coordinates_step u coordinates a)

/-- At the stopping index the exact rational dual walk represents the dual
of the same primal lattice used for the strict determinant test. -/
theorem phase_duality (hn : 0 < n) (m T k : ℕ) {A : Entries n} {e : DualMove.Basis n}
    (he : Represents A e) (u : OrthonormalBasis (Fin n) ℝ E)
    (coordinates : ∀ i j, u.repr (b i) j = dualBasis e i j) (w : Bits) :
    let i := phaseLength m T A
    ∃ f : DualMove.Basis n, Represents (state (phaseBudget m T) k i i A w) f ∧
      ∀ r s, u.repr (primalEndpoint b (phaseMasks hn m T k A w) r) s = dualBasis f r s := by
  obtain ⟨f,hf,hdual⟩ := masks_dual u (phaseMasks hn m T k A w) he coordinates
  exact ⟨f,phase_endpoint hn m T k A w ▸ hf,hdual⟩

private theorem run_masks {T D k : ℕ} (h : Phase T D k)
    (xs : List {a // a ∈ moves n}) (len : xs.length = k) (hD : (gram b).det = (D : ℝ)) :
    IndexTwo.Run T b (primalEndpoint b xs) k := by
  induction h generalizing b xs with
  | stop above =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp len
    exact .stop (hD ▸ (by exact_mod_cast above))
  | @change D k below _ ih =>
    cases xs with
    | nil => simp at len
    | cons a rest =>
      apply IndexTwo.Run.step a.property (by rw [hD]; exact_mod_cast below)
      apply ih rest (by simpa using len)
      rw [IndexTwo.gram_quadruple, hD, Nat.cast_mul, Nat.cast_ofNat]

/-- Relate the encoded dual coordinates to an integral primal Gram matrix. -/
theorem gramSeed_spec (u : OrthonormalBasis (Fin n) ℝ E) {A : Entries n} {e : DualMove.Basis n}
    (he : Represents A e) (coordinates : ∀ i j, u.repr (b i) j = dualBasis e i j)
    (hi : IndexTwo.IntegralGram b) : 0 < gramSeed A ∧ (gram b).det = (gramSeed A : ℝ) := by
  obtain ⟨D,hD,det⟩ := IndexTwo.squared_integer b hi
  have mat : u.toBasis.toMatrix b = (Rat.castHom ℝ).mapMatrix (Matrix.of (inverse A))ᵀ := by
    ext i j
    exact (coordinates j i).trans (DualMove.dualBasis_cast he j i)
  have hr : (((Matrix.of (inverse A)).det : ℚ) : ℝ)^2 = (D : ℝ) := by
    rw [← det, gram_coordinates b u, Matrix.det_mul, Matrix.det_transpose, mat,
      ← RingHom.map_det, Matrix.det_transpose, sq]
    rfl
  have hq : (Matrix.of (inverse A)).det ^ 2 = (D : ℚ) := by exact_mod_cast hr
  have seed : gramSeed A = D := by simp [gramSeed,hq]
  rw [seed]
  exact ⟨hD, det⟩

theorem phase_run (hn : 0 < n) (m T k : ℕ) {A : Entries n} {e : DualMove.Basis n}
    (he : Represents A e) (u : OrthonormalBasis (Fin n) ℝ E)
    (coordinates : ∀ i j, u.repr (b i) j = dualBasis e i j) (hi : IndexTwo.IntegralGram b)
    (w : Bits) : IndexTwo.Run (IndexTwo.cutoff m T) b (primalEndpoint b (phaseMasks hn m T k A w))
      (phaseLength m T A) := by
  obtain ⟨hp,hD⟩ := gramSeed_spec u he coordinates hi
  exact run_masks (phaseLength_spec hp).1 _ (masks_length ..) hD

/-- Size reduction of the sampled terminal lattice turns its strict
determinant crossing into rank reduction while retaining its short vectors. -/
theorem phase_prefix_bound (hn : 0 < n) {m T : ℕ} (hm : n ≤ m) (hT : 1 ≤ T) (k : ℕ)
    {A : Entries n} {e : DualMove.Basis n} (he : Represents A e)
    (u : OrthonormalBasis (Fin n) ℝ E) (coordinates : ∀ i j, u.repr (b i) j = dualBasis e i j)
    (hi : IndexTwo.IntegralGram b) (w : Bits) (d : Basis (Fin n) ℝ E)
    (hsame : lattice d = lattice (primalEndpoint b (phaseMasks hn m T k A w))) (hr : Reduced d) :
    phaseLength m T A ≤ phaseBudget m T + 1 ∧ finrank ℝ (subspace d T) < n ∧
    (∀ x ∈ lattice (primalEndpoint b (phaseMasks hn m T k A w)), ‖x‖ ≤ (T : ℝ) →
      x ∈ saturation d (lattice b) T) ∧ ∀ j ∈ retained d T, ‖d j‖ ≤ 2^(2*m)*(T : ℝ) :=
  (phase_run hn m T k he u coordinates hi w).prefix_bound hi hm hT hsame hr

end Geometry
end IPGeometry.Search
