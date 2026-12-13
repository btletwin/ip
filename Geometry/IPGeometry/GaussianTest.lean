import IPGeometry.Semidefinite

/-!
# The Gaussian cover-or-stretch matrix test

In any rational basis of a tested block, subtract three halves of the
scale times its Gram matrix from the estimated residual form. Symmetric
elimination either certifies positivity on the entire real block or
returns rational coordinates for a direction of negative value. These
coordinates can be used for the rational metric update without taking a
square root. The final bounds allow for error in the estimated form.
-/

namespace IPGeometry.GaussianTest

open Finset Forms

variable {m : ℕ}
abbrev Coordinates (m : ℕ) := Fin m → ℚ

/-- Materialize intermediate columns, rows and witnesses before reuse. -/
private def tabulate {α : Type} (f : Fin m → α) : Fin m → α :=
  (Vector.ofFn f).get

@[simp] private theorem tabulate_eq {α : Type} (f : Fin m → α) : tabulate f = f := by
  funext i
  change (Vector.ofFn f)[i.val] = f i
  simp

private def schur (A : PSD.Input m) (i : Fin m) : PSD.Input m :=
  tabulate fun j => tabulate (PSD.eliminate A i j)

@[simp] private theorem schur_eq (A : PSD.Input m) (i : Fin m) :
    schur A i = PSD.eliminate A i := by simp [schur]

private def raiseDirection (A : PSD.Input m) (i : Fin m) (x : Coordinates m) :
    Coordinates m :=
  let t := -(∑ j, A i j * x j) / A i i
  tabulate (x + Pi.single i t)

private def zeroPivot (A : PSD.Input m) (i j : Fin m) : Coordinates m :=
  Pi.single j 1 + Pi.single i (-(A j j + 1) / (2 * A i j))

/-- A negative pivot gives a coordinate direction. A zero pivot with a
nonzero off-diagonal entry gives a two-coordinate direction. Positive
pivots lift a witness from the Schur complement by completing a square. -/
def eliminate : List (Fin m) → PSD.Input m → Option (Coordinates m)
  | [], _ => none
  | i :: is, A =>
    match decide (A i i < 0), decide (A i i = 0) with
    | true, _ => some (Pi.single i 1)
    | false, true =>
      match (List.finRange m).find? (fun j => decide (A i j ≠ 0)) with
      | some j => some (zeroPivot A i j)
      | none => eliminate is A
    | false, false => (eliminate is (schur A i)).map (raiseDirection A i)

def direction (A : PSD.Input m) := eliminate (List.finRange m) A

noncomputable def realVector (x : Coordinates m) : Vec m := fun i => x i

private theorem real_add_single (x : Coordinates m) (i : Fin m) (t : ℚ) :
    realVector (x + Pi.single i t) = realVector x + Pi.single i (t : ℝ) := by
  funext j
  by_cases hj : j = i <;> simp [realVector, hj]

private theorem real_single (i : Fin m) :
    realVector (Pi.single i (1 : ℚ)) = Pi.single i (1 : ℝ) := by
  funext j
  by_cases hj : j = i <;> simp [realVector, Pi.single_apply, hj]

private theorem raise_eval {A : PSD.Input m} (h : PSD.symm A) (i : Fin m)
    (hp : A i i ≠ 0) (x : Coordinates m) :
    eval (PSD.cast A) (realVector (raiseDirection A i x)) =
      eval (PSD.cast (PSD.eliminate A i)) (realVector x) := by
  have hn : (A i i : ℝ) ≠ 0 := by exact_mod_cast hp
  rw [raiseDirection, tabulate_eq, real_add_single, PSD.expand h, PSD.decompose]
  push_cast
  unfold PSD.row realVector
  field_simp
  ring

private theorem zeroPivot_eval {A : PSD.Input m} (h : PSD.symm A) {i j : Fin m}
    (hz : A i i = 0) (hn : A i j ≠ 0) :
    eval (PSD.cast A) (realVector (zeroPivot A i j)) = -1 := by
  have hne : (A i j : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [zeroPivot, real_add_single, real_single, PSD.expand h]
  simp [PSD.row, PSD.cast, Forms.eval, Pi.single_apply, hz]
  field_simp
  ring

/-- `none` certifies a nonnegative real quadratic form. A returned
direction is rational and has strictly negative value. -/
def Certificate (A : PSD.Input m) : Option (Coordinates m) → Prop
  | none => PSD.positive A
  | some x => eval (PSD.cast A) (realVector x) < 0

private theorem eliminate_spec (is : List (Fin m)) {A : PSD.Input m} (h : PSD.symm A)
    (support : ∀ i, i ∉ is → ∀ j, A i j = 0) :
    Certificate A (eliminate is A) := by
  induction is generalizing A with
  | nil =>
    have hz i j := support i (by simp) j
    intro x
    simp [eval, PSD.cast, hz]
  | cons i is ih =>
    by_cases hneg : A i i < 0
    · simp only [eliminate, hneg, decide_true, Certificate, real_single]
      simpa [eval, PSD.cast, Pi.single_apply] using (Rat.cast_lt_zero.mpr hneg : (A i i : ℝ) < 0)
    · by_cases hz : A i i = 0
      · simp only [eliminate, hz, decide_true]
        cases found : (List.finRange m).find? (fun j => decide (A i j ≠ 0)) with
        | none =>
          have rowZero (j : Fin m) : A i j = 0 := by
            have hf := List.find?_eq_none.mp found j (by simp)
            simpa using hf
          apply ih h
          intro k hk j
          by_cases he : k = i
          · simpa [he] using rowZero j
          · exact support k (by simp [he, hk]) j
        | some j =>
          have hne : A i j ≠ 0 := by simpa using List.find?_some found
          change eval _ _ < 0
          rw [zeroPivot_eval h hz hne]
          norm_num
      · have hs : ∀ k, k ∉ is → ∀ j, schur A i k j = 0 := by
          intro k hk j
          by_cases he : k = i
          · subst k
            simp only [schur_eq, PSD.eliminate]
            field_simp
            ring
          · have hrow := support k (by simp [he, hk])
            simp [PSD.eliminate, h i k, hrow]
        have cert := ih (by simpa using h.next i) hs
        simp only [eliminate, hneg, hz, decide_false]
        cases out : eliminate is (schur A i) with
        | none =>
          rw [out] at cert
          intro x
          have hx := cert x
          rw [schur_eq, PSD.decompose] at hx
          exact hx.trans (sub_le_self _ (div_nonneg (sq_nonneg _) (by exact_mod_cast le_of_not_gt hneg)))
        | some x =>
          rw [out] at cert
          change eval _ (realVector (raiseDirection A i x)) < 0
          rw [raise_eval h i hz]
          simpa only [Certificate, schur_eq] using cert

theorem direction_spec {A : PSD.Input m} (h : PSD.symm A) :
    Certificate A (direction A) :=
  eliminate_spec _ h (by simp)

/-- Both input matrices are expressed in the same block basis. -/
def difference (A G : PSD.Input m) (δ : ℚ) : PSD.Input m :=
  fun i j => A i j - (3 * δ / 2) * G i j

def test (A G : PSD.Input m) (δ : ℚ) := direction (difference A G δ)

private theorem difference_eval (A G : PSD.Input m) (δ : ℚ) (x : Vec m) :
    eval (PSD.cast (difference A G δ)) x =
      eval (PSD.cast A) x - (3 * (δ : ℝ) / 2) * eval (PSD.cast G) x := by
  simp only [eval, PSD.cast, difference, Rat.cast_sub, Rat.cast_mul, Rat.cast_div,
    Rat.cast_ofNat, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- An additive operator error of at most δ/8 in the block metric gives
the two conclusions required by §2.3. A stretch witness is nonzero and
obeys the bound before normalization. The zero-dimensional block passes. -/
theorem test_spec {A G : PSD.Input m} (ha : PSD.symm A) (hg : PSD.symm G)
    (metric : PSD.positive G) {δ : ℚ} (hd : 0 ≤ δ) (M : Vec m → ℝ)
    (error : ∀ x, |M x - eval (PSD.cast A) x| ≤ (δ : ℝ) / 8 * eval (PSD.cast G) x) :
    match test A G δ with
    | none => ∀ x, (δ : ℝ) * eval (PSD.cast G) x ≤ M x
    | some w => w ≠ 0 ∧ M (realVector w) < 2 * (δ : ℝ) * eval (PSD.cast G) (realVector w) := by
  have hs : PSD.symm (difference A G δ) := fun i j => by simp only [difference, ha i j, hg i j]
  have cert := direction_spec hs
  unfold test
  cases out : direction (difference A G δ) with
  | none =>
    rw [out] at cert
    intro x
    have hx := cert x
    rw [difference_eval] at hx
    have hδ := mul_nonneg (show (0 : ℝ) ≤ δ by exact_mod_cast hd) (metric x)
    linarith only [hx, (abs_le.mp (error x)).1, hδ]
  | some w =>
    rw [out] at cert
    change eval _ _ < 0 at cert
    rw [difference_eval] at cert
    constructor
    · rintro rfl
      simp [realVector, eval] at cert
    · have hδ := mul_nonneg (show (0 : ℝ) ≤ δ by exact_mod_cast hd) (metric (realVector w))
      linarith only [cert, (abs_le.mp (error (realVector w))).2, hδ]

/-- Evaluate the true directional derivative, for example `Family.M D μ`,
on unit vectors in the metric coordinates. A block is supplied by its
coordinate map into the hidden space and its rational Gram matrix. -/
theorem unit_test_spec {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (block : Vec m →ₗ[ℝ] E) (slope : E → ℝ) {A G : PSD.Input m}
    (ha : PSD.symm A) (hg : PSD.symm G)
    (gram : ∀ x, eval (PSD.cast G) x = ‖block x‖ ^ 2) {δ : ℚ} (hd : 0 ≤ δ)
    (error : ∀ x, |‖block x‖^2 * slope (‖block x‖⁻¹ • block x) - eval (PSD.cast A) x| ≤
      (δ : ℝ) / 8 * ‖block x‖^2) :
    match test A G δ with
    | none => ∀ x, ‖block x‖ = 1 → (δ : ℝ) ≤ slope (block x)
    | some w =>
      let v := block (realVector w)
      ‖‖v‖⁻¹ • v‖ = 1 ∧ slope (‖v‖⁻¹ • v) < 2 * (δ : ℝ) := by
  have cert := test_spec ha hg (fun x => (gram x).symm ▸ sq_nonneg _) hd
    (fun x => ‖block x‖^2 * slope (‖block x‖⁻¹ • block x))
    (fun x => by simpa only [gram] using error x)
  cases out : test A G δ with
  | none =>
    rw [out] at cert
    intro x hx
    simpa [gram, hx] using cert x
  | some w =>
    rw [out] at cert
    let v := block (realVector w)
    have hv : ‖v‖^2 * slope (‖v‖⁻¹ • v) < 2 * (δ : ℝ) * ‖v‖^2 := by
      simpa only [gram] using cert.2
    have hn : ‖v‖ ≠ 0 := by
      intro h
      simp [h] at hv
    refine ⟨?_, ?_⟩
    · change ‖‖v‖⁻¹ • v‖ = 1
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
    · rw [mul_comm (2 * (δ : ℝ))] at hv
      exact lt_of_mul_lt_mul_left hv (sq_nonneg _)

section Blocks

variable {ι : Type} {rank : ι → ℕ}
    (A G : (i : ι) → PSD.Input (rank i)) (δ : ι → ℚ)

/-- Visit the tested blocks in order and retain the index and rational
coordinates of the first direction that needs stretching. -/
def scan : List ι → Option ((i : ι) × Coordinates (rank i))
  | [] => none
  | i :: is =>
    match test (A i) (G i) (δ i) with
    | some w => some ⟨i, w⟩
    | none => scan is

variable (M : (i : ι) → Vec (rank i) → ℝ)

/-- The single operator error bound from the sampler may be used for
all blocks whose scale is at least `ε`. No independence is required. -/
theorem scan_spec {ε : ℝ} (is : List ι)
    (ha : ∀ i, PSD.symm (A i)) (hg : ∀ i, PSD.symm (G i))
    (metric : ∀ i, PSD.positive (G i)) (hd : ∀ i, 0 ≤ δ i)
    (scale : ∀ i ∈ is, ε ≤ (δ i : ℝ))
    (error : ∀ i ∈ is, ∀ x, |M i x - eval (PSD.cast (A i)) x| ≤
      ε / 8 * eval (PSD.cast (G i)) x) :
    match scan A G δ is with
    | none => ∀ i ∈ is, ∀ x, (δ i : ℝ) * eval (PSD.cast (G i)) x ≤ M i x
    | some ⟨i, w⟩ => i ∈ is ∧ w ≠ 0 ∧ M i (realVector w) <
        2 * (δ i : ℝ) * eval (PSD.cast (G i)) (realVector w) := by
  induction is with
  | nil => simp [scan]
  | cons i is ih =>
    have first := test_spec (ha i) (hg i) (metric i) (hd i) (M i) fun x =>
      (error i (by simp) x).trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (scale i (by simp)) (by norm_num)) (metric i x))
    cases hfirst : test (A i) (G i) (δ i) with
    | some w =>
      rw [hfirst] at first
      simpa only [scan, hfirst, List.mem_cons_self, true_and] using first
    | none =>
      rw [hfirst] at first
      have rest := ih (fun j hj => scale j (List.mem_cons_of_mem _ hj))
        (fun j hj => error j (List.mem_cons_of_mem _ hj))
      simp only [scan, hfirst]
      cases hrest : scan A G δ is with
      | none =>
        rw [hrest] at rest
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact first
        · exact rest j hj
      | some pair =>
        obtain ⟨j, w⟩ := pair
        rw [hrest] at rest
        exact ⟨List.mem_cons_of_mem i rest.1, rest.2⟩

end Blocks
end IPGeometry.GaussianTest
