import IPGeometry.GaussianTest
import IPGeometry.Rounding
import IPGeometry.StretchMap

/-!
# Rational metric update after a Gaussian stretch

Given a rational Gram matrix and direction in its coordinates, compute
the rank-one update of §3.3 and round the resulting matrix on a dyadic
grid. The exact update realizes the Euclidean stretch on all vectors.
The rounded rational entries satisfy the outward bounds simultaneously.
-/

open Finset
open scoped InnerProductSpace

namespace IPGeometry.GaussianMetric

open Forms GaussianTest

variable {n : ℕ}

private def column (G : PSD.Input n) (u : Coordinates n) : Vector ℚ n :=
  Vector.ofFn fun j => ∑ i, G i j * u i

/-- Multiply the metric stretch in direction `u` by `1+q`. Compute its
covector and squared length once for the entire matrix. -/
def stretch (G : PSD.Input n) (u : Coordinates n) (q : ℚ) : PSD.Input n :=
  let c := column G u
  let a := ((1 + q)^2 - 1) / (∑ i, c[i.val] * u i)
  fun i j => G i j + a * c[i.val] * c[j.val]

/-- Store the outward correction on the diagonal of the same dyadic
matrix passed into the next iteration. -/
def roundMetric (k : ℕ) (G : PSD.Input n) : PSD.Input n :=
  fun i j => Rounding.approx k (G i j) + (Pi.single i ((n : ℚ) / 2^k) : Fin n → ℚ) j

def update (k : ℕ) (G : PSD.Input n) (u : Coordinates n) (q : ℚ) :=
  roundMetric k (stretch G u q)

theorem stretch_symm {G : PSD.Input n} (h : PSD.symm G) (u : Coordinates n) (q : ℚ) :
    PSD.symm (stretch G u q) := by
  intro i j
  simp only [stretch, h i j]
  ring

theorem roundMetric_symm {G : PSD.Input n} (h : PSD.symm G) (k : ℕ) :
    PSD.symm (roundMetric k G) := by
  intro i j
  by_cases hij : i = j
  · subst j
    rfl
  · simp [roundMetric, h i j, hij, Ne.symm hij]

noncomputable def pair (G : PSD.Input n) (x y : Vec n) :=
  ∑ i, ∑ j, (G i j : ℝ) * x i * y j

private theorem column_pair (G : PSD.Input n) (u : Coordinates n) (x : Vec n) :
    (∑ i, (((column G u)[i.val] : ℚ) : ℝ) * x i) = pair G (realVector u) x := by
  simp only [column, Vector.getElem_ofFn, Rat.cast_sum, Rat.cast_mul, sum_mul, pair, realVector]
  exact sum_comm

theorem stretch_eval (G : PSD.Input n) (u : Coordinates n) (q : ℚ) (x : Vec n) :
    eval (PSD.cast (stretch G u q)) x =
      eval (PSD.cast G) x + (((1+(q : ℝ))^2-1) / pair G (realVector u) (realVector u)) *
        pair G (realVector u) x ^ 2 := by
  have hd : ((∑ i, (column G u)[i.val] * u i : ℚ) : ℝ) = pair G (realVector u) (realVector u) := by
    push_cast
    exact column_pair G u _
  rw [← hd, ← column_pair G u x]
  simp only [stretch, PSD.cast, eval, Rat.cast_add, Rat.cast_mul, Rat.cast_div, Rat.cast_sub,
    sq, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem roundMetric_eval (k : ℕ) (G : PSD.Input n) (x : Vec n) :
    eval (PSD.cast (roundMetric k G)) x = Rounding.outward k G x := by
  simp only [PSD.cast, eval, roundMetric, Rat.cast_add, add_mul, sum_add_distrib,
    Rounding.outward, Rounding.form, Rounding.quantize]
  congr 1
  unfold Rounding.energy Rounding.mesh
  rw [Finset.mul_sum]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_eq_single i, Pi.single_eq_same]
  · push_cast
    ring
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

section Realization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def realize (basis : Fin n → E) (x : Vec n) : E := ∑ i, x i • basis i

private theorem pair_realize {G : PSD.Input n} {basis : Fin n → E}
    (hg : ∀ i j, (G i j : ℝ) = ⟪basis i, basis j⟫_ℝ) (x y : Vec n) :
    pair G x y = ⟪realize basis x, realize basis y⟫_ℝ := by
  simp only [pair, hg, realize, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- Computing the update in the original coordinates gives the exact
squared norm after stretching along the normalized metric image of u. -/
theorem realize_stretch {G : PSD.Input n} {basis : Fin n → E}
    (hg : ∀ i j, (G i j : ℝ) = ⟪basis i, basis j⟫_ℝ)
    (u : Coordinates n) (hu : realize basis (realVector u) ≠ 0)
    (q : ℚ) (hq : 0 < 1 + q) (x : Vec n) :
    let v := realize basis (realVector u)
    eval (PSD.cast (stretch G u q)) x =
      ‖stretchMap (‖v‖⁻¹ • v) (Real.log (1 + (q : ℝ))) (realize basis x)‖ ^ 2 := by
  let v := realize basis (realVector u)
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hu
  have hv : ‖‖v‖⁻¹ • v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ hn]
  have hp : (0 : ℝ) < 1 + q := by exact_mod_cast hq
  have hb : eval (PSD.cast G) x = ‖realize basis x‖ ^ 2 :=
    (pair_realize hg x x).trans (real_inner_self_eq_norm_sq _)
  dsimp only
  rw [stretch_eval, hb, pair_realize hg, pair_realize hg, real_inner_self_eq_norm_sq,
    stretch_norm hv, two_mul, Real.exp_add, Real.exp_log hp, real_inner_smul_left]
  change _ + ((1+(q : ℝ))^2-1)/‖v‖^2 * ⟪v, realize basis x⟫_ℝ^2 = _
  field_simp

end Realization

/-- The next rational Gram matrix sandwiches the exact stretch when
the old metric has the required lower bound on the hidden space. -/
theorem update_bounds (k : ℕ) (G : PSD.Input n) (u : Coordinates n) (q : ℚ) (x : Vec n)
    (hn : 0 < n) {σ : ℝ} (hq : 0 ≤ q)
    (hu : 0 < pair G (realVector u) (realVector u))
    (old : σ^2 * Rounding.energy x ≤ eval (PSD.cast G) x)
    (mesh : Rounding.mesh k ≤ (q : ℝ)^2 * σ^2 / (4 * (n : ℝ)^2)) :
    eval (PSD.cast (stretch G u q)) x ≤ eval (PSD.cast (update k G u q)) x ∧
    eval (PSD.cast (update k G u q)) x ≤ (1 + (q : ℝ)^2 / n) * eval (PSD.cast (stretch G u q)) x := by
  have ha : 0 ≤ (1+(q : ℝ))^2-1 := by
    have : (0 : ℝ) ≤ q := by exact_mod_cast hq
    nlinarith [sq_nonneg (q : ℝ)]
  have hmin : σ^2 * Rounding.energy x ≤ eval (PSD.cast (stretch G u q)) x := by
    rw [stretch_eval]
    exact old.trans (le_add_of_nonneg_right (mul_nonneg (div_nonneg ha hu.le) (sq_nonneg _)))
  rw [update, roundMetric_eval]
  exact Rounding.sandwich k (stretch G u q) x hn hmin mesh

/-- Express the computed Gram sandwich on the metric space itself.
The relative change of coordinates is the exact realization's inverse
followed by the rounded realization. Its two norm bounds feed the
Gaussian section-mass comparison. -/
theorem relative_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) (G : PSD.Input n) (u : Coordinates n) (q : ℚ)
    (exactMap roundedMap : Vec n ≃ₗ[ℝ] E)
    (exactNorm : ∀ x, ‖exactMap x‖^2 = eval (PSD.cast (stretch G u q)) x)
    (roundedNorm : ∀ x, ‖roundedMap x‖^2 = eval (PSD.cast (update k G u q)) x)
    (hn : 0 < n) {σ : ℝ} (hq : 0 ≤ q)
    (hu : 0 < pair G (realVector u) (realVector u))
    (old : ∀ x, σ^2 * Rounding.energy x ≤ eval (PSD.cast G) x)
    (mesh : Rounding.mesh k ≤ (q : ℝ)^2 * σ^2 / (4 * (n : ℝ)^2)) :
    let T := exactMap.symm.trans roundedMap
    (∀ y, ‖y‖ ≤ ‖T y‖) ∧ (∀ y, ‖T y‖^2 ≤ (1+(q : ℝ)^2/n)*‖y‖^2) := by
  have compare (x : Vec n) := update_bounds k G u q x hn hq hu (old x) mesh
  constructor <;> intro y <;> obtain ⟨x, rfl⟩ := exactMap.surjective y
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, exactNorm, roundedNorm]
      using (compare x).1
  · simpa only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, exactNorm, roundedNorm]
      using (compare x).2

section Blocks

variable {ι : Type} {rank : ι → ℕ} (A H : (i : ι) → PSD.Input (rank i)) (δ : ι → ℚ)
    (lift : (i : ι) → Coordinates (rank i) → Coordinates n)
    (k : ℕ) (G : PSD.Input n) (q : ℚ)

/-- A successful scan finishes the matrix test; on a failing block,
lift its rational witness to hidden coordinates and return the rounded
Gram matrix for the next iteration. -/
def next (is : List ι) : Option ((i : ι) × Coordinates (rank i) × PSD.Input n) :=
  (scan A H δ is).map fun ⟨i, w⟩ => ⟨i, w, update k G (lift i w) q⟩

/-- The scan and update preserve the quantitative guarantees in the
same iteration. The block Gram matrices must represent the ambient
metric on lifted directions. -/
theorem next_spec {ε σ : ℝ} (is : List ι) (hn : 0 < n) (hq : 0 ≤ q)
    (ha : ∀ i, PSD.symm (A i)) (hh : ∀ i, PSD.symm (H i))
    (metric : ∀ i, PSD.positive (H i)) (hd : ∀ i, 0 ≤ δ i)
    (definite : ∀ i (w : Coordinates (rank i)), w ≠ 0 → 0 < eval (PSD.cast (H i)) (realVector w))
    (restrict : ∀ i w, pair G (realVector (lift i w)) (realVector (lift i w)) =
      eval (PSD.cast (H i)) (realVector w))
    (M : (i : ι) → Vec (rank i) → ℝ)
    (scale : ∀ i ∈ is, ε ≤ (δ i : ℝ))
    (error : ∀ i ∈ is, ∀ x, |M i x - eval (PSD.cast (A i)) x| ≤
      ε / 8 * eval (PSD.cast (H i)) x)
    (old : ∀ x, σ^2 * Rounding.energy x ≤ eval (PSD.cast G) x)
    (mesh : Rounding.mesh k ≤ (q : ℝ)^2 * σ^2 / (4 * (n : ℝ)^2)) :
    match next A H δ lift k G q is with
    | none => ∀ i ∈ is, ∀ x, (δ i : ℝ) * eval (PSD.cast (H i)) x ≤ M i x
    | some ⟨i, w, G'⟩ =>
      i ∈ is ∧ w ≠ 0 ∧ M i (realVector w) < 2 * (δ i : ℝ) * eval (PSD.cast (H i)) (realVector w) ∧
      ∀ x, let exactForm := eval (PSD.cast (stretch G (lift i w) q)) x
           exactForm ≤ eval (PSD.cast G') x ∧ eval (PSD.cast G') x ≤ (1+(q : ℝ)^2/n) * exactForm := by
  have cert := scan_spec A H δ M is ha hh metric hd scale error
  unfold next
  cases found : scan A H δ is with
  | none => simpa only [found] using cert
  | some hit =>
    obtain ⟨i, w⟩ := hit
    rw [found] at cert
    refine ⟨cert.1, cert.2.1, cert.2.2, fun x => ?_⟩
    apply update_bounds k G (lift i w) q x hn hq _ (old x) mesh
    rw [restrict]
    exact definite i w cert.2.1

end Blocks
end IPGeometry.GaussianMetric
