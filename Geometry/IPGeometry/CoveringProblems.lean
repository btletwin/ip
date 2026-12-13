import IPGeometry.Root
import IPGeometry.MeanFiber

/-!
# The two covering problems

The propositions Averaged and Stable are targets. They introduce no
assumptions into the environment. The theorem below describes the
finite-sample step that leads from the first target to a fiber cover.
-/

open MeasureTheory Set Filter Topology
open scoped Pointwise InnerProductSpace
noncomputable section

namespace IPGeometry.CoveringProblems

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)
variable {n m : ℕ}

/-- A full lattice with the indicated basis, including its normalization. -/
def Generated (L : Set (Space n)) (e : Module.Basis (Fin n) ℝ (Space n)) : Prop :=
  L = Set.range fun c : Fin n → ℤ => ∑ i, (c i : ℝ) • e i

def dual (L : Set (Space n)) : Set (Space n) :=
  {v | ∀ x ∈ L, ∃ z : ℤ, ⟪v,x⟫_ℝ = z}

/-- Squared covolume in the span of the given independent list. -/
def gramDet (x : Fin m → Space n) : ℝ :=
  (Matrix.of fun i j => ⟪x i,x j⟫_ℝ).det

/-- Test all nonzero sublattices, including nonprimitive ones. -/
def LowerBound (L : Set (Space n)) : Prop :=
  ∀ r : ℕ, 0 < r → ∀ x : Fin r → Space n,
    LinearIndependent ℝ x → (∀ i, x i ∈ L) → 1 ≤ gramDet x

def Body (D : Set (Space n)) : Prop :=
  IsCompact D ∧ Convex ℝ D ∧ (interior D).Nonempty

def Admissible (L : Set (Space n)) : Prop :=
  (∃ e, Generated L e) ∧ LowerBound (dual L)

/-- Directional quadratic forms encode the matrix inequality. The
weights of the normalized functions are all equal. -/
def Tests (D : Fin (m+1) → Set (Space n)) : Prop :=
  (∀ i, Body (D i)) ∧ ∃ g : Fin (m+1) → Space n → ℝ,
    (∀ i, (∃ K, LipschitzWith K (g i)) ∧ (∀ x, 0 ≤ g i x) ∧
      Function.support (g i) ⊆ D i ∧ (∫ x, (g i x)^2) = 1) ∧
    ∀ v : Space n, (∑ i, ∫ x, (fderiv ℝ (g i) x v)^2) ≤ ((m:ℝ)+1)*‖v‖^2

/-- Gaussian draft, Conjecture 2.1. -/
def Averaged : Prop :=
  ∀ n (L : Set (Space n)), Admissible L →
    ∀ m (D : Fin (m+1) → Set (Space n)), Tests D →
      L + (2:ℝ) • MeanFiber.minkowski D = univ

def IsStable (L : Set (Space n)) : Prop :=
  (∃ e, Generated L e ∧ gramDet (fun i => e i) = 1) ∧ LowerBound L

/-- The uniform measure has mean zero and identity covariance. Both
conditions are written after multiplying by the volume of D. -/
def Isotropic (D : Set (Space n)) : Prop :=
  Body D ∧ ∀ v : Space n, (∫ x in D, ⟪v,x⟫_ℝ) = 0 ∧
    (∫ x in D, ⟪v,x⟫_ℝ^2) = (volume D).toReal * ‖v‖^2

/-- Nested draft, Conjecture 1.1. The same integer works for every n. -/
def Stable : Prop :=
  ∃ G : ℕ, 1 ≤ G ∧ ∀ n (L D : Set (Space n)),
    IsStable L → Isotropic D → L + (G:ℝ) • D = univ

open MeanFiber

/-- Corollary 2.2 after the sampling step. No assumption about
convergence of a chosen lattice vector is needed. -/
theorem mean_fiber (cover : Averaged)
    {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
    {B : Set (U × Space n)} {u : U} {Γ : Set (Space n)}
    {N : ℕ → ℕ} {samples : (k : ℕ) → Fin (N k + 1) → U} {t I₀ : ℝ}
    (hc : IsCompact B) (hv : Convex ℝ B) (hΓ : IsClosed Γ)
    (ht : 0 < t) (hl : Admissible (t • Γ))
    (hm : Tendsto (fun k => avg (samples k)) atTop (𝓝 u))
    (he : ∀ b : ℝ, Real.sqrt I₀ / 2 < b → ∀ᶠ k in atTop,
      Tests (fun i => b • fiber B (samples k i))) :
    Γ + (Real.sqrt I₀ / t) • fiber B u = univ := by
  apply of_scaled_samples hc hv hΓ ht hm
  intro b hb
  exact (he b hb).mono fun _ h => cover _ _ hl _ _ h

end IPGeometry.CoveringProblems
