import IPGeometry.ContinuousValue
import IPGeometry.Empirical

/-!
# Exact rational costs on the residue grid

For an integer translation in a rational basis, both the residual
coordinates and their quadratic cost are computable over the rationals.
Existence of nearest lattice vectors supplies translations realizing
the empirical minimum. Finding those translations is the CVP step.
-/

open IPGeometry.Forms IPGeometry.TorusGrid

namespace IPGeometry.RationalCost

abbrev Entries (m : ℕ) := Fin m → Fin m → ℚ

variable {m d p N : ℕ} {e : Module.Basis (Fin m) ℝ (Vec m)} {Q : Mat m}
    {A R : Entries m}

def RationalBasis (e : Module.Basis (Fin m) ℝ (Vec m)) : Prop :=
  ∃ A : Entries m, ∀ i j, e i j = (A i j : ℝ)

def RationalMatrix (Q : Mat m) : Prop :=
  ∃ R : Entries m, ∀ i j, Q i j = (R i j : ℝ)

/-- The displacement from the lattice vector with coefficients z to
the grid point with numerator digits c and denominator p. -/
def residual (A : Entries m) (c : Fin m → Fin p) (z : Fin m → ℤ) (j : Fin m) : ℚ :=
  (p : ℚ)⁻¹ * (∑ i, ((c i).val : ℚ) * A i j) - ∑ i, (z i : ℚ) * A i j

def cost (A R : Entries m) (c : Fin m → Fin p) (z : Fin m → ℤ) : ℚ :=
  ∑ i, ∑ j, R i j * residual A c z i * residual A c z j

def average (A R : Entries m) (ω : Fin N → Fin m → Fin p)
    (z : Fin N → Fin m → ℤ) : ℚ :=
  (∑ k, cost A R (ω k) (z k)) / N

theorem residual_cast (he : ∀ i j, e i j = (A i j : ℝ))
    (c : Fin m → Fin p) (z : Fin m → ℤ) (j : Fin m) :
    (residual A c z j : ℝ) = (gridPoint e c - vector e z) j := by
  simp [residual, gridPoint, vector_formula, Finset.sum_apply, he]

theorem cost_cast (he : ∀ i j, e i j = (A i j : ℝ)) (hq : ∀ i j, Q i j = (R i j : ℝ))
    (c : Fin m → Fin p) (z : Fin m → ℤ) :
    (cost A R c z : ℝ) = eval Q (gridPoint e c - vector e z) := by
  simp [cost, eval, hq, residual_cast he]

theorem nearest_cost (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ)) (hq : ∀ i j, Q i j = (R i j : ℝ))
    (hr : Regular d Q) (c : Fin m → Fin p) :
    ∃ z : Fin m → ℤ, (cost A R c z : ℝ) = distanceSq (lattice e) Q (gridPoint e c) := by
  obtain ⟨y, hy⟩ := nearest_exists (lattice e) hm hd (lattice_closed e) hr (gridPoint e c)
  obtain ⟨z, hz⟩ := AddMonoidHom.mem_range.mp
    (show y.val ∈ (vector e).range from y.property)
  exact ⟨z, by rw [cost_cast he hq, hz, hy]⟩

/-- A finite integer coefficient table realizes the empirical value. -/
theorem empirical_coefficients (hm : 0 < m) (hd : 0 < d)
    (he : ∀ i j, e i j = (A i j : ℝ)) (hq : ∀ i j, Q i j = (R i j : ℝ))
    (hr : Regular d Q) (ω : Fin N → Fin m → Fin p) :
    ∃ z : Fin N → Fin m → ℤ, (average A R ω z : ℝ) =
      empirical (lattice e) (fun k => gridPoint e (ω k)) Q := by
  choose z hz using fun k => nearest_cost hm hd he hq hr (ω k)
  refine ⟨z, ?_⟩
  simp [average, empirical, Sampling.sample, hz]

theorem empirical_rational (hm : 0 < m) (hd : 0 < d)
    (he : RationalBasis e) (hq : RationalMatrix Q) (hr : Regular d Q)
    (ω : Fin N → Fin m → Fin p) :
    ∃ q : ℚ, (q : ℝ) = empirical (lattice e) (fun i => gridPoint e (ω i)) Q := by
  obtain ⟨A, hA⟩ := he
  obtain ⟨R, hR⟩ := hq
  obtain ⟨z, hz⟩ := empirical_coefficients hm hd hA hR hr ω
  exact ⟨average A R ω z, hz⟩

end IPGeometry.RationalCost
