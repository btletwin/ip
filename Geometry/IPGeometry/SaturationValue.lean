import IPGeometry.DensityLower

/-!
# Monotonicity under inclusion in a common Euclidean space

Two primal lattices may use different orthonormal coordinate systems. An
inclusion after lifting to the ambient space gives an inclusion of their real
spans. The resulting change of coordinates is isometric on the smaller span,
which permits comparison of the two optimized dual values.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid IPGeometry.SectionMap
open scoped Matrix
noncomputable section

namespace IPGeometry.Saturation

variable {m n k : ℕ} {f : Basis n} {P : Vec m →ₗ[ℝ] Vec n}
    {g : Basis k} {A : Vec m →ₗ[ℝ] Vec k}

theorem lift_comp (A : Vec m →ₗ[ℝ] Vec k) (P : Vec m →ₗ[ℝ] Vec n) (x : Vec k) :
    lift (A.comp (lift P)) x = P (lift A x) := by
  funext i
  rw [← dotProduct_single_one (lift (A.comp (lift P)) x) i, adjoint, LinearMap.comp_apply,
    ← adjoint A, dotProduct_comm, adjoint P, dotProduct_comm, dotProduct_single_one]

theorem lift_range_le
    (hinc : lift A '' (lattice (dualBasis g) : Set (Vec k)) ⊆
      lift P '' (lattice (dualBasis f) : Set (Vec n))) :
    LinearMap.range (lift A) ≤ LinearMap.range (lift P) := by
  have h := Submodule.span_mono (R := ℝ) hinc
  rw [← Submodule.map_span, ← Submodule.map_span, lattice_spans, lattice_spans,
    Submodule.map_top, Submodule.map_top] at h
  exact h

/-- The lift of the smaller space through the larger one agrees with its
original ambient lift. -/
theorem lift_factor (hp : OrthonormalRows P)
    (h : LinearMap.range (lift A) ≤ LinearMap.range (lift P)) (x : Vec k) :
    lift P (lift (A.comp (lift P)) x) = lift A x := by
  obtain ⟨y,hy⟩ := h (LinearMap.mem_range_self (lift A) x)
  rw [lift_comp, ← hy, retract P hp]

theorem rows_comp (hp : OrthonormalRows P) (ha : OrthonormalRows A)
    (h : LinearMap.range (lift A) ≤ LinearMap.range (lift P)) :
    OrthonormalRows (A.comp (lift P)) := by
  let B := A.comp (lift P)
  have hi (x y : Vec k) : lift B x ⬝ᵥ lift B y = x ⬝ᵥ y := by
    rw [← isometry P hp, lift_factor hp h, lift_factor hp h, isometry A ha]
  have hrow (i : Fin k) : lift B (Pi.single i 1) = fun j => B (Pi.single j 1) i := by
    ext
    simp [lift, Pi.single_apply]
  intro i j
  have hh := hi (Pi.single i 1) (Pi.single j 1)
  rw [hrow, hrow, dotProduct_single_one] at hh
  exact hh

/-- Inclusion of the lifted primal lattices implies monotonicity of the
corresponding optimized dual costs. -/
theorem mono (hn : 0 < n) (hk : 0 < k) (hp : OrthonormalRows P) (ha : OrthonormalRows A)
    (hinc : lift A '' (lattice (dualBasis g) : Set (Vec k)) ⊆
      lift P '' (lattice (dualBasis f) : Set (Vec n))) : fullValue g ≤ fullValue f := by
  refine Density.comparison f g hn hk (A.comp (lift P))
    (rows_comp hp ha (lift_range_le hinc)) ?_
  intro x hx
  obtain ⟨y,hy,he⟩ := hinc ⟨x,hx,rfl⟩
  rw [lift_comp, ← he, retract P hp]
  exact hy

end IPGeometry.Saturation
