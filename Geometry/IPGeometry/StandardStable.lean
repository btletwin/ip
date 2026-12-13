import IPGeometry.CoveringProblems
import IPGeometry.IndexTwo

/-!
# Stability and self-duality of the standard lattice

For an independent family in a lattice with integral inner products,
the determinant of its Gram matrix is a positive integer. The argument
passes to the span of the family so that the full-basis determinant
formula applies in every rank.
-/

open scoped InnerProductSpace
noncomputable section

namespace IPGeometry.CoveringProblems

variable {n m : ℕ}

/-- Gram determinants of independent integral families, computed in their own span. -/
theorem gramDet_integer {x : Fin m → Space n} (hx : LinearIndependent ℝ x)
    (hint : ∀ i j, ∃ z : ℤ, ⟪x i, x j⟫_ℝ = z) :
    ∃ D : ℕ, 0 < D ∧ gramDet x = D := by
  have he : (Prefix.gram (Module.Basis.span hx)) =
      Matrix.of (fun i j => ⟪x i, x j⟫_ℝ) := by
    ext i j
    change ⟪(Module.Basis.span hx i : Space n), (Module.Basis.span hx j : Space n)⟫_ℝ = _
    rw [Module.Basis.span_apply, Module.Basis.span_apply]
    rfl
  have hi : IndexTwo.IntegralGram (Module.Basis.span hx) := by
    intro i j
    rw [he]
    exact hint i j
  unfold gramDet
  rw [← he]
  exact IndexTwo.squared_integer _ hi

theorem lowerBound_of_integral {L : Set (Space n)}
    (hi : ∀ x ∈ L, ∀ y ∈ L, ∃ z : ℤ, ⟪x,y⟫_ℝ = z) : LowerBound L := by
  intro m _ x hx hm
  obtain ⟨D,hD,h⟩ := gramDet_integer hx (fun i j => hi (x i) (hm i) (x j) (hm j))
  rw [h]
  exact_mod_cast hD

/-- The integer grid with the Euclidean norm. -/
def standardLattice (n : ℕ) : Set (Space n) :=
  Set.range fun z : Fin n → ℤ => (WithLp.toLp 2 (fun i => (z i : ℝ)) : Space n)

theorem standard_generated (n : ℕ) : Generated (standardLattice n)
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis := by
  unfold Generated standardLattice
  apply congrArg Set.range
  funext z
  exact ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr
    (WithLp.toLp 2 (fun i => (z i : ℝ)))).symm

theorem standard_gram (n : ℕ) :
    gramDet (fun i => (EuclideanSpace.basisFun (Fin n) ℝ).toBasis i) = 1 := by
  let e := EuclideanSpace.basisFun (Fin n) ℝ
  change (Prefix.gram e.toBasis).det = 1
  rw [Prefix.gram_coordinates _ e, Module.Basis.toMatrix_self,
    Matrix.transpose_one, one_mul, Matrix.det_one]

theorem standard_integral (x : Space n) (hx : x ∈ standardLattice n)
    (y : Space n) (hy : y ∈ standardLattice n) :
    ∃ z : ℤ, ⟪x,y⟫_ℝ = z := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  refine ⟨∑ i, b i * a i, ?_⟩
  simp [EuclideanSpace.inner_toLp_toLp, dotProduct]

theorem standard_lowerBound (n : ℕ) : LowerBound (standardLattice n) :=
  lowerBound_of_integral standard_integral

theorem standard_stable (n : ℕ) :
    IsStable (Set.range fun z : Fin n → ℤ =>
      (WithLp.toLp 2 (fun i => (z i : ℝ)) : Space n)) :=
  ⟨⟨_,standard_generated n,standard_gram n⟩,standard_lowerBound n⟩

theorem standard_selfdual (n : ℕ) : dual (standardLattice n) = standardLattice n := by
  apply Set.Subset.antisymm
  · intro x hx
    have h (i : Fin n) : ∃ z : ℤ, x i = z := by
      rw [← EuclideanSpace.inner_basisFun_real (Fin n) x i]
      apply hx _
      refine ⟨Pi.single i 1, ?_⟩
      ext j
      simp [Pi.single_apply, EuclideanSpace.single_apply]
    choose z hz using h
    refine ⟨z, ?_⟩
    ext i
    exact (hz i).symm
  · exact fun x hx => standard_integral x hx

theorem standard_admissible (n : ℕ) : Admissible (standardLattice n) := by
  refine ⟨⟨_,standard_generated n⟩,?_⟩
  rw [standard_selfdual]
  exact standard_lowerBound n

end IPGeometry.CoveringProblems
