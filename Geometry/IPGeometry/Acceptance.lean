import IPGeometry.Compose
import IPGeometry.Relaxation
import IP.Certificates

/-!
# From local geometric covers to integer acceptance

The lattice is scaled exactly as in the corresponding real relaxation.
These theorems produce integer witnesses for the original query and
positive certificates for its execution tree. They concern the lifting
step, once the required geometric covers have been obtained.
-/

noncomputable section
namespace IPGeometry.Acceptance

open IP IP.Certificates IPGeometry.Compose

abbrev Space (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- Additive embedding of the integer coefficient group. -/
def embedding (n B : ℕ) : (Fin n → ℤ) →+ Space n where
  toFun := QueryBody.scaled B
  map_zero' := by
    ext i
    change (((0 : ℤ) : ℝ) / IP.Gaussian.rootScale n B) = 0
    simp
  map_add' := by
    intro x y
    ext i
    change (((x i + y i : ℤ) : ℝ) / IP.Gaussian.rootScale n B) =
      (x i : ℝ) / IP.Gaussian.rootScale n B + (y i : ℝ) / IP.Gaussian.rootScale n B
    rw [Int.cast_add, add_div]

abbrev lattice (n B : ℕ) : AddSubgroup (Space n) := (embedding n B).range

variable {n B : ℕ} {q : IP.System n} {u : ℝ} {T : Type*}

theorem query_witness (cover : Covers (lattice n B) (QueryBody.body q B) u)
    (hu : 0 ≤ u) (h₁ : u ≤ 1) :
    ∃ x : IP.Point n, Feasible q x ∧ InBox B x := by
  obtain ⟨x, hx⟩ := cover.coefficients (A := embedding n B) (QueryBody.convex q B) hu h₁ 0
  rw [zero_add] at hx
  exact ⟨x, QueryBody.scaled_mem_iff.mp hx⟩

/-- The half-unit enlargement still gives a point of the original
integer system and of the original box. -/
theorem relaxed_witness (cover : Covers (lattice n (B+1)) (Relaxation.body q B) u)
    (hu : 0 ≤ u) (h₁ : u ≤ 1) :
    ∃ x : IP.Point n, Feasible q x ∧ InBox B x := by
  obtain ⟨x, hx⟩ := cover.coefficients (A := embedding n (B+1)) (Relaxation.convex q B) hu h₁ 0
  rw [zero_add] at hx
  exact ⟨x, Relaxation.scaled_mem_iff.mp hx⟩

theorem query_yes (children : T → List T) (t : T)
    (cover : Covers (lattice n B) (QueryBody.body q B) u) (hu : 0 ≤ u) (h₁ : u ≤ 1) :
    Certified children q B t true := by
  obtain ⟨x, hp, hx⟩ := query_witness cover hu h₁
  exact .yes x hp hx

theorem relaxed_yes (children : T → List T) (t : T)
    (cover : Covers (lattice n (B+1)) (Relaxation.body q B) u) (hu : 0 ≤ u) (h₁ : u ≤ 1) :
    Certified children q B t true := by
  obtain ⟨x, hp, hx⟩ := relaxed_witness cover hu h₁
  exact .yes x hp hx

/-- Gaussian acceptance via one projected cover and one affine kernel
section, each at scale one half. -/
theorem gaussian (children : T → List T) (t : T)
    {F : Type*} [AddCommGroup F] [Module ℝ F] {p : Space n →ₗ[ℝ] F} {c : Space n}
    (first : Covers ((lattice n (B+1)).map p.toAddMonoidHom) (p '' Relaxation.body q B) (1/2))
    (fiber : Covers (restricted (lattice n (B+1)) (LinearMap.ker p))
      (slice (Relaxation.body q B) (LinearMap.ker p) c) (1/2)) :
    Certified children q B t true :=
  relaxed_yes children t (halves (Relaxation.convex q B) first fiber) zero_le_one le_rfl

/-- The nested acceptance rule takes any completed flag with a total
scale at most one, including the finite dyadic schedule. -/
theorem nested (children : T → List T) (t : T)
    (chain : Compose.Flag (lattice n B) (QueryBody.body q B) ⊥ u) (h₁ : u ≤ 1) :
    Certified children q B t true :=
  query_yes children t (chain.full (QueryBody.convex q B)) chain.nonneg h₁

theorem nested_relaxed (children : T → List T) (t : T)
    (chain : Compose.Flag (lattice n (B+1)) (Relaxation.body q B) ⊥ u) (h₁ : u ≤ 1) :
    Certified children q B t true :=
  relaxed_yes children t (chain.full (Relaxation.convex q B)) chain.nonneg h₁

end IPGeometry.Acceptance
