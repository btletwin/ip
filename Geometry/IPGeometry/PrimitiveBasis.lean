import IP.LatticeFiber
import IP.Rational
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.NormNum

/-!
# Computing a primitive basis from integer generators

In coordinates of the ambient lattice, saturate a list of generators by
taking two integer annihilators. Rational separation and exact denominator
clearing identify the output with every integer point in the rational span.
-/

namespace IPGeometry.PrimitiveBasis

open IP IP.LatticeFiber Finset
variable {n k : ℕ}

def rational (x : Point n) : Fin n → ℚ := fun i => x i

def span (a : List (Point n)) := Submodule.span ℚ (rational '' {x | x ∈ a})

private def form (u : Point n) : (Fin n → ℚ) →ₗ[ℚ] ℚ :=
  ∑ i, (u i : ℚ) • LinearMap.proj i

private theorem form_apply (u x : Point n) : form u (rational x) = (dot u x : ℚ) := by
  simp [form, rational, dot, List.finRange, List.map_ofFn, List.sum_ofFn]

private theorem combination (c : LatticeSearch.Basis k n) (y : Point k) (x : Point n) :
    dot (LatticeSearch.combine c y) x = dot (fun i => dot (c i) x) y := by
  simp only [dot, LatticeSearch.combine, List.finRange, List.map_ofFn, List.sum_ofFn,
    Function.comp_apply, sum_mul, mul_assoc]
  rw [sum_comm]
  simp only [mul_comm]

private theorem integer_annihilator (a : List (Point n)) (x : Point n) :
    Perp (List.ofFn (kernelBasis a).columns) x ↔ ∀ u, Perp a u → dot u x = 0 := by
  let K := kernelBasis a
  have unitCol (i : Fin K.rank) : LatticeSearch.combine K.columns (LatticeSearch.unit i) = K.columns i := by
    funext j
    exact LatticeSearch.dot_unit _ _
  constructor
  · intro h u hu
    obtain ⟨y,rfl⟩ := (K.spans _).mp hu
    rw [combination]
    have hz : (fun i => dot (K.columns i) x) = fun _ => 0 :=
      funext fun i => h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [hz]
    simp [dot, List.finRange, List.map_ofFn, List.sum_ofFn]
  · intro h v hv
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hv
    exact h _ ((K.spans _).mpr ⟨_,unitCol i⟩)

private theorem expand (f : Module.Dual ℚ (Fin n → ℚ)) (x : Point n) :
    Rational.value (fun i => f (Pi.single i 1)) x = f (rational x) := by
  have hx : rational x = ∑ i, (x i : ℚ) • (Pi.single i 1 : Fin n → ℚ) := by
    ext j
    simp [rational, Finset.sum_apply, Pi.single_apply, apply_ite]
  rw [hx, map_sum]
  simp [Rational.value, List.finRange, List.map_ofFn, List.sum_ofFn, mul_comm]

/-- The returned independent integer columns generate exactly the ambient
lattice points in the rational span, including for a dependent or empty input. -/
theorem saturation_iff (a : List (Point n)) (x : Point n) :
    (∃ y, LatticeSearch.combine (saturation a).columns y = x) ↔ rational x ∈ span a := by
  rw [← (saturation a).spans, integer_annihilator]
  constructor
  · intro h
    apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (span a) _).mp
    intro f hf
    let c := fun i => f (Pi.single i 1)
    let u := Rational.objective c
    have eval (v : Point n) : (dot u v : ℚ) = (Rational.factor c 0 : ℚ) * f (rational v) := by
      rw [show u = _ from rfl, Rational.objective_value, expand]
    have hu : Perp a u := by
      intro v hv
      have hz : f (rational v) = 0 :=
        ((Submodule.mem_dualAnnihilator f).mp hf) _ (Submodule.subset_span ⟨v,hv,rfl⟩)
      have hh := eval v
      rw [hz, mul_zero, Int.cast_eq_zero] at hh
      rwa [LatticeSearch.dot_swap]
    have he := eval x
    rw [h u hu, Int.cast_zero] at he
    exact (mul_eq_zero.mp he.symm).resolve_left (Rational.factor_pos c 0).ne'
  · intro hx u hu
    have sub : span a ≤ LinearMap.ker (form u) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change form u (rational v) = 0
      rw [form_apply, LatticeSearch.dot_swap, hu v hv, Int.cast_zero]
    have hz : form u (rational x) = 0 := sub hx
    rwa [form_apply, Int.cast_eq_zero] at hz

def realVector (x : Point n) : Fin n → ℝ := fun i => x i

/-- Saturation in the Euclidean formulation of the manuscripts. An integer
point belongs to the *real* span exactly when it has integral coordinates
in the computed basis. -/
theorem saturation_real_iff (a : List (Point n)) (x : Point n) :
    (∃ y, LatticeSearch.combine (saturation a).columns y = x) ↔
      realVector x ∈ Submodule.span ℝ (realVector '' {v | v ∈ a}) := by
  let S := Submodule.span ℝ (realVector '' {v | v ∈ a})
  let extend : (Fin n → ℚ) →ₗ[ℚ] (Fin n → ℝ) := {
    toFun := fun q i => q i
    map_add' := fun q r => by ext i; simp
    map_smul' := fun t q => by ext i; simp [Rat.smul_def] }
  have he (v : Point n) : extend (rational v) = realVector v := by
    ext i
    simp [extend, rational, realVector]
  constructor
  · intro h
    have sub : span a ≤ (S.restrictScalars ℚ).comap extend := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change extend (rational v) ∈ S
      rw [he]
      exact Submodule.subset_span ⟨v,hv,rfl⟩
    exact he x ▸ (sub ((saturation_iff a x).mp h))
  · rw [← (saturation a).spans, integer_annihilator]
    intro hx u hu
    let f : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ i, (u i : ℝ) • LinearMap.proj i
    have hf (v : Point n) : f (realVector v) = (dot u v : ℝ) := by
      simp [f, realVector, dot, List.finRange, List.map_ofFn, List.sum_ofFn]
    have sub : S ≤ LinearMap.ker f := by
      apply Submodule.span_le.mpr
      rintro _ ⟨v,hv,rfl⟩
      change f (realVector v) = 0
      rw [hf, LatticeSearch.dot_swap, hu v hv, Int.cast_zero]
    have hz : f (realVector x) = 0 := sub hx
    rwa [hf, Int.cast_eq_zero] at hz

end IPGeometry.PrimitiveBasis
