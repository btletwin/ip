import IPGeometry.Voronoi
import IPGeometry.CharacterLower

/-!
# Short generators from the uniform cell

A lower bound on lattice length puts a small cube inside the cell.
Conversely, an outer cube bounds the length needed to span the ambient
space. A nonzero functional vanishing on every short vector would
supply a point of the cell outside the outer cube.
-/

open Finset IPGeometry.TorusGrid
open scoped Matrix
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

private theorem energy_box {R : ℝ} {x : Vec m} (h : ∀ i, |x i| ≤ R) :
    energy x ≤ (m:ℝ)*R^2 := by
  have hh (i : Fin m) : x i ^ 2 ≤ R^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h i) 2
  simpa [energy] using sum_le_sum (s := univ) (fun i _ => hh i)

private theorem displacement_energy (x y : Vec m) :
    energy y ≤ 2 * energy x + 2 * energy (x-y) := by
  simp only [energy, mul_sum, ← sum_add_distrib, Pi.sub_apply]
  exact sum_le_sum fun i _ => by nlinarith only [sq_nonneg (2*x i-y i)]

theorem uniform_cube (hm : 0 < m) (hmin : ∀ y ∈ lattice e, y ≠ 0 → 1 ≤ energy y) :
    Set.Icc (fun _ => -(1/(2*(m:ℝ)))) (fun _ => 1/(2*(m:ℝ))) ⊆ cell e (uniform m) := by
  intro x hx y hy
  rcases eq_or_ne y 0 with he | he
  · rw [he, sub_zero]
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hx' : energy x ≤ 1/4 := by
    refine (energy_box (R := 1/(2*(m:ℝ))) (x := x)
      (fun i => abs_le.mpr ⟨hx.1 i,hx.2 i⟩)).trans ?_
    field_simp
    nlinarith
  rw [eval_uniform, eval_uniform]
  exact div_le_div_of_nonneg_right (by
    linarith only [displacement_energy x y, hmin y hy he, hx']) (by positivity)

private theorem functional_vector (f : Vec m →ₗ[ℝ] ℝ) (hf : f ≠ 0) :
    ∃ v : Vec m, v ≠ 0 ∧ ∀ y, v ⬝ᵥ y = f y := by
  let v := fun i : Fin m => f (Pi.single i 1)
  have hv (y : Vec m) : v ⬝ᵥ y = f y := by
    have hy : y = ∑ i, y i • (Pi.single i (1 : ℝ) : Vec m) := by
      funext j
      simp [sum_apply, Pi.single_apply]
    conv_rhs => rw [hy, map_sum]
    unfold dotProduct v
    exact sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul, mul_comm]
  refine ⟨v, ?_, hv⟩
  intro h
  apply hf
  apply LinearMap.ext
  intro y
  rw [← hv, h, zero_dotProduct]
  rfl

private theorem energy_orthogonal (x y : Vec m) (h : x ⬝ᵥ y = 0) :
    energy x ≤ energy (x-y) := by
  have he : energy (x-y) = energy x - 2*(x ⬝ᵥ y) + energy y := by
    simp only [energy, dotProduct, Pi.sub_apply, mul_sum, ← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [he, h, mul_zero, sub_zero]
  exact le_add_of_nonneg_right (sum_nonneg fun i _ => sq_nonneg _)

theorem uniform_span (hm : 0 < m) {R : ℝ} (hr : 0 < R)
    (hbound : ∀ x ∈ cell e (uniform m), ∀ i, |x i| ≤ R) :
    Submodule.span ℝ {x | x ∈ lattice e ∧ energy x ≤ 16*(m:ℝ)*R^2} = ⊤ := by
  by_contra hn
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr hn)
  obtain ⟨v,hv,hrep⟩ := functional_vector f hf
  let t := (2*R)/‖v‖
  let x := t • v
  have hv' : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hx : ‖x‖ = 2*R := by
    rw [show x = t • v from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_pos (show 0 < t by unfold t; positivity)]
    exact div_mul_cancel₀ _ hv'.ne'
  have hb : energy x ≤ (m:ℝ)*(2*R)^2 := by
    apply energy_box
    intro i
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm x i).trans_eq hx
  have hc : x ∈ cell e (uniform m) := by
    intro y hy
    rw [eval_uniform,eval_uniform]
    apply div_le_div_of_nonneg_right _ (Nat.cast_pos.mpr hm).le
    by_contra! hlt
    have he : energy y ≤ 16*(m:ℝ)*R^2 := by
      linarith only [displacement_energy x y, hlt, hb]
    have hfy : f y = 0 := hker (Submodule.subset_span ⟨hy,he⟩)
    have hxy : x ⬝ᵥ y = 0 := by
      rw [show x = t • v from rfl, smul_dotProduct, hrep, hfy, smul_zero]
    exact hlt.not_ge (energy_orthogonal x y hxy)
  have hu : ‖x‖ ≤ R :=
    (pi_norm_le_iff_of_nonneg hr.le).mpr fun i => by
      rw [Real.norm_eq_abs]
      exact hbound x hc i
  linarith only [hx, hu, hr]

end IPGeometry.Forms
