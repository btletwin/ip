import IPGeometry.ResidualCost
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Group.Quotient

/-!
# Realizing a regularized quadratic form as a Euclidean norm

Construct the inner product on the original vector space and use an
orthonormal basis for that product. Passing to a quotient sends squared
closest-vector costs to squared norms on a compact torus.
-/

noncomputable section
namespace IPGeometry.Forms

variable {m d : ℕ} {Q : Mat m}

private def core (hm : 0 < m) (hd : 0 < d) (h : Regular d Q) :
    InnerProductSpace.Core ℝ (Vec m) where
  inner x y := ∑ i, ∑ j, Q i j * x i * y j
  conj_inner_symm x y := by
    simp only [starRingEnd_apply, star_trivial]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [h.symmetric j i]
    ring
  re_inner_nonneg x := h.positive x
  add_left x y z := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  smul_left x y a := by
    simp only [starRingEnd_apply, star_trivial, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  definite x he := by
    have hn := h.lower x
    change eval Q x = 0 at he
    rw [he, div_le_iff₀ (by positivity), zero_mul] at hn
    funext i
    have hx : x i ^ 2 ≤ energy x := Finset.single_le_sum
      (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i)
    exact sq_eq_zero_iff.mp (le_antisymm (hx.trans hn) (sq_nonneg _))

private theorem factor_of_core {V : Type} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (c : InnerProductSpace.Core ℝ V)
    (hr : Module.finrank ℝ V = m) :
    ∃ T : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m), ∀ x, ‖T x‖^2 = c.inner x x := by
  letI : InnerProductSpace.Core ℝ V := c
  letI : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  letI : InnerProductSpace ℝ V := InnerProductSpace.ofCore c
  let b := (stdOrthonormalBasis ℝ V).reindex (finCongr hr)
  refine ⟨b.repr.toLinearEquiv,fun x => ?_⟩
  change ‖b.repr x‖ ^ 2 = _
  rw [b.repr.norm_map]
  exact Real.sq_sqrt (show 0 ≤ c.inner x x from c.re_inner_nonneg x)

theorem realize (hm : 0 < m) (hd : 0 < d) (h : Regular d Q) :
    ∃ T : Vec m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m), ∀ x, ‖T x‖^2 = eval Q x :=
  factor_of_core (core hm hd h) (by simp [Vec])

theorem metric_cost (h : Traced Q) (M : AddSubgroup (Vec m))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : AddSubgroup E) (T : Vec m ≃ₗ[ℝ] E) (ht : ∀ x, ‖T x‖^2 = eval Q x)
    (hl : ∀ z, z ∈ L ↔ ∃ y ∈ M, T y = z) (x : Vec m) :
    distanceSq M Q x = Metric.infDist (T x) L ^ 2 := by
  apply le_antisymm
  · refine (Real.sqrt_le_iff.mp ?_).2
    apply (Metric.le_infDist (show (L : Set E).Nonempty from ⟨0,L.zero_mem⟩)).mpr
    intro z hz
    obtain ⟨y,hy,rfl⟩ := (hl z).mp hz
    rw [dist_eq_norm, ← map_sub T, Real.sqrt_le_iff]
    exact ⟨norm_nonneg _, (distanceSq_le h M x ⟨y,hy⟩).trans_eq (ht _).symm⟩
  · apply le_ciInf
    intro y
    have hy := (hl (T y.val)).mpr ⟨_,y.property,rfl⟩
    have le := Metric.infDist_le_dist_of_mem (x := T x) (s := (L : Set E)) hy
    rw [dist_eq_norm, ← map_sub T] at le
    exact (pow_le_pow_left₀ Metric.infDist_nonneg le 2).trans_eq (ht _)

end IPGeometry.Forms
