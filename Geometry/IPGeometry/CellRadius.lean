import IPGeometry.Forms
import Mathlib.Analysis.Convex.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Radius from an inscribed cube and volume

Translate cubes of side r along the first half of the segment from the
origin to x. Convexity keeps them in K. A coordinate displacement of 2r
between consecutive centers ensures disjointness, so their combined volume
bounds the length of that coordinate of x.
-/

open MeasureTheory
open scoped Function
noncomputable section
namespace IPGeometry.Forms

variable {m : ℕ} {K : Set (Vec m)} {r : ℝ} {x : Vec m}

private def sliceCube (x : Vec m) (r a : ℝ) :=
  Set.Icc (fun j => a * x j - r / 2) (fun j => a * x j + r / 2)

private theorem sliceCube_volume (hr : 0 < r) (x : Vec m) (a : ℝ) :
    volume.real (sliceCube x r a) = r ^ m := by
  have h (j : Fin m) : a * x j + r / 2 - (a * x j - r / 2) = r := by ring
  simp only [measureReal_def, sliceCube, Real.volume_Icc_pi, h, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow, ENNReal.toReal_ofReal hr.le]

private theorem sliceCube_subset (hr : 0 < r) (hv : Convex ℝ K)
    (hbox : Set.Icc (fun _ => -r) (fun _ => r) ⊆ K) (hx : x ∈ K)
    {a : ℝ} (ha : 0 ≤ a) (hu : a ≤ 1/2) : sliceCube x r a ⊆ K := by
  intro y hy
  let z : Vec m := fun j => (y j - a * x j) / (1-a)
  have hp : 0 < 1-a := by linarith
  have hw : r/2 ≤ (1-a)*r := by nlinarith
  have hz : z ∈ K := by
    apply hbox
    constructor
    · intro j
      change -r ≤ (y j - a * x j) / (1-a)
      rw [le_div_iff₀ hp]
      linarith only [hw, hy.1 j]
    · intro j
      change (y j - a * x j) / (1-a) ≤ r
      rw [div_le_iff₀ hp]
      linarith only [hw, hy.2 j]
  have he : a • x + (1-a) • z = y := by
    funext j
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, z]
    rw [mul_div_cancel₀ _ hp.ne']
    ring
  exact he ▸ hv hx hz ha hp.le (by ring)

private theorem sliceCube_disjoint {a b : ℝ} (i : Fin m)
    (h : r < |(a-b)*x i|) : Disjoint (sliceCube x r a) (sliceCube x r b) := by
  rw [Set.disjoint_left]
  intro y hy hz
  apply h.not_ge
  exact abs_le.mpr ⟨by linarith only [hy.2 i, hz.1 i],by linarith only [hy.1 i,hz.2 i]⟩

/-- The segment packing includes a cube at the origin, so the estimate needs
no additive rounding term. -/
theorem cube_radius_mul (hr : 0 < r) (hc : IsCompact K) (hv : Convex ℝ K)
    (hbox : Set.Icc (fun _ => -r) (fun _ => r) ⊆ K)
    (hx : x ∈ K) (i : Fin m) : |x i| ≤ 4 * r * (volume.real K / r^m) := by
  rcases (abs_nonneg (x i)).eq_or_lt with hz | hp
  · rw [← hz]
    exact mul_nonneg (by positivity) (div_nonneg measureReal_nonneg (by positivity))
  let N := ⌊|x i| / (4*r)⌋₊
  let a (j : Fin (N+1)) : ℝ := (j.val:ℝ) * (2*r) / |x i|
  let S (j : Fin (N+1)) := sliceCube x r (a j)
  have hsub (j : Fin (N+1)) : S j ⊆ K := by
    have hj : (j.val:ℝ) ≤ N := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    have hm := (le_div_iff₀ (by positivity : 0 < 4*r)).mp
      (hj.trans (Nat.floor_le (by positivity : 0 ≤ |x i| / (4*r))))
    apply sliceCube_subset hr hv hbox hx
    · unfold a
      positivity
    · unfold a
      rw [div_le_iff₀ hp]
      linarith only [hm]
  have hdis : Pairwise (Disjoint on S) := by
    intro j k hjk
    apply sliceCube_disjoint i
    have hsep : (1:ℝ) ≤ |(j.val:ℝ)-k.val| := by
      rcases lt_or_gt_of_ne hjk with h|h
      · have h' : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast (show j.val+1 ≤ k.val from h)
        exact (show (1:ℝ) ≤ -((j.val:ℝ)-k.val) by linarith).trans (neg_le_abs _)
      · have h' : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show k.val+1 ≤ j.val from h)
        exact (show (1:ℝ) ≤ (j.val:ℝ)-k.val by linarith).trans (le_abs_self _)
    have he : a j - a k = ((j.val:ℝ)-k.val) * (2*r) / |x i| := by
      unfold a
      ring
    rw [abs_mul, he, abs_div, abs_abs, div_mul_cancel₀ _ hp.ne', abs_mul,
      abs_of_pos (by positivity : 0 < 2*r)]
    exact (by linarith only [hr] : r < 2*r).trans_le
      (le_mul_of_one_le_left (by positivity) hsep)
  have hmeasure : volume.real (⋃ j, S j) = ((N:ℝ)+1) * r^m := by
    rw [measureReal_iUnion_fintype hdis (fun _ => measurableSet_Icc)
      (fun j => ne_of_lt ((measure_mono (hsub j)).trans_lt hc.measure_lt_top))]
    simp [S, sliceCube_volume hr]
  have hN : (N:ℝ)+1 ≤ volume.real K / r^m := by
    rw [le_div_iff₀ (by positivity), ← hmeasure]
    exact measureReal_mono (Set.iUnion_subset hsub) hc.measure_lt_top.ne
  rw [← div_le_iff₀' (by positivity)]
  exact (Nat.lt_floor_add_one _).le.trans hN

theorem cube_radius (hr : 0 < r) (hc : IsCompact K) (hv : Convex ℝ K)
    (hbox : Set.Icc (fun _ => -r) (fun _ => r) ⊆ K)
    (hx : x ∈ K) (i : Fin m) : |x i| ≤ 4 * r * (volume.real K / r^m + 1) :=
  (cube_radius_mul hr hc hv hbox hx i).trans
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity))

end IPGeometry.Forms
