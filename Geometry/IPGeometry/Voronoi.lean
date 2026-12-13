import IPGeometry.Deflation
import Mathlib.Algebra.Module.ZLattice.Basic

/-!
# Voronoi cells of trace-one quadratic forms

A distinct pair of possible closest vectors ties only on a proper
affine hyperplane. The lattice is countable, so almost every target
has a unique closest vector. Closed cells therefore give measurable
fundamental domains without an extra boundary convention.
-/

open MeasureTheory IPGeometry.TorusGrid
open scoped Matrix Pointwise
noncomputable section
namespace IPGeometry.Forms

variable {m d : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m)) {Q : Mat m}

def cell (Q : Mat m) : Set (Vec m) :=
  {x | ∀ y ∈ lattice e, eval Q x ≤ eval Q (x - y)}

theorem cell_iff (hq : Traced Q) {x : Vec m} :
    x ∈ cell e Q ↔ distanceSq (lattice e) Q x = eval Q x := by
  constructor
  · intro hx
    exact le_antisymm (distanceSq_self hq _ _) (le_ciInf fun y => hx y.val y.property)
  · intro h y hy
    exact h.ge.trans (distanceSq_le hq _ _ ⟨y,hy⟩)

theorem cell_sub_iff (hq : Traced Q) {x y : Vec m} (hy : y ∈ lattice e) :
    x - y ∈ cell e Q ↔ distanceSq (lattice e) Q x = eval Q (x - y) := by
  rw [cell_iff e hq, sub_eq_add_neg, distanceSq_shift hq x ((lattice e).neg_mem hy)]

theorem cell_closed (Q : Mat m) : IsClosed (cell e Q) := by
  have hc : Continuous (eval Q) := by
    unfold eval
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      (continuous_const.mul (continuous_apply i)).mul (continuous_apply j)
  rw [cell, Set.setOf_forall]
  refine isClosed_iInter fun y => ?_
  rw [Set.setOf_forall]
  exact isClosed_iInter fun _ => isClosed_le hc (hc.comp (continuous_id.sub continuous_const))

theorem eval_sub (hq : Traced Q) (x y : Vec m) :
    eval Q (x-y) = eval Q x - 2 * (action Q y ⬝ᵥ x) + eval Q y := by
  have h := eval_line hq x y (-1)
  rw [neg_one_smul, ← sub_eq_add_neg] at h
  rw [h]
  ring

theorem cell_halfspace (hq : Traced Q) {x : Vec m} :
    x ∈ cell e Q ↔ ∀ y ∈ lattice e, 2 * (action Q y ⬝ᵥ x) ≤ eval Q y := by
  unfold cell
  simp only [Set.mem_setOf_eq, eval_sub hq]
  exact forall_congr' fun _ => forall_congr' fun _ => by constructor <;> intro h <;> linarith

theorem cell_convex (hq : Traced Q) : Convex ℝ (cell e Q) := by
  intro x hx z hz a b ha hb hab
  apply (cell_halfspace e hq).mpr
  intro y hy
  have h := add_le_add (mul_le_mul_of_nonneg_left ((cell_halfspace e hq).mp hx y hy) ha)
    (mul_le_mul_of_nonneg_left ((cell_halfspace e hq).mp hz y hy) hb)
  rw [← add_mul, hab, one_mul] at h
  rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
  linarith only [h]

theorem cell_symmetric (hq : Traced Q) : -(cell e Q) = cell e Q := by
  ext x
  change -x ∈ cell e Q ↔ _
  rw [cell_iff e hq, cell_iff e hq, distanceSq_neg hq]
  simp [eval]

theorem cell_cover (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) (x : Vec m) :
    ∃ y ∈ lattice e, x - y ∈ cell e Q := by
  obtain ⟨y,hy⟩ := nearest_exists (lattice e) hm hd (lattice_closed e) hq x
  exact ⟨_, y.property, (cell_sub_iff e hq.toTraced y.property).mpr hy⟩

/-- The perpendicular bisector in the metric of the quadratic form. -/
def bisector (Q : Mat m) (y z : Vec m) : AffineSubspace ℝ (Vec m) where
  carrier := {x | action Q (y-z) ⬝ᵥ x = (eval Q y - eval Q z)/2}
  smul_vsub_vadd_mem c x u w hx hu hw := by
    simp only [Set.mem_setOf_eq, vsub_eq_sub, vadd_eq_add] at *
    rw [dotProduct_add, dotProduct_smul, dotProduct_sub, hx, hu, hw, sub_self,
      smul_zero, zero_add]

theorem bisector_iff (hq : Traced Q) {x y z : Vec m} :
    x ∈ bisector Q y z ↔ eval Q (x-y) = eval Q (x-z) := by
  change action Q (y-z) ⬝ᵥ x = (eval Q y - eval Q z)/2 ↔ _
  rw [map_sub, sub_dotProduct, eval_sub hq, eval_sub hq]
  constructor <;> intro h <;> linarith

theorem tie_null (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q)
    {y z : Vec m} (hyz : y ≠ z) :
    volume {x | eval Q (x-y) = eval Q (x-z)} = 0 := by
  have he : {x | eval Q (x-y) = eval Q (x-z)} = (bisector Q y z : Set (Vec m)) :=
    Set.ext fun _ => (bisector_iff hq.toTraced).symm
  rw [he]
  apply Measure.addHaar_affineSubspace
  intro h
  have hy : y ∈ bisector Q y z := by rw [h]; exact AffineSubspace.mem_top _ _ _
  have hc := (bisector_iff hq.toTraced).mp hy
  obtain ⟨T,ht⟩ := realize hm hd hq
  rw [sub_self, ← ht, ← ht, map_zero, norm_zero, zero_pow (by decide : 2 ≠ 0)] at hc
  exact hyz (T.injective (sub_eq_zero.mp (by
    rw [← map_sub]
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hc.symm))))

theorem ae_no_ties (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) :
    ∀ᵐ x ∂volume, ∀ y z : lattice e, eval Q (x-y.val) = eval Q (x-z.val) → y = z := by
  letI : Countable (lattice e) := (Set.countable_range (vector e)).to_subtype
  refine ae_all_iff.mpr fun y => ae_all_iff.mpr fun z => ?_
  rcases eq_or_ne y z with h | h
  · exact Filter.Eventually.of_forall fun _ _ => h
  rw [ae_iff]
  exact measure_mono_null (fun _ hx => Classical.byContradiction fun hn => hx
    (fun he => (hn he).elim)) (tie_null hm hd hq (show y.val ≠ z.val from
      fun he => h (Subtype.ext he)))

theorem ae_unique_nearest (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) :
    ∀ᵐ x ∂volume, ∃! y : lattice e, distanceSq (lattice e) Q x = eval Q (x - y.val) := by
  filter_upwards [ae_no_ties e hm hd hq] with x hx
  obtain ⟨y,hy⟩ := nearest_exists (lattice e) hm hd (lattice_closed e) hq x
  exact ⟨y,hy, fun z hz => hx z y (hz.symm.trans hy)⟩

theorem cell_strict_ae (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) :
    ∀ᵐ x ∂volume.restrict (cell e Q),
      ∀ y ∈ lattice e, y ≠ 0 → eval Q x < eval Q (x-y) := by
  filter_upwards [ae_restrict_of_ae (ae_no_ties e hm hd hq),
    ae_restrict_mem (cell_closed e Q).measurableSet] with x hno hx
  intro y hy hne
  refine lt_of_le_of_ne (hx y hy) ?_
  intro he
  have h0 : (⟨y,hy⟩ : lattice e) = 0 := by
    apply hno
    change eval Q (x-y) = eval Q (x-0)
    rw [sub_zero, he]
  exact hne (congrArg Subtype.val h0)

theorem cell_aedisjoint (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q)
    {y z : lattice e} (hyz : y ≠ z) :
    AEDisjoint volume (y +ᵥ cell e Q) (z +ᵥ cell e Q) := by
  have hmem {x : Vec m} {t : lattice e} (hx : x ∈ t +ᵥ cell e Q) :
      distanceSq (lattice e) Q x = eval Q (x - t.val) := by
    apply (cell_sub_iff e hq.toTraced t.property).mp
    obtain ⟨u,hu,he⟩ := hx
    change t.val + u = x at he
    rw [← he, add_sub_cancel_left]
    exact hu
  exact measure_mono_null (fun _ hx => (hmem hx.1).symm.trans (hmem hx.2))
    (tie_null hm hd hq (show y.val ≠ z.val from fun he => hyz (Subtype.ext he)))

theorem cell_fundamental (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) :
    IsAddFundamentalDomain (lattice e) (cell e Q) volume := by
  refine ⟨(cell_closed e Q).measurableSet.nullMeasurableSet, ?_,
    fun _ _ h => cell_aedisjoint e hm hd hq h⟩
  apply Filter.Eventually.of_forall
  intro x
  obtain ⟨y,hy,hx⟩ := cell_cover e hm hd hq x
  refine ⟨⟨-y,(lattice e).neg_mem hy⟩, ?_⟩
  change -y + x ∈ cell e Q
  rwa [add_comm, ← sub_eq_add_neg]

/-- The Haar mean controls the largest cost of a point in the cell. -/
theorem cell_eval_bound (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q)
    {x : Vec m} (hx : x ∈ cell e Q) : eval Q x ≤ 4 * value e Q := by
  obtain ⟨T,ht⟩ := realize hm hd hq
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := ⟨rfl⟩
  rw [← (cell_iff e hq.toTraced).mp hx,
    metric_cost hq.toTraced _ _ T ht (map_lattice e T),
    ← QuotientAddGroup.norm_mk, value_eq_Haar e T ht (haar (e.map T)) hq.toTraced]
  exact haar_range _ _

theorem cell_compact (hm : 0 < m) (hd : 0 < d) (hq : Regular d Q) :
    IsCompact (cell e Q) := by
  let r := √((d:ℝ)*m * (4*value e Q))
  refine (isCompact_Icc (a := fun _ => -r) (b := fun _ => r)).of_isClosed_subset
    (cell_closed e Q) ?_
  intro x hx
  have h := (div_le_iff₀' (by positivity : 0 < (d:ℝ)*m)).mp
    ((hq.lower x).trans (cell_eval_bound e hm hd hq hx))
  have coord (i : Fin m) : |x i| ≤ r :=
    Real.abs_le_sqrt ((Finset.single_le_sum (f := fun j => x j ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ i)).trans h)
  exact ⟨fun i => (abs_le.mp (coord i)).1, fun i => (abs_le.mp (coord i)).2⟩

end IPGeometry.Forms
