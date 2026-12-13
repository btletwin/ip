import IPGeometry.DualMove
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# The range of a symmetric map with lattice-generated kernel

Intersect the ambient space with one integral linear constraint at a
time. At each step elimination with an integral pivot keeps the new
generators in the dual lattice. This works for arbitrary dual bases.
-/

open IPGeometry.Forms IPGeometry.TorusGrid IPGeometry.DualMove
open scoped Matrix
noncomputable section
namespace IPGeometry.RangeSpan

variable {m : ℕ} {d e : Basis m}

/-- Annihilator for the coordinate pairing. -/
def annihilator (S : Set (Vec m)) : Submodule ℝ (Vec m) where
  carrier := {y | ∀ x ∈ S, y ⬝ᵥ x = 0}
  zero_mem' x _ := zero_dotProduct _
  add_mem' ha hb x hx := by rw [add_dotProduct, ha x hx, hb x hx, add_zero]
  smul_mem' c y hy x hx := by rw [smul_dotProduct, hy x hx, smul_zero]

theorem ann_singleton {x y : Vec m} :
    y ∈ annihilator {x} ↔ y ⬝ᵥ x = 0 := by
  change (∀ z ∈ ({x} : Set (Vec m)), y ⬝ᵥ z = 0) ↔ _
  simp

theorem ann_insert (x : Vec m) (S : Set (Vec m)) :
    annihilator (insert x S) = annihilator S ⊓ annihilator {x} := by
  ext y
  rw [Submodule.mem_inf, ann_singleton]
  change (∀ z ∈ insert x S, y ⬝ᵥ z = 0) ↔ (∀ z ∈ S, y ⬝ᵥ z = 0) ∧ _
  simp [and_comm]

theorem ann_span (S : Set (Vec m)) :
    annihilator (Submodule.span ℝ S : Set (Vec m)) = annihilator S := by
  ext y
  constructor
  · exact fun hy x hx => hy x (Submodule.subset_span hx)
  · intro hy x hx
    have h : Submodule.span ℝ S ≤ annihilator {y} := by
      refine Submodule.span_le.mpr fun z hz => ann_singleton.mpr ?_
      rw [dotProduct_comm, hy z hz]
    rw [dotProduct_comm]
    exact ann_singleton.mp (h hx)

def Generated (d : Basis m) (V : Submodule ℝ (Vec m)) : Prop :=
  V = Submodule.span ℝ {v | v ∈ lattice d ∧ v ∈ V}

theorem generated_top (d : Basis m) : Generated d ⊤ := by
  refine le_antisymm ?_ le_top
  refine d.span_eq.symm.le.trans (Submodule.span_mono ?_)
  rintro _ ⟨i,rfl⟩
  refine ⟨(mem_lattice d).mpr ⟨Pi.single i 1, ?_⟩, Submodule.mem_top⟩
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

/-- Eliminate one pairing without division, preserving the integral lattice. -/
private def eliminate (x w : Vec m) : Vec m →ₗ[ℝ] Vec m where
  toFun y := (w ⬝ᵥ x) • y - (y ⬝ᵥ x) • w
  map_add' y z := by rw [add_dotProduct, smul_add, add_smul, add_sub_add_comm]
  map_smul' c y := by
    rw [RingHom.id_apply, smul_dotProduct, smul_sub, smul_comm (w ⬝ᵥ x) c, smul_assoc]

theorem Generated.cut (hd : Dual d e) {V : Submodule ℝ (Vec m)} (hV : Generated d V)
    {x : Vec m} (hx : x ∈ lattice e) : Generated d (V ⊓ annihilator {x}) := by
  let W := V ⊓ annihilator {x}
  let U := Submodule.span ℝ {v | v ∈ lattice d ∧ v ∈ W}
  change W = U
  refine le_antisymm ?_ (Submodule.span_le.mpr fun _ h => h.2)
  by_cases h : ∃ w, w ∈ lattice d ∧ w ∈ V ∧ w ⬝ᵥ x ≠ 0
  · obtain ⟨w,hw,hwV,hn⟩ := h
    have hu : V ≤ U.comap (eliminate x w) := by
      refine hV.le.trans (Submodule.span_le.mpr ?_)
      rintro y ⟨hy,hyV⟩
      change (w ⬝ᵥ x) • y - (y ⬝ᵥ x) • w ∈ U
      refine Submodule.subset_span ⟨?_, V.sub_mem (V.smul_mem _ hyV) (V.smul_mem _ hwV),
        ann_singleton.mpr ?_⟩
      · obtain ⟨a,ha⟩ := (dual_lattice hd x).mp hx w hw
        obtain ⟨b,hb⟩ := (dual_lattice hd x).mp hx y hy
        rw [ha, hb, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
        exact (lattice d).sub_mem (zsmul_mem hy _) (zsmul_mem hw _)
      · rw [sub_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul,
          mul_comm, sub_self]
    intro y hy
    have hey : (w ⬝ᵥ x) • y - (y ⬝ᵥ x) • w ∈ U := hu hy.1
    rw [ann_singleton.mp hy.2, zero_smul, sub_zero] at hey
    exact (U.smul_mem_iff hn).mp hey
  · refine (show W ≤ V from inf_le_left).trans (hV.le.trans (Submodule.span_le.mpr ?_))
    rintro y ⟨hy,hyV⟩
    exact Submodule.subset_span ⟨hy,hyV,
      ann_singleton.mpr (Classical.byContradiction fun hne => h ⟨y,hy,hyV,hne⟩)⟩

theorem generated_ann_finset (hd : Dual d e) (s : Finset (Vec m))
    (hs : (s : Set (Vec m)) ⊆ lattice e) : Generated d (annihilator s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty, show annihilator (∅ : Set (Vec m)) = ⊤ by
      ext y
      simp [annihilator]]
    exact generated_top d
  | @insert x s _ ih =>
    rw [Finset.coe_insert, ann_insert]
    rw [Finset.coe_insert] at hs
    exact (ih (fun _ hy => hs (Set.mem_insert_of_mem _ hy))).cut hd (hs (Set.mem_insert _ _))

theorem generated_ann (hd : Dual d e) (S : Set (Vec m)) (hS : S ⊆ lattice e) :
    Generated d (annihilator S) := by
  obtain ⟨s,hs,_,he,_⟩ := Submodule.exists_finset_span_eq_linearIndepOn ℝ S
  rw [← ann_span S, ← he, ann_span]
  exact generated_ann_finset hd s (hs.trans hS)

/-- Symmetry and rank-nullity identify the annihilator of the kernel. -/
theorem range_eq_ann (L : Vec m →ₗ[ℝ] Vec m)
    (hs : ∀ v x, L v ⬝ᵥ x = L x ⬝ᵥ v) :
    LinearMap.range L = annihilator (LinearMap.ker L : Set (Vec m)) := by
  have hle : LinearMap.range L ≤ annihilator (LinearMap.ker L : Set (Vec m)) := by
    rintro _ ⟨v,rfl⟩ x hx
    rw [hs, show L x = 0 from hx, zero_dotProduct]
  have hdis : Disjoint (LinearMap.range L) (LinearMap.ker L) := by
    exact Submodule.disjoint_def.mpr fun v hv hv' => dotProduct_self_eq_zero.mp (hle hv v hv')
  have htop := Submodule.eq_top_of_disjoint _ _ L.finrank_range_add_finrank_ker.ge hdis
  refine le_antisymm hle ?_
  intro v hv
  have hh : v ∈ LinearMap.range L ⊔ LinearMap.ker L := htop.symm ▸ Submodule.mem_top
  obtain ⟨w,hw,z,hz,he⟩ := Submodule.mem_sup.mp hh
  have hzero : z = 0 := by
    apply dotProduct_self_eq_zero.mp
    have h := hv z hz
    rw [← he, add_dotProduct, hle hw z hz, zero_add] at h
    exact h
  rw [← he, hzero, add_zero]
  exact hw

theorem range_span (hd : Dual d e) (L : Vec m →ₗ[ℝ] Vec m)
    (hs : ∀ v x, L v ⬝ᵥ x = L x ⬝ᵥ v)
    (hk : LinearMap.ker L = Submodule.span ℝ {x | x ∈ lattice e ∧ L x = 0}) :
    LinearMap.range L =
      Submodule.span ℝ {y | y ∈ lattice d ∧ y ∈ LinearMap.range L} := by
  change Generated d (LinearMap.range L)
  rw [range_eq_ann L hs, hk, ann_span]
  exact generated_ann hd _ (fun _ h => h.1)

end IPGeometry.RangeSpan
