import IPGeometry.ValueBound

/-!
# Lattice inclusions and projected quadratic costs

A surjective real linear map carrying the source lattice into the
target lattice descends to a surjection on tori. Normalized Haar measure
therefore transports exactly. Pointwise comparisons suffice even for
singular forms, including forms pulled back along projections.
-/

open MeasureTheory
noncomputable section
namespace IPGeometry.Forms
open IPGeometry.TorusGrid

variable {m n : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

section Projection
variable (f : Module.Basis (Fin n) ℝ (Vec n)) (P : Vec m →ₗ[ℝ] Vec n)
    (hmap : lattice e ≤ (lattice f).comap P.toAddMonoidHom)

def projectedTorus (hmap : lattice e ≤ (lattice f).comap P.toAddMonoidHom) : (Vec m ⧸ lattice e) →+ (Vec n ⧸ lattice f) :=
  QuotientAddGroup.map _ _ P.toAddMonoidHom hmap

theorem projectedTorus_continuous : Continuous (projectedTorus e f P hmap) := by
  apply (QuotientAddGroup.isQuotientMap_mk (lattice e)).continuous_iff.mpr
  exact QuotientAddGroup.continuous_mk.comp P.continuous_of_finiteDimensional

theorem projectedTorus_surjective (hs : Function.Surjective P) :
    Function.Surjective (projectedTorus e f P hmap) := by
  intro y
  obtain ⟨z, rfl⟩ := QuotientAddGroup.mk'_surjective (lattice f) y
  obtain ⟨x, rfl⟩ := hs z
  exact ⟨QuotientAddGroup.mk' (lattice e) x, rfl⟩

section Integral
variable [MeasurableSpace (Vec m ⧸ lattice e)] [BorelSpace (Vec m ⧸ lattice e)]

theorem value_projected_integral (hs : Function.Surjective P) (hn : 0 < n)
    {R : Mat n} (hR : Traced R) :
    value f R = ∫ z, torusCost f R (projectedTorus e f P hmap z) ∂haar e := by
  letI : MeasurableSpace (Vec n ⧸ lattice f) := borel _
  letI : BorelSpace (Vec n ⧸ lattice f) := ⟨rfl⟩
  have hc := projectedTorus_continuous e f P hmap
  have hs' := projectedTorus_surjective e f P hmap hs
  rw [value_eq_integral f (haar f) hn hR, ← map_uniform (haar e) (haar f) _ hc hs',
    integral_map hc.aemeasurable (torusCost_continuous f hn hR).aestronglyMeasurable]

end Integral

include hmap

theorem value_le_of_projected_cost (hs : Function.Surjective P) (hm : 0 < m) (hn : 0 < n)
    {Q : Mat m} {R : Mat n} (hQ : Traced Q) (hR : Traced R)
    (hcost : ∀ x, distanceSq (lattice f) R (P x) ≤ distanceSq (lattice e) Q x) :
    value f R ≤ value e Q := by
  letI : MeasurableSpace (Vec m ⧸ lattice e) := borel _
  letI : BorelSpace (Vec m ⧸ lattice e) := ⟨rfl⟩
  rw [value_projected_integral e f P hmap hs hn hR, value_eq_integral e (haar e) hm hQ]
  have hc := (torusCost_continuous f hn hR).comp (projectedTorus_continuous e f P hmap)
  refine integral_mono (hc.integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact)
    ((torusCost_continuous e hm hQ).integrable_of_hasCompactSupport
      (isClosed_tsupport _).isCompact) ?_
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (lattice e) z
  change torusCost f R (QuotientAddGroup.mk' (lattice f) (P x)) ≤
    torusCost e Q (QuotientAddGroup.mk' (lattice e) x)
  rw [torusCost_mk f hR, torusCost_mk e hQ]
  exact hcost x

theorem value_eq_of_projected_cost (hs : Function.Surjective P) (hm : 0 < m) (hn : 0 < n)
    {Q : Mat m} {R : Mat n} (hQ : Traced Q) (hR : Traced R)
    (hcost : ∀ x, distanceSq (lattice e) Q x = distanceSq (lattice f) R (P x)) :
    value e Q = value f R := by
  letI : MeasurableSpace (Vec m ⧸ lattice e) := borel _
  letI : BorelSpace (Vec m ⧸ lattice e) := ⟨rfl⟩
  rw [value_projected_integral e f P hmap hs hn hR, value_eq_integral e (haar e) hm hQ]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (lattice e) z
  change torusCost e Q (QuotientAddGroup.mk' (lattice e) x) =
    torusCost f R (QuotientAddGroup.mk' (lattice f) (P x))
  rw [torusCost_mk f hR, torusCost_mk e hQ]
  exact hcost x

theorem value_le_of_projection (hs : Function.Surjective P) (hm : 0 < m) (hn : 0 < n)
    {Q : Mat m} {R : Mat n} (hQ : Traced Q) (hR : Traced R)
    (heval : ∀ x, eval R (P x) ≤ eval Q x) : value f R ≤ value e Q := by
  apply value_le_of_projected_cost e f P hmap hs hm hn hQ hR
  intro x
  apply le_ciInf
  intro t
  refine (distanceSq_le hR (lattice f) (P x) ⟨P t.val, hmap t.property⟩).trans ?_
  change eval R (P x - P t.val) ≤ eval Q (x - t.val)
  rw [← map_sub]
  exact heval _

end Projection

section Inclusion
variable (f : Module.Basis (Fin m) ℝ (Vec m))

theorem value_mono (hm : 0 < m) (h : lattice e ≤ lattice f) {Q : Mat m} (hq : Traced Q) :
    value f Q ≤ value e Q :=
  value_le_of_projection e f LinearMap.id h Function.surjective_id hm hm hq hq
    (fun _ => le_rfl)

theorem value_eq_of_cost (hm : 0 < m) (h : lattice e ≤ lattice f)
    {Q : Mat m} (hq : Traced Q)
    (hcost : ∀ x, distanceSq (lattice e) Q x = distanceSq (lattice f) Q x) :
    value e Q = value f Q :=
  value_eq_of_projected_cost e f LinearMap.id h Function.surjective_id hm hm hq hq hcost

theorem fullValue_mono (hm : 0 < m) (h : lattice e ≤ lattice f) :
    fullValue f ≤ fullValue e := by
  letI : Nonempty {Q : Mat m // Traced Q} := ⟨uniform m, trace_uniform hm⟩
  exact ciSup_le fun Q => (value_mono e f hm h Q.property).trans (le_fullValue e hm Q.property)

theorem fullValue_eq_of_lattice_eq (hm : 0 < m) (h : lattice e = lattice f) :
    fullValue e = fullValue f :=
  le_antisymm (fullValue_mono f e hm h.ge) (fullValue_mono e f hm h.le)

end Inclusion

section Pullback

open Finset
variable (P : Vec m →ₗ[ℝ] Vec n)

/-- The rows are orthonormal in the ambient Euclidean coordinates. -/
def OrthonormalRows : Prop :=
  ∀ i j, (∑ k, P (Pi.single k 1) i * P (Pi.single k 1) j) = (Pi.single i 1 : Vec n) j

private theorem projection_expand (x : Vec m) (i : Fin n) :
    P x i = ∑ k, P (Pi.single k 1) i * x k := by
  have hx : x = ∑ k, x k • (Pi.single k (1 : ℝ) : Vec m) := by
    funext j
    simp [sum_apply, Pi.single_apply]
  conv_lhs => rw [hx, map_sum, sum_apply]
  exact sum_congr rfl fun k _ => by rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem OrthonormalRows.surjective {P : Vec m →ₗ[ℝ] Vec n} (h : OrthonormalRows P) :
    Function.Surjective P := by
  intro y
  refine ⟨fun k => ∑ j, P (Pi.single k 1) j * y j, ?_⟩
  funext i
  rw [projection_expand]
  simp only [mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp_rw [← sum_mul, h _ _]
  simp [Pi.single_apply]

/-- Pullback of a quadratic form along a linear map. -/
def pullForm (R : Mat n) : Mat m :=
  fun k l => ∑ i, ∑ j, R i j * P (Pi.single k 1) i * P (Pi.single l 1) j

private theorem sum_rotate {a b c : ℕ} (F : Fin a → Fin b → Fin c → ℝ) :
    (∑ i, ∑ j, ∑ k, F i j k) = ∑ j, ∑ k, ∑ i, F i j k := by
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem eval_pullForm (R : Mat n) (x : Vec m) : eval (pullForm P R) x = eval R (P x) := by
  simp only [eval, pullForm, projection_expand P x, sum_mul, mul_sum]
  have he (k : Fin m) :
      (∑ l, ∑ i, ∑ j, R i j * P (Pi.single k 1) i * P (Pi.single l 1) j * x k * x l) =
      ∑ i, ∑ j, ∑ l, R i j * P (Pi.single k 1) i * P (Pi.single l 1) j * x k * x l :=
    sum_rotate _
  simp_rw [he]
  rw [sum_rotate]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

theorem traced_pullForm (h : OrthonormalRows P) {R : Mat n} (hr : Traced R) :
    Traced (pullForm P R) := by
  constructor
  · intro k l
    unfold pullForm
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [hr.symmetric i j]; ring
  · unfold pullForm
    rw [sum_rotate]
    simp only [mul_assoc, ← mul_sum, h _ _]
    simpa [Pi.single_apply] using hr.trace
  · intro x
    rw [eval_pullForm]
    exact hr.positive _

variable (f : Module.Basis (Fin n) ℝ (Vec n))

theorem fullValue_mono_of_projection (hm : 0 < m) (hn : 0 < n)
    (A : Vec m →ₗ[ℝ] Vec n) (hrows : OrthonormalRows A)
    (hmap : lattice e ≤ (lattice f).comap A.toAddMonoidHom) :
    fullValue f ≤ fullValue e := by
  letI : Nonempty {Q : Mat n // Traced Q} := ⟨uniform n, trace_uniform hn⟩
  apply ciSup_le
  intro R
  have hQ := traced_pullForm A hrows R.property
  exact (value_le_of_projection e f A hmap hrows.surjective hm hn hQ R.property
    (fun x => (eval_pullForm A R.val x).ge)).trans (le_fullValue e hm hQ)

/-- For an exact lattice image the projected value agrees with the source
value of the pulled back form. This includes projections with a kernel. -/
theorem value_pullForm (hm : 0 < m) (hn : 0 < n)
    (A : Vec m →ₗ[ℝ] Vec n) (hrows : OrthonormalRows A)
    (hmap : (lattice e).map A.toAddMonoidHom = lattice f) {R : Mat n} (hR : Traced R) :
    value e (pullForm A R) = value f R := by
  have hsub : lattice e ≤ (lattice f).comap A.toAddMonoidHom :=
    AddSubgroup.map_le_iff_le_comap.mp hmap.le
  have hQ := traced_pullForm A hrows hR
  apply value_eq_of_projected_cost e f A hsub hrows.surjective hm hn hQ hR
  intro x
  apply le_antisymm
  · apply le_ciInf
    intro t
    have ht := hmap.ge t.property
    obtain ⟨y,hy,he⟩ := ht
    refine (distanceSq_le hQ _ x ⟨y,hy⟩).trans_eq ?_
    change A y = t.val at he
    change eval (pullForm A R) (x-y) = eval R (A x - t.val)
    rw [eval_pullForm, map_sub, he]
  · apply le_ciInf
    intro t
    refine (distanceSq_le hR _ (A x) ⟨A t.val,hsub t.property⟩).trans_eq ?_
    change eval R (A x - A t.val) = eval (pullForm A R) (x-t.val)
    rw [eval_pullForm, map_sub]

end Pullback

end IPGeometry.Forms
