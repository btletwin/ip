import IPGeometry.AdaptivePhase
import IPGeometry.PrimitiveBasis

/-!
# Computing the saturated LLL prefix of a sampled phase

The reduced basis is supplied as integer columns in the terminal basis.
The phase masks transport those columns to the starting lattice. Rational
Gram–Schmidt finds the last short orthogonalized vector, and the double
integer kernel computes the primitive closure of the resulting prefix.
`phaseGram` expresses the metric on this smaller lattice in rational basis
coordinates. The next rank's selector still needs an implementation that
accepts this Gram matrix. Orthonormal coordinates in a rational subspace
can be irrational, as for the line spanned by `(1,1)`.
-/

open Module IPGeometry.Prefix IPGeometry.IndexTwo
open IPGeometry.RationalCost (Entries inverse)
open IP.LatticeSearch (Move moves combine)
open scoped Matrix RealInnerProductSpace

namespace IPGeometry.PhaseSaturation

variable {n : ℕ}

/-- Convert terminal lattice coordinates back through the same phase masks. -/
def transport (xs : List {a // a ∈ moves n}) (z : IP.Point n) : IP.Point n :=
  xs.foldr (fun a y => a.val.embed y) z

def physical (A : Entries n) (z : IP.Point n) : Fin n → ℚ :=
  fun k => ∑ i, (z i : ℚ) * inverse A i k

private def next (B Q : Entries n) (i : Fin n) : Fin n → ℚ :=
  let coeff := Vector.ofFn fun j => (Q j ⬝ᵥ B i) / (Q j ⬝ᵥ Q j)
  let row := Vector.ofFn fun k => B i k - ∑ j ∈ Finset.Iio i, coeff[j.val] * Q j k
  fun k => row[k.val]

/-- Fill the orthogonalized rows in increasing basis order. -/
def orthogonal (B : Entries n) : ℕ → Entries n
  | 0 => fun _ _ => 0
  | j+1 =>
    let Q := orthogonal B j
    if hj : j < n then Function.update Q ⟨j,hj⟩ (next B Q ⟨j,hj⟩) else Q

def generators (A : Entries n) (C : Fin n → IP.Point n) (T : ℕ) : List (IP.Point n) :=
  let Q := orthogonal (fun i => physical A (C i)) n
  ((List.finRange n).filter fun i => decide (∃ j, i ≤ j ∧ Q j ⬝ᵥ Q j ≤ (T:ℚ)^2)).map C

/-- The output contains the rank and independent columns in the starting lattice. -/
def compute (A : Entries n) (xs : List {a // a ∈ moves n}) (R : Fin n → IP.Point n) (T : ℕ) :=
  IP.LatticeFiber.saturation (generators A (transport xs ∘ R) T)

def phaseBasis (hn : 0 < n) (m T k : ℕ) (A : Entries n) (w : IP.BitMachine.Bits)
    (R : Fin n → IP.Point n) := compute A (Search.phaseMasks hn m T k A w) R T

/-- Gram matrix in intrinsic coefficient coordinates, with ambient inner
products evaluated from the input dual and integer columns. -/
def sectionGram (A : Entries n) {r : ℕ} (C : Fin r → IP.Point n) : Matrix (Fin r) (Fin r) ℚ :=
  let V := Vector.ofFn fun i => Vector.ofFn (physical A (C i))
  Matrix.of fun i j => (fun k : Fin n => V[i.val][k.val]) ⬝ᵥ (fun k : Fin n => V[j.val][k.val])

def phaseGram (hn : 0 < n) (m T k : ℕ) (A : Entries n) (w : IP.BitMachine.Bits)
    (R : Fin n → IP.Point n) := sectionGram A (phaseBasis hn m T k A w R).columns

section Correctness

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {b d : Basis (Fin n) ℝ E}

theorem transport_spec (b : Basis (Fin n) ℝ E) (xs : List {a // a ∈ moves n}) (z : IP.Point n) :
    vec b (transport xs z) = vec (Search.primalEndpoint b xs) z := by
  induction xs generalizing b with
  | nil => rfl
  | cons a xs ih =>
    change vec b (a.val.embed (transport xs z)) = _
    rw [← vec_update b a.property, ih]
    rfl

private def Expresses (u : OrthonormalBasis (Fin n) ℝ E) (v : Fin n → ℚ) (x : E) :=
  ∀ k, ⟪u k,x⟫_ℝ = (v k : ℝ)

private theorem inner_eq {u : OrthonormalBasis (Fin n) ℝ E} {v w : Fin n → ℚ} {x y : E}
    (hv : Expresses u v x) (hw : Expresses u w y) : ⟪x,y⟫_ℝ = ((v ⬝ᵥ w : ℚ) : ℝ) := by
  rw [← u.sum_inner_mul_inner x y]
  simp only [dotProduct, Rat.cast_sum, Rat.cast_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [real_inner_comm (u k) x, hv, hw]

private theorem next_spec {u : OrthonormalBasis (Fin n) ℝ E} (B Q : Entries n) (i : Fin n)
    (hB : ∀ j, Expresses u (B j) (d j)) (hQ : ∀ j < i, Expresses u (Q j) (g d j)) :
    Expresses u (next B Q i) (g d i) := by
  intro k
  have h := congrArg (fun x => ⟪u k,x⟫_ℝ) (decompose d i)
  simp only [inner_add_right, inner_sum, inner_smul_right] at h
  simp only [next, Vector.getElem_ofFn, Fin.eta]
  push_cast
  apply eq_sub_of_add_eq
  rw [← hB i k, h]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hj' := hQ j (Finset.mem_Iio.mp hj)
  rw [mu, ← real_inner_self_eq_norm_sq, inner_eq hj' (hB i), inner_eq hj' hj', hj' k]

private theorem orthogonal_spec {u : OrthonormalBasis (Fin n) ℝ E} {B : Entries n}
    (hB : ∀ i, Expresses u (B i) (d i)) (j : ℕ) :
    ∀ i : Fin n, i.val < j → Expresses u (orthogonal B j i) (g d i) := by
  induction j with
  | zero => omega
  | succ j ih =>
    intro i hi
    rw [orthogonal]
    by_cases hj : j < n
    · rw [dif_pos hj]
      by_cases he : i = ⟨j,hj⟩
      · subst i
        rw [Function.update_self]
        exact next_spec _ _ _ hB fun l hl => ih l hl
      · rw [Function.update_of_ne he]
        exact ih i (by have := Fin.ext_iff.not.mp he; simp only at this; omega)
    · rw [dif_neg hj]
      exact ih i (by omega)

private theorem physical_spec {u : OrthonormalBasis (Fin n) ℝ E} {A : Entries n}
    {e : DualMove.Basis n} (he : Search.Represents A e)
    (coordinates : ∀ i j, u.repr (b i) j = DualMove.dualBasis e i j) (z : IP.Point n) :
    Expresses u (physical A z) (vec b z) := by
  intro k
  simp only [physical, Rat.cast_sum, Rat.cast_mul, Rat.cast_intCast, vec, inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, ← u.repr_apply_apply,
    coordinates, DualMove.dualBasis_cast he]

private theorem generators_spec {u : OrthonormalBasis (Fin n) ℝ E} {A : Entries n}
    (C : Fin n → IP.Point n) (T : ℕ) (hB : ∀ i, Expresses u (physical A (C i)) (d i)) :
    ∀ x, x ∈ generators A C T ↔ ∃ i ∈ retained d T, C i = x := by
  let Q := orthogonal (fun i => physical A (C i)) n
  have short (j : Fin n) : Q j ⬝ᵥ Q j ≤ (T:ℚ)^2 ↔ ‖g d j‖ ≤ (T:ℝ) := by
    have hj := orthogonal_spec hB n j j.isLt
    have h : ‖g d j‖^2 = ((Q j ⬝ᵥ Q j : ℚ) : ℝ) := by
      rw [← real_inner_self_eq_norm_sq]; exact inner_eq hj hj
    have cast : Q j ⬝ᵥ Q j ≤ (T:ℚ)^2 ↔ ((Q j ⬝ᵥ Q j : ℚ) : ℝ) ≤ (T:ℝ)^2 := by exact_mod_cast Iff.rfl
    rw [cast, ← h]
    exact sq_le_sq₀ (norm_nonneg _) (by positivity)
  intro x
  change x ∈ (((List.finRange n).filter fun i => decide (∃ j, i ≤ j ∧ Q j ⬝ᵥ Q j ≤ (T:ℚ)^2)).map C) ↔ _
  simp only [List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq, short]
  rfl

private theorem vec_eq (b : Basis (Fin n) ℝ E) (z : IP.Point n) :
    vec b z = b.equivFun.symm (PrimitiveBasis.realVector z) := by
  simp only [vec, PrimitiveBasis.realVector, b.equivFun_symm_apply, Int.cast_smul_eq_zsmul]

private theorem vec_injective (b : Basis (Fin n) ℝ E) : Function.Injective (vec b) := by
  intro x y h
  simp only [vec_eq, b.equivFun.symm.injective.eq_iff] at h
  funext i
  exact Int.cast_injective (α := ℝ) (congrFun h i)

private theorem span_spec (a : List (IP.Point n)) (T : ℕ)
    (hg : ∀ v, v ∈ a ↔ ∃ i ∈ retained d T, vec b v = d i)
    (hrep : ∀ i ∈ retained d T, ∃ z, vec b z = d i)
    (z : IP.Point n) :
    (∃ y, combine (IP.LatticeFiber.saturation a).columns y = z) ↔ vec b z ∈ subspace d T := by
  rw [PrimitiveBasis.saturation_real_iff, vec_eq]
  let F := b.equivFun.symm
  let S := Submodule.span ℝ (PrimitiveBasis.realVector '' {v | v ∈ a})
  have map_span : S.map F.toLinearMap = subspace d T := by
    rw [show S = _ from rfl, Submodule.map_span, subspace]
    apply congrArg (Submodule.span ℝ)
    ext x
    constructor
    · rintro ⟨_,⟨v,hv,rfl⟩,rfl⟩
      obtain ⟨i,hi,he⟩ := (hg v).mp hv
      exact ⟨i,hi,he.symm.trans (vec_eq b v)⟩
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨v,hv⟩ := hrep i hi
      exact ⟨_,⟨v,(hg v).mpr ⟨i,hi,hv⟩,rfl⟩,(vec_eq b v).symm.trans hv⟩
  rw [← map_span]
  exact ⟨fun h => ⟨_,h,rfl⟩,fun ⟨v,hv,he⟩ => F.injective he ▸ hv⟩

/-- Membership in the manuscript's saturated sublattice is equivalent to a
unique integral coefficient vector in the basis returned by `compute`. -/
theorem compute_spec {A : Entries n} {e : DualMove.Basis n} (he : Search.Represents A e)
    (u : OrthonormalBasis (Fin n) ℝ E) (coordinates : ∀ i j, u.repr (b i) j = DualMove.dualBasis e i j)
    (xs : List {a // a ∈ moves n}) (R : Fin n → IP.Point n)
    (rows : ∀ i, vec (Search.primalEndpoint b xs) (R i) = d i) (T : ℕ) (x : E) :
    x ∈ saturation d (lattice b) T ↔ ∃! y, vec b (combine (compute A xs R T).columns y) = x := by
  let C := transport xs ∘ R
  let a := generators A C T
  have rep (i) : vec b (C i) = d i := (transport_spec b xs (R i)).trans (rows i)
  have gen := generators_spec C T (fun i => rep i ▸ physical_spec he coordinates (C i))
  have hg (v) : v ∈ a ↔ ∃ i ∈ retained d T, vec b v = d i := by
    rw [show a = _ from rfl, gen]
    constructor
    · rintro ⟨i,hi,rfl⟩; exact ⟨i,hi,rep i⟩
    · rintro ⟨i,hi,hv⟩; exact ⟨i,hi,vec_injective b ((rep i).trans hv.symm)⟩
  constructor
  · rintro ⟨hx,hs⟩
    obtain ⟨z,hz⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hx
    change vec b z = x at hz
    obtain ⟨y,hy⟩ := (span_spec a T hg (fun i _ => ⟨_,rep i⟩) z).mpr (hz.symm ▸ hs)
    refine ⟨y,(congrArg (vec b) hy).trans hz,fun y' hy' => ?_⟩
    exact (compute A xs R T).independent (vec_injective b (hy'.trans (hz.symm.trans (congrArg (vec b) hy.symm))))
  · rintro ⟨y,rfl,_⟩
    refine ⟨(Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨_,rfl⟩,?_⟩
    exact (span_spec a T hg (fun i _ => ⟨_,rep i⟩) _).mp ⟨y,rfl⟩

/-- Every short terminal lattice vector has unique integral coordinates in
the computed primitive basis in the starting lattice. The supplied reduced
basis is encoded in terminal coordinates by the integer columns `R`. -/
theorem phase_short {A : Entries n} {e : DualMove.Basis n} (he : Search.Represents A e)
    (u : OrthonormalBasis (Fin n) ℝ E) (coordinates : ∀ i j, u.repr (b i) j = DualMove.dualBasis e i j)
    {m T k : ℕ} (hn : 0 < n) (hm : n ≤ m) (hT : 1 ≤ T) (integral : IntegralGram b)
    (w : IP.BitMachine.Bits) (R : Fin n → IP.Point n)
    (rows : ∀ i, vec (Search.primalEndpoint b (Search.phaseMasks hn m T k A w)) (R i) = d i)
    (same : lattice d = lattice (Search.primalEndpoint b (Search.phaseMasks hn m T k A w)))
    (reduced : Reduced d) (x : E) (hx : x ∈ lattice d) (short : ‖x‖ ≤ (T : ℝ)) :
    ∃! y, vec b (combine (phaseBasis hn m T k A w R).columns y) = x := by
  have keep := (Search.phase_prefix_bound hn hm hT k he u coordinates integral w d same reduced).2.2.1
  exact (compute_spec he u coordinates _ R rows T x).mp (keep x (same ▸ hx) short)

private theorem fewer_columns {r : ℕ} (C : Fin r → IP.Point n) (hr : r ≤ n)
    (independent : Function.Injective (combine C)) (S : Submodule ℝ E)
    (inside : ∀ i, vec b (C i) ∈ S) (small : finrank ℝ S < n) : r < n := by
  by_contra hn
  obtain rfl : r = n := by omega
  let M := Matrix.of C
  have comb (z : IP.Point r) : z ᵥ* M = combine C z := by
    funext j
    simp [M, Matrix.vecMul, dotProduct, combine, IP.dot, List.finRange, List.map_ofFn,
      List.sum_ofFn, mul_comm]
  have nz : M.det ≠ 0 := by
    intro h
    obtain ⟨v,hv,hz⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr h
    apply hv
    apply independent
    rw [← comb, ← comb, hz, Matrix.zero_vecMul]
  let N := (Int.castRingHom ℝ).mapMatrix M
  have nz' : N.det ≠ 0 := by
    rw [show N = _ from rfl, ← RingHom.map_det]
    change (M.det : ℝ) ≠ 0
    exact_mod_cast nz
  have lin : LinearIndependent ℝ (fun i => vec b (C i)) := by
    simp only [vec_eq]
    exact (Matrix.linearIndependent_rows_of_det_ne_zero nz').map' b.equivFun.symm.toLinearMap
      (LinearMap.ker_eq_bot.mpr b.equivFun.symm.injective)
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  have bound := Submodule.finrank_mono (Submodule.span_le.mpr (Set.range_subset_iff.mpr inside))
  rw [finrank_span_eq_card lin, Fintype.card_fin] at bound
  omega

/-- The returned integer basis itself has strictly smaller rank. -/
theorem phase_rank {A : Entries n} {e : DualMove.Basis n} (he : Search.Represents A e)
    (u : OrthonormalBasis (Fin n) ℝ E) (coordinates : ∀ i j, u.repr (b i) j = DualMove.dualBasis e i j)
    {m T k : ℕ} (hn : 0 < n) (hm : n ≤ m) (hT : 1 ≤ T) (integral : IntegralGram b)
    (w : IP.BitMachine.Bits) (R : Fin n → IP.Point n)
    (rows : ∀ i, vec (Search.primalEndpoint b (Search.phaseMasks hn m T k A w)) (R i) = d i)
    (same : lattice d = lattice (Search.primalEndpoint b (Search.phaseMasks hn m T k A w)))
    (reduced : Reduced d) : (phaseBasis hn m T k A w R).rank < n := by
  let K := phaseBasis hn m T k A w R
  apply fewer_columns (b := b) K.columns K.rank_le (fun _ _ h => K.independent h) (subspace d T) _
    (Search.phase_prefix_bound hn hm hT k he u coordinates integral w d same reduced).2.1
  intro i
  have eq : combine K.columns (IP.LatticeSearch.unit i) = K.columns i :=
    funext fun j => IP.LatticeSearch.dot_unit _ _
  have mem : vec b (K.columns i) ∈ saturation d (lattice b) T := by
    apply (compute_spec he u coordinates _ R rows T _).mpr
    refine ⟨IP.LatticeSearch.unit i,congrArg (vec b) eq,fun y hy => ?_⟩
    exact K.independent ((vec_injective b hy).trans eq.symm)
  exact mem.2

theorem sectionGram_spec {A : Entries n} {e : DualMove.Basis n} (he : Search.Represents A e)
    (u : OrthonormalBasis (Fin n) ℝ E) (coordinates : ∀ i j, u.repr (b i) j = DualMove.dualBasis e i j)
    {r : ℕ} (C : Fin r → IP.Point n) (i j : Fin r) :
    ⟪vec b (C i), vec b (C j)⟫_ℝ = (sectionGram A C i j : ℝ) := by
  simpa only [sectionGram, Matrix.of_apply, Vector.getElem_ofFn, Fin.eta] using
    inner_eq (physical_spec he coordinates (C i)) (physical_spec he coordinates (C j))

/-- The exact rational matrix returned after the phase recovers the squared
ambient norm of every *real* combination of output columns. -/
theorem phaseGram_form {A : Entries n} {e : DualMove.Basis n} (he : Search.Represents A e)
    (u : OrthonormalBasis (Fin n) ℝ E) (coordinates : ∀ i j, u.repr (b i) j = DualMove.dualBasis e i j)
    (hn : 0 < n) (m T k : ℕ) (w : IP.BitMachine.Bits) (R : Fin n → IP.Point n)
    (c : Fin (phaseBasis hn m T k A w R).rank → ℝ) :
    ‖∑ i, c i • vec b ((phaseBasis hn m T k A w R).columns i)‖^2 =
      ∑ i, ∑ j, c i * c j * (phaseGram hn m T k A w R i j : ℝ) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [sum_inner, inner_sum, real_inner_smul_left, inner_smul_right, Finset.mul_sum,
    sectionGram_spec he u coordinates, phaseGram, mul_assoc]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [← sectionGram_spec he u coordinates _ j i, real_inner_comm,
    sectionGram_spec he u coordinates]

end Correctness
end IPGeometry.PhaseSaturation
