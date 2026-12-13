import IPGeometry.Prefix
import IP.LatticeSearch
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Geometric effect of the index-two moves in Appendix A.3

Each executable parity mask defines a new Euclidean basis. Its integer
span is the kernel of the mask in the old coordinates. The determinant
is doubled and the squared determinant quadrupled. This gives the
integer recurrence in `IP.LatticeSearch.Phase` for an integral Gram matrix.
-/

open Module IPGeometry.Prefix
open IP.LatticeSearch (Move moves move_valid Phase)
open scoped Real InnerProductSpace Matrix

noncomputable section
namespace IPGeometry.IndexTwo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n : ℕ} (b : Basis (Fin n) ℝ E) {a : Move n}

/-- Linear map whose value on column i is the updated column. -/
def change (a : Move n) : E →ₗ[ℝ] E :=
  LinearMap.id + ((LinearMap.id : ℝ →ₗ[ℝ] ℝ).smulRight (b a.pivot)).comp
    (b.constr ℝ (fun i => (a.mask i : ℝ)))

theorem change_apply (a : Move n) (i : Fin n) :
    change b a (b i) = b i + a.mask i • b a.pivot := by
  change b i + (b.constr ℝ (fun j => (a.mask j : ℝ))) (b i) • b a.pivot = _
  rw [Basis.constr_basis, Int.cast_smul_eq_zsmul]

include b in
private theorem rank_one (u : ℝ →ₗ[ℝ] E) (w : E →ₗ[ℝ] ℝ) :
    LinearMap.det (LinearMap.id + u.comp w) = 1 + w (u 1) := by
  let r := Basis.singleton Unit ℝ
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id,
    LinearMap.toMatrix_comp b r b, Matrix.det_one_add_mul_comm,
    ← LinearMap.toMatrix_comp r b r, ← LinearMap.toMatrix_id r,
    ← map_add, LinearMap.det_toMatrix, LinearMap.det_ring]
  rfl

theorem change_det (ha : a ∈ moves n) : LinearMap.det (change b a) = 2 := by
  rw [change, rank_one b]
  change 1 + (b.constr ℝ (fun j => (a.mask j : ℝ))) ((1 : ℝ) • b a.pivot) = _
  rw [one_smul, Basis.constr_basis, (move_valid ha).2, Int.cast_one, one_add_one_eq_two]

def replacement (ha : a ∈ moves n) : Basis (Fin n) ℝ E :=
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  b.map ((change b a).equivOfDetNeZero (by rw [change_det b ha]; norm_num))

theorem replacement_apply (ha : a ∈ moves n) (i : Fin n) :
    replacement b ha i = b i + a.mask i • b a.pivot :=
  change_apply b a i

/-- In integer ambient coordinates the columns agree with the executable update. -/
theorem update_coordinates {m : ℕ} {b : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin m))}
    {A : IP.LatticeSearch.Basis n m} (hb : ∀ i j, b i j = (A i j : ℝ))
    (ha : a ∈ moves n) (i : Fin n) (j : Fin m) :
    replacement b ha i j = (IP.LatticeSearch.update A a i j : ℝ) := by
  rw [replacement_apply, ← Int.cast_smul_eq_zsmul ℝ]
  change b i j + (a.mask i : ℝ)*b a.pivot j = _
  simp [hb, IP.LatticeSearch.update]

private theorem gram_det (e : OrthonormalBasis (Fin n) ℝ E) :
    (gram b).det = (e.toBasis.det b)^2 := by
  rw [gram_coordinates b e, Matrix.det_mul, Matrix.det_transpose, Basis.det_apply, sq]

theorem gram_quadruple (ha : a ∈ moves n) :
    (gram (replacement b ha)).det = 4 * (gram b).det := by
  letI : FiniteDimensional ℝ E := FiniteDimensional.of_fintype_basis b
  let e := InnerProductSpace.gramSchmidtOrthonormalBasis (finrank_eq_card_basis b) (b : Fin n → E)
  rw [gram_det _ e, gram_det b e]
  change (e.toBasis.det ((change b a) ∘ b))^2 = _
  rw [Basis.det_comp, change_det b ha]
  ring

theorem determinant_double (ha : a ∈ moves n) :
    determinant (replacement b ha) = 2 * determinant b := by
  rw [determinant, determinant, gram_quadruple, Real.sqrt_mul (by norm_num)]
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]

def vec (z : IP.Point n) : E := ∑ i, z i • b i

private theorem vec_embed (a : Move n) (z : IP.Point n) :
    vec b (a.embed z) = vec b z + IP.dot a.mask z • b a.pivot := by
  have hu : (∑ i, IP.LatticeSearch.unit a.pivot i • b i) = b a.pivot := by
    rw [Fintype.sum_eq_single a.pivot]
    · simp [IP.LatticeSearch.unit]
    · intro i hi
      simp [IP.LatticeSearch.unit, hi]
  simp only [vec, Move.embed, add_smul, mul_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum, hu]

theorem vec_update (ha : a ∈ moves n) (z : IP.Point n) :
    vec (replacement b ha) z = vec b (a.embed z) := by
  rw [vec_embed]
  simp only [vec, replacement_apply, smul_add, ← mul_smul, Finset.sum_add_distrib,
    ← Finset.sum_smul]
  rw [IP.LatticeSearch.dot_swap]
  simp [IP.dot, List.finRange, List.map_ofFn, List.sum_ofFn]

/-- The new lattice consists exactly of the old coordinate vectors
whose mask has even dot product. -/
theorem kernel (ha : a ∈ moves n) (y : E) :
    y ∈ lattice (replacement b ha) ↔ ∃ z, a.kernel z ∧ vec b z = y := by
  rw [lattice, Submodule.mem_span_range_iff_exists_fun]
  change (∃ x, vec (replacement b ha) x = y) ↔ _
  constructor
  · rintro ⟨x, rfl⟩
    exact ⟨a.embed x, (IP.LatticeSearch.kernel_iff ha _).mpr ⟨x, rfl⟩, (vec_update b ha x).symm⟩
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨x, rfl⟩ := (IP.LatticeSearch.kernel_iff ha z).mp hz
    exact ⟨x, vec_update b ha x⟩

theorem lattice_le (ha : a ∈ moves n) : lattice (replacement b ha) ≤ lattice b := by
  intro y hy
  obtain ⟨z, _, rfl⟩ := (kernel b ha y).mp hy
  exact (Submodule.mem_span_range_iff_exists_fun ℤ).mpr ⟨z, rfl⟩

/-! ## Integral squared determinants and phase length -/

/-- Integrality of the entries of the Gram matrix, as after clearing
the original denominators. -/
def IntegralGram : Prop := ∀ i j, ∃ z : ℤ, gram b i j = (z : ℝ)

theorem gram_pos : 0 < (gram b).det := by
  apply Real.sqrt_pos.mp
  rw [← determinant, determinant_eq_prod]
  exact Finset.prod_pos fun i _ => g_pos b i

theorem squared_integer (hi : IntegralGram b) :
    ∃ D : ℕ, 0 < D ∧ (gram b).det = (D : ℝ) := by
  unfold IntegralGram at hi
  choose z hz using hi
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of z
  have he : gram b = M.map (fun x => (x : ℝ)) := by
    ext i j
    exact hz i j
  have hd : (gram b).det = (M.det : ℝ) := by rw [he, Int.cast_det]
  have hp := gram_pos b
  rw [hd] at hp
  have h : 0 < M.det := by exact_mod_cast hp
  refine ⟨M.det.toNat, by omega, hd.trans ?_⟩
  rw [← Int.cast_natCast, Int.toNat_of_nonneg h.le]

/-- A whole phase in a fixed Euclidean space, checked by the actual
squared determinants of the starting, intermediate and final bases. -/
inductive Run (threshold : ℕ) :
    Basis (Fin n) ℝ E → Basis (Fin n) ℝ E → ℕ → Prop where
  | stop {v} : (threshold : ℝ) < (gram v).det → Run threshold v v 0
  | step {v w k} {a : Move n} (ha : a ∈ moves n) :
      (gram v).det ≤ (threshold : ℝ) → Run threshold (replacement v ha) w k →
      Run threshold v w (k+1)

variable {b} {c : Basis (Fin n) ℝ E} {threshold D k L : ℕ}

theorem Run.toPhase (h : Run threshold b c k) (hD : (gram b).det = (D : ℝ)) :
    Phase threshold D k := by
  induction h generalizing D with
  | stop habove =>
    rw [hD] at habove
    exact .stop (by exact_mod_cast habove)
  | step ha hbelow _ ih =>
    rw [hD] at hbelow
    refine .change (by exact_mod_cast hbelow) (ih ?_)
    rw [gram_quadruple, hD, Nat.cast_mul, Nat.cast_ofNat]

theorem Run.bounds (h : Run threshold b c k) :
    lattice c ≤ lattice b ∧ (threshold : ℝ) < (gram c).det ∧
      (gram c).det = 4^k * (gram b).det := by
  induction h with
  | stop habove => exact ⟨le_rfl, habove, by simp⟩
  | step ha _ _ ih =>
    refine ⟨ih.1.trans (lattice_le _ ha), ih.2.1, ?_⟩
    rw [ih.2.2, gram_quadruple, pow_succ, mul_assoc]

theorem Run.length_bound (h : Run threshold b c k) (hi : IntegralGram b)
    (hb : threshold ≤ 4^L) : k ≤ L+1 := by
  obtain ⟨D, hp, he⟩ := squared_integer b hi
  exact IP.LatticeSearch.phase_bound (h.toPhase he) hp hb

/-- Every numerical phase can be followed geometrically with any choice
of admissible mask at each step. The selector receives the current basis. -/
theorem realize (select : Basis (Fin n) ℝ E → {a // a ∈ moves n})
    (h : Phase threshold D k) (hD : (gram b).det = (D : ℝ)) :
    ∃ c, Run threshold b c k := by
  induction h generalizing b with
  | stop habove => exact ⟨b, .stop (by rw [hD]; exact_mod_cast habove)⟩
  | change hbelow _ ih =>
    let a := select b
    have he := gram_quadruple b a.property
    rw [hD] at he
    obtain ⟨c, hc⟩ := ih (b := replacement b a.property) (by rw [he, Nat.cast_mul, Nat.cast_ofNat])
    exact ⟨c, .step a.property (by rw [hD]; exact_mod_cast hbelow) hc⟩

theorem run_exists (threshold : ℕ) (hi : IntegralGram b)
    (select : Basis (Fin n) ℝ E → {a // a ∈ moves n}) :
    ∃ c k, Run threshold b c k := by
  obtain ⟨D, hp, he⟩ := squared_integer b hi
  obtain ⟨k, hk⟩ := IP.LatticeSearch.phase_exists threshold D hp
  obtain ⟨c, hc⟩ := realize select hk he
  exact ⟨c, k, hc⟩

end IPGeometry.IndexTwo
