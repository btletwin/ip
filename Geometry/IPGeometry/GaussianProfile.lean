import IPGeometry.GaussianPrice
import IPGeometry.Prefix
import Mathlib.Analysis.InnerProductSpace.GramMatrix

/-!
# Dual covolumes under a Gaussian stretch

The profile at a scale is a supremum over independent lists in the
dual lattice, with each list measured by its Gram covolume in its span.
We compute the determinant change of every such list. A section whose
span contains the stretch direction gains the full logarithmic step.
-/

open Set Finset Real Matrix
open scoped InnerProductSpace Matrix

noncomputable section
namespace IPGeometry.GaussianProfile

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {r : ℕ} {v : E}

def covolume (w : Fin r → E) := sqrt (Matrix.gram ℝ w).det

omit [FiniteDimensional ℝ E] in
private theorem stretch_inner (hv : ‖v‖ = 1) (t : ℝ) (x y : E) :
    ⟪stretchMap v t x, stretchMap v t y⟫_ℝ =
      ⟪x,y⟫_ℝ + (exp (2*t)-1)*⟪v,x⟫_ℝ*⟪v,y⟫_ℝ := by
  simp only [stretchMap_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, two_mul t, exp_add]
  rw [real_inner_comm x v]
  ring

/-- The determinant multiplier depends only on the orthogonal projection
of the stretched unit vector onto the section. This identity includes
the empty frame and needs no choice of ambient lattice basis. -/
theorem gram_stretch (hv : ‖v‖ = 1) (t : ℝ) (w : Fin r → E) :
    (Matrix.gram ℝ (stretchMap v t ∘ w)).det = (Matrix.gram ℝ w).det *
      (1 + (exp (2*t)-1) * ‖(Submodule.span ℝ (range w)).starProjection v‖^2) := by
  let U := Submodule.span ℝ (range w)
  let p := U.starProjection v
  let k := exp (2*t)-1
  let a (i : Fin r) := ⟪v,w i⟫_ℝ
  have hp : p ∈ U := U.starProjection_apply_mem v
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hp
  have orth (x : E) (hx : x ∈ U) : ⟪p,x⟫_ℝ = ⟪v,x⟫_ℝ := by
    have h := U.starProjection_inner_eq_zero v x hx
    rw [inner_sub_left] at h
    exact (sub_eq_zero.mp h).symm
  have col (i : Fin r) : (∑ j, (Matrix.gram ℝ w) i j * c j) = a i := by
    dsimp only [a]
    rw [← orth (w i) (Submodule.subset_span (mem_range_self i)), ← hc, sum_inner]
    apply sum_congr rfl
    intro j _
    rw [Matrix.gram_apply, real_inner_smul_left, real_inner_comm (w j) (w i), mul_comm]
  have scalar : (∑ i, a i * c i) = ‖p‖^2 := by
    rw [← real_inner_self_eq_norm_sq, orth p hp, ← hc, inner_sum]
    exact sum_congr rfl fun i _ => by rw [real_inner_smul_right, mul_comm]
  let b (i : Fin r) := k * a i
  have matrixEq : Matrix.gram ℝ (stretchMap v t ∘ w) = Matrix.gram ℝ w *
      (1 + Matrix.replicateCol Unit c * Matrix.replicateRow Unit b) := by
    rw [Matrix.mul_add, Matrix.mul_one, ← Matrix.vecMulVec_eq]
    ext i j
    simp only [Matrix.gram_apply, Function.comp_apply, stretch_inner hv, Matrix.add_apply,
      Matrix.mul_apply, Matrix.vecMulVec_apply]
    change _ = _ + ∑ l, (Matrix.gram ℝ w) i l * (c l * b j)
    simp_rw [← mul_assoc]
    rw [← sum_mul, col]
    dsimp [a,b,k]
    ring
  rw [matrixEq, Matrix.det_mul, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : b ⬝ᵥ c = k*‖p‖^2 := by
    rw [← scalar, dotProduct, mul_sum]
    exact sum_congr rfl fun i _ => mul_assoc _ _ _
  rw [hdot]

theorem covolume_mono (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (w : Fin r → E) :
    covolume (stretchMap v (-s) ∘ w) ≤ covolume w := by
  apply sqrt_le_sqrt
  rw [gram_stretch hv]
  apply mul_le_of_le_one_right (Matrix.posSemidef_gram ℝ w).det_nonneg
  have h : exp (2*(-s)) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  exact add_le_of_nonpos_right (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (sq_nonneg _))

theorem covolume_of_mem (hv : ‖v‖ = 1) (s : ℝ) (w : Fin r → E)
    (mem : v ∈ Submodule.span ℝ (range w)) :
    covolume (stretchMap v (-s) ∘ w) = exp (-s) * covolume w := by
  simp only [covolume, gram_stretch hv, Submodule.starProjection_eq_self_iff.mpr mem, hv,
    one_pow, mul_one, add_sub_cancel, two_mul, exp_add]
  rw [Real.sqrt_mul (Matrix.posSemidef_gram ℝ w).det_nonneg, ← sq, Real.sqrt_sq (exp_pos _).le,
    mul_comm]

/-- A further nonexpanding map, such as the dual of an outward
rounding, cannot undo any determinant gain. Identify the old and new
section spans by an isometry before comparing their volumes. -/
theorem covolume_contract (T : E ≃ₗ[ℝ] E) (contract : ∀ x, ‖T x‖ ≤ ‖x‖)
    {w : Fin r → E} (hw : LinearIndependent ℝ w) :
    covolume (T ∘ w) ≤ covolume w := by
  let U := Submodule.span ℝ (range w)
  let L := T.submoduleMap U
  let b := Module.Basis.span hw
  let b' := b.map L
  let o := InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b) b
  let o' := InnerProductSpace.gramSchmidtOrthonormalBasis (Module.finrank_eq_card_basis b') b'
  let I := o'.repr.trans o.repr.symm
  let g := L.trans I.toLinearEquiv
  have cost (x : U) : ‖g x‖ ≤ ‖x‖ := by
    change ‖I (L x)‖ ≤ _
    rw [I.norm_map]
    exact contract x
  letI : MeasurableSpace U := borel U
  letI : BorelSpace U := ⟨rfl⟩
  have hg := GaussianPrice.jacobian_nonexpanding g cost
  have hb (i : Fin r) : ((b i : U) : E) = w i := Module.Basis.span_apply hw i
  have before : Matrix.gram ℝ w = Prefix.gram b := by
    ext i j
    change ⟪w i,w j⟫_ℝ = ⟪(b i : E),(b j : E)⟫_ℝ
    rw [hb, hb]
  have after : Matrix.gram ℝ (T ∘ w) = Prefix.gram (b.map g) := by
    ext i j
    change ⟪T (w i), T (w j)⟫_ℝ = ⟪I (L (b i)), I (L (b j))⟫_ℝ
    rw [I.inner_map_map]
    change _ = ⟪T (b i : E), T (b j : E)⟫_ℝ
    rw [hb, hb]
  have volume (c : Module.Basis (Fin r) ℝ U) :
      sqrt (Prefix.gram c).det = |o.toBasis.det c| := by
    rw [Prefix.gram_coordinates c o, Matrix.det_mul, Matrix.det_transpose,
      Module.Basis.det_apply, ← sq, sqrt_sq_eq_abs]
  rw [covolume,covolume,before,after,volume,volume]
  change |o.toBasis.det ((g : U →ₗ[ℝ] U) ∘ b)| ≤ _
  rw [Module.Basis.det_comp, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hg

/-- Scores for all finite independent lists of lattice vectors, including
rank zero. Repetitions of a sublattice through different bases do not
affect the supremum. -/
def scores (D : AddSubgroup E) (k : ℝ) : Set ℝ :=
  {z | ∃ (r : ℕ) (w : Fin r → E), LinearIndependent ℝ w ∧ (∀ i, w i ∈ D) ∧
    z = r * log k - log (covolume w)}

def profile (D : AddSubgroup E) (k : ℝ) := sSup (scores D k)

omit [FiniteDimensional ℝ E] in
private theorem nonempty_scores (D : AddSubgroup E) (k : ℝ) : (scores D k).Nonempty :=
  ⟨_, 0, Fin.elim0, linearIndependent_empty_type, (fun i => Fin.elim0 i), rfl⟩

/-- The invariant τ(D) ≥ 1 bounds the supremum by the ambient rank times
the scale logarithm, even for a lattice with infinitely many sublattices. -/
theorem bounded_scores (D : AddSubgroup E) {k : ℝ} (hk : 1 ≤ k)
    (stable : ∀ {r} (w : Fin r → E), LinearIndependent ℝ w → (∀ i, w i ∈ D) → 1 ≤ covolume w) :
    BddAbove (scores D k) := by
  refine ⟨Module.finrank ℝ E * log k, ?_⟩
  rintro _ ⟨r,w,hw,mem,rfl⟩
  have rank : r ≤ Module.finrank ℝ E := by simpa using hw.fintype_card_le_finrank
  exact (sub_le_self _ (log_nonneg (stable w hw mem))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast rank) (log_nonneg hk))

def dualStep (v : E) (hv : ‖v‖ = 1) (s : ℝ) : E ≃ₗ[ℝ] E :=
  (stretchMap v (-s)).equivOfDetNeZero (by rw [stretch_det hv]; exact (exp_pos _).ne')

/-- The dual of a primal metric change is its inverse adjoint. -/
def dualRound (R : E ≃ₗ[ℝ] E) : E ≃ₗ[ℝ] E :=
  LinearEquiv.ofLinear R.symm.toLinearMap.adjoint R.toLinearMap.adjoint
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.comp_coe]; simp)
    (by rw [← LinearMap.adjoint_comp, LinearEquiv.comp_coe]; simp)

theorem dualRound_contract (R : E ≃ₗ[ℝ] E) (outward : ∀ x, ‖x‖ ≤ ‖R x‖) (x : E) :
    ‖dualRound R x‖ ≤ ‖x‖ := by
  let y := dualRound R x
  have h₁ : ‖R.symm y‖ ≤ ‖y‖ := by simpa using outward (R.symm y)
  have h₂ : ‖y‖^2 = ⟪x, R.symm y⟫_ℝ := by
    rw [← real_inner_self_eq_norm_sq]
    exact LinearMap.adjoint_inner_left R.symm.toLinearMap y x
  have h := h₂.le.trans ((real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_left h₁ (norm_nonneg x)))
  by_cases hz : ‖y‖ = 0
  · change ‖y‖ ≤ _
    rw [hz]
    exact norm_nonneg x
  · rw [sq] at h
    exact le_of_mul_le_mul_right h (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))

variable (D : AddSubgroup E) (T : E ≃ₗ[ℝ] E)

/-- Apply the exact dual contraction followed by the dual rounding map. -/
def nextLattice (hv : ‖v‖ = 1) (s : ℝ) :=
  D.map (((dualStep v hv s).trans T).toLinearMap.toAddMonoidHom)

private theorem paired (R : E ≃ₗ[ℝ] E) (hv : ‖v‖ = 1) (s : ℝ) (x y : E) :
    ⟪dualRound R (dualStep v hv s x), R (stretchMap v s y)⟫_ℝ = ⟪x,y⟫_ℝ := by
  change ⟪R.symm.toLinearMap.adjoint (stretchMap v (-s) x), R (stretchMap v s y)⟫_ℝ = _
  rw [LinearMap.adjoint_inner_left]
  change ⟪stretchMap v (-s) x, R.symm (R (stretchMap v s y))⟫_ℝ = _
  rw [LinearEquiv.symm_apply_apply]
  simp only [stretchMap_apply, inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, real_inner_self_eq_norm_sq, hv, exp_neg]
  rw [real_inner_comm x v]
  field_simp
  ring

/-- If D is the dual of the primal lattice, the updated subgroup is
exactly the dual of the stretched and rounded primal lattice. -/
theorem mem_next_iff (R : E ≃ₗ[ℝ] E) (hv : ‖v‖ = 1) (s : ℝ) (L : AddSubgroup E)
    (dual : ∀ x, x ∈ D ↔ ∀ y ∈ L, ∃ z : ℤ, ⟪x,y⟫_ℝ = z) (t : E) :
    t ∈ nextLattice D (dualRound R) hv s ↔
      ∀ y ∈ L, ∃ z : ℤ, ⟪t, R (stretchMap v s y)⟫_ℝ = z := by
  constructor
  · rintro ⟨x,hx,rfl⟩ y hy
    exact (paired R hv s x y).symm ▸ (dual x).mp hx y hy
  · intro ht
    let f := (dualStep v hv s).trans (dualRound R)
    obtain ⟨x,rfl⟩ := f.surjective t
    refine ⟨x,(dual x).mpr ?_,rfl⟩
    intro y hy
    exact paired R hv s x y ▸ ht y hy

private theorem transported (hv : ‖v‖ = 1) (s : ℝ) {w : Fin r → E}
    (hw : LinearIndependent ℝ w) (mem : ∀ i, w i ∈ D) :
    let w' := T ∘ stretchMap v (-s) ∘ w
    LinearIndependent ℝ w' ∧ (∀ i, w' i ∈ nextLattice D T hv s) := by
  let f := (dualStep v hv s).trans T
  exact ⟨hw.map' f.toLinearMap (LinearMap.ker_eq_bot.mpr f.injective), fun i => ⟨w i, mem i, rfl⟩⟩

theorem profile_mono (hv : ‖v‖ = 1) {s : ℝ} (hs : 0 ≤ s) (k : ℝ)
    (contract : ∀ x, ‖T x‖ ≤ ‖x‖)
    (bounded : BddAbove (scores (nextLattice D T hv s) k)) :
    profile D k ≤ profile (nextLattice D T hv s) k := by
  apply csSup_le (nonempty_scores D k)
  rintro _ ⟨r,w,hw,mem,rfl⟩
  obtain ⟨hi, hm⟩ := transported D T hv s hw mem
  have h₁ := covolume_mono hv hs w
  have h₂ := covolume_contract T contract (hw.map' (dualStep v hv s).toLinearMap
    (LinearMap.ker_eq_bot.mpr (dualStep v hv s).injective))
  have hpos := Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent hi).det_pos
  exact (sub_le_sub_left (log_le_log hpos (h₂.trans h₁)) _).trans
    (le_csSup bounded ⟨r, _, hi, hm, rfl⟩)

theorem profile_gain (hv : ‖v‖ = 1) (s k : ℝ) (contract : ∀ x, ‖T x‖ ≤ ‖x‖)
    (bounded : BddAbove (scores (nextLattice D T hv s) k))
    {w : Fin r → E} (hw : LinearIndependent ℝ w) (mem : ∀ i, w i ∈ D)
    (attains : profile D k = r * log k - log (covolume w))
    (contains : v ∈ Submodule.span ℝ (range w)) :
    profile D k + s ≤ profile (nextLattice D T hv s) k := by
  obtain ⟨hi,hm⟩ := transported D T hv s hw mem
  have h := covolume_contract T contract (hw.map' (dualStep v hv s).toLinearMap
    (LinearMap.ker_eq_bot.mpr (dualStep v hv s).injective))
  change covolume (T ∘ stretchMap v (-s) ∘ w) ≤ covolume (stretchMap v (-s) ∘ w) at h
  rw [covolume_of_mem hv s w contains] at h
  have hlog := log_le_log (Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent hi).det_pos) h
  change log (covolume (T ∘ stretchMap v (-s) ∘ w)) ≤ log (exp (-s) * covolume w) at hlog
  have hp : 0 < covolume w := Real.sqrt_pos.mpr (Matrix.posDef_gram_of_linearIndependent hw).det_pos
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at hlog
  rw [attains]
  apply le_trans _ (le_csSup bounded ⟨r, _, hi, hm, rfl⟩)
  linarith only [hlog]

open GaussianTree Scales

/-- Instantiate the two profile hypotheses of `GaussianPrice.stretch_transition`
for the actual old and rounded dual lattices. At the tested scale it
suffices to exhibit one maximizing section containing the chosen
direction. Boundedness follows from the new dual's minimum determinant. -/
theorem state_change {p : Parameters} {a b : State p} (R : E ≃ₗ[ℝ] E)
    (outward : ∀ x, ‖x‖ ≤ ‖R x‖) (hv : ‖v‖ = 1) {i : ℕ} (hi : i < p.J)
    (scale : ℕ → ℝ) (large : ∀ j < p.J, 1 ≤ scale j)
    (old : ∀ j < p.J, a.profile j = profile D (scale j))
    (new : ∀ j < p.J, b.profile j =
      profile (nextLattice D (dualRound R) hv (step p.c p.J)) (scale j))
    (stable : ∀ {r} (w : Fin r → E), LinearIndependent ℝ w →
      (∀ l, w l ∈ nextLattice D (dualRound R) hv (step p.c p.J)) → 1 ≤ covolume w)
    {w : Fin r → E} (hw : LinearIndependent ℝ w) (mem : ∀ l, w l ∈ D)
    (attains : profile D (scale i) = r * log (scale i) - log (covolume w))
    (contains : v ∈ Submodule.span ℝ (range w)) :
    (∀ j < p.J, a.profile j ≤ b.profile j) ∧ a.profile i + step p.c p.J ≤ b.profile i := by
  have hs := (mul_nonneg (div_nonneg p.small.le (by norm_num)) (delta_pos _).le).trans
    (step_bounds p.small p.small' p.J).1
  constructor
  · intro j hj
    rw [old j hj, new j hj]
    exact profile_mono D _ hv hs _ (dualRound_contract R outward) (bounded_scores _ (large j hj) stable)
  · rw [old i hi, new i hi]
    exact profile_gain D _ hv _ _ (dualRound_contract R outward) (bounded_scores _ (large i hi) stable)
      hw mem attains contains

end IPGeometry.GaussianProfile
