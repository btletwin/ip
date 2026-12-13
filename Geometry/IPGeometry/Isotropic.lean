import IPGeometry.CoveringProblems

/-!
# Width of isotropic bodies and the one-dimensional stable covering

The centered second moment gives a bound on each projected interval.
Its half-scale dilate has length at least one in every unit direction.
In dimension one the generating vector of a stable lattice is unit, so
the projected cover lifts to the full line.
-/

open MeasureTheory Set
open scoped Pointwise InnerProductSpace

noncomputable section

namespace IPGeometry.CoveringProblems

variable {n : ℕ} {D : Set (Space n)}

theorem Body.volume_pos (hD : Body D) : 0 < (volume D).toReal := by
  have hv : 0 < volume D :=
    lt_of_lt_of_le (isOpen_interior.measure_pos volume hD.2.2) (measure_mono interior_subset)
  exact ENNReal.toReal_pos hv.ne' hD.1.measure_lt_top.ne

/-- Integrate the nonnegative product of distances to the two endpoints
and use the zero first moment. -/
theorem Isotropic.variance_bound (hD : Isotropic D) (v : Space n) {a b : ℝ}
    (h : ∀ x ∈ D, a ≤ ⟪v,x⟫_ℝ ∧ ⟪v,x⟫_ℝ ≤ b) : ‖v‖^2 ≤ -(a*b) := by
  have f : Continuous (fun x : Space n => ⟪v,x⟫_ℝ) := continuous_const.inner continuous_id
  have hsq : IntegrableOn (fun x => ⟪v,x⟫_ℝ^2) D :=
    (f.pow 2).continuousOn.integrableOn_compact hD.1.1
  have hlin : Integrable (fun x => (a+b)*⟪v,x⟫_ℝ) (volume.restrict D) :=
    (continuous_const.mul f).continuousOn.integrableOn_compact hD.1.1
  have hc : Integrable (fun _ => -(a*b)) (volume.restrict D) :=
    integrableOn_const hD.1.1.measure_lt_top.ne
  apply le_of_mul_le_mul_left _ hD.1.volume_pos
  calc
    _ = ∫ x in D, ⟪v,x⟫_ℝ^2 := (hD.2 v).2.symm
    _ ≤ ∫ x in D, ((a+b)*⟪v,x⟫_ℝ + -(a*b)) := by
      apply setIntegral_mono_on hsq (hlin.add hc) hD.1.1.measurableSet
      intro x hx
      have hh := h x hx
      simp only [Pi.add_apply]
      nlinarith only [mul_nonneg (sub_nonneg.mpr hh.2) (sub_nonneg.mpr hh.1)]
    _ = _ := by
      rw [integral_add hlin hc, integral_const_mul, (hD.2 v).1, mul_zero, zero_add,
        setIntegral_const, smul_eq_mul]
      rfl

theorem Isotropic.width_bound (hD : Isotropic D) (v : Space n) {a b : ℝ}
    (h : ∀ x ∈ D, a ≤ ⟪v,x⟫_ℝ ∧ ⟪v,x⟫_ℝ ≤ b) : 2*‖v‖ ≤ b-a := by
  obtain ⟨x,hx⟩ := hD.1.2.2.mono interior_subset
  have hba := (h x hx).1.trans (h x hx).2
  apply le_of_sq_le_sq _ (sub_nonneg.mpr hba)
  nlinarith only [hD.variance_bound v h, sq_nonneg (a+b)]

/-- The whole interval occurs as the projection, including both extremes. -/
theorem Isotropic.projection_interval (hD : Isotropic D) (v : Space n) :
    ∃ a b : ℝ, (fun x => ⟪v,x⟫_ℝ) '' D = Icc a b ∧ 2*‖v‖ ≤ b-a := by
  have hn : D.Nonempty := hD.1.2.2.mono interior_subset
  have f : Continuous (fun x : Space n => ⟪v,x⟫_ℝ) := continuous_const.inner continuous_id
  obtain ⟨x,hx,hlo⟩ := hD.1.1.exists_isMinOn hn f.continuousOn
  obtain ⟨y,hy,hhi⟩ := hD.1.1.exists_isMaxOn hn f.continuousOn
  have bounds (z : Space n) (hz : z ∈ D) :
      ⟪v,x⟫_ℝ ≤ ⟪v,z⟫_ℝ ∧ ⟪v,z⟫_ℝ ≤ ⟪v,y⟫_ℝ :=
    ⟨isMinOn_iff.mp hlo z hz, isMaxOn_iff.mp hhi z hz⟩
  refine ⟨_,_,?_,hD.width_bound v bounds⟩
  apply Subset.antisymm
  · rintro _ ⟨z,hz,rfl⟩
    exact bounds z hz
  · have hc : Convex ℝ ((fun z => ⟪v,z⟫_ℝ) '' D) :=
      hD.1.2.1.linear_image (innerSL ℝ v).toLinearMap
    exact hc.ordConnected.out ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩

/-- Integer translates of each projected interval cover the real line. -/
theorem Isotropic.projected_cover (hD : Isotropic D) {v : Space n} (hv : ‖v‖ = 1)
    {ρ : ℝ} (hρ : 1/2 ≤ ρ) (r : ℝ) :
    ∃ k : ℤ, ∃ x ∈ D, (k:ℝ) + ρ*⟪v,x⟫_ℝ = r := by
  obtain ⟨a,b,hi,hw⟩ := hD.projection_interval v
  rw [hv] at hw
  have hp : 0 < ρ := by linarith
  have hwidth : 1 ≤ ρ*(b-a) := by nlinarith
  let k := ⌊r - ρ*a⌋
  have hk : (k:ℝ) ≤ r - ρ*a := Int.floor_le _
  have hk' : r - ρ*a < (k:ℝ) + 1 := Int.lt_floor_add_one _
  have hh : (r-k)/ρ ∈ Icc a b :=
    ⟨(le_div_iff₀ hp).mpr (by linarith), (div_le_iff₀ hp).mpr (by linarith)⟩
  rw [← hi] at hh
  obtain ⟨x,hx,he⟩ := hh
  refine ⟨k,x,hx,?_⟩
  change ⟪v,x⟫_ℝ = (r-k)/ρ at he
  rw [he, mul_div_cancel₀ _ hp.ne']
  exact add_sub_cancel _ _

/-- The dimension-one case holds for all stable lattices and every
dilation at least one half. -/
theorem stable_one_scaled {L D : Set (Space 1)} (hL : IsStable L) (hD : Isotropic D)
    {ρ : ℝ} (hρ : 1/2 ≤ ρ) : L + ρ • D = univ := by
  obtain ⟨e,hgen,hdet⟩ := hL.1
  rw [gramDet, Matrix.det_fin_one] at hdet
  change ⟪e 0,e 0⟫_ℝ = 1 at hdet
  have hnorm : ‖e 0‖ = 1 := by
    rw [real_inner_self_eq_norm_sq] at hdet
    nlinarith [norm_nonneg (e 0)]
  have repr (z : Space 1) : ⟪e 0,z⟫_ℝ • e 0 = z := by
    have hz := e.sum_repr z
    rw [Fin.sum_univ_one] at hz
    rw [← hz, real_inner_smul_right, hdet, mul_one]
  apply eq_univ_of_forall
  intro z
  obtain ⟨k,x,hx,he⟩ := hD.projected_cover hnorm hρ ⟪e 0,z⟫_ℝ
  have hk : (k:ℝ) • e 0 ∈ L := by
    rw [hgen]
    exact ⟨fun _ => k, Fin.sum_univ_one _⟩
  refine mem_add.mpr ⟨_,hk,_,mem_smul_set.mpr ⟨x,hx,rfl⟩,?_⟩
  have hz := congrArg (fun r : ℝ => r • e 0) he
  simpa only [add_smul, mul_smul, repr] using hz

theorem stable_one {L D : Set (Space 1)} (hL : IsStable L) (hD : Isotropic D) :
    L + (1:ℝ) • D = univ :=
  stable_one_scaled hL hD (by norm_num)

end IPGeometry.CoveringProblems
