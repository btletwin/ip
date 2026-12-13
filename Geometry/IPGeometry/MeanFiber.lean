import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Positivity

/-!
# Passing a finite Minkowski cover to the fiber at the mean

The last part of Corollary 2.2 uses two limits. For a fixed dilation
take the empirical mean to the true mean. Next decrease the dilation to
the limiting value. Compactness supplies a convergent subsequence of
points of the body for each target, so closedness of the translating set
suffices. The finite covering theorem and the construction of the samples
are separate from these two steps.
-/

open Set Filter Topology
open scoped Pointwise

noncomputable section

namespace IPGeometry.MeanFiber

variable {U H E : Type*} [NormedAddCommGroup U]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup E] [NormedSpace ℝ E]

def fiber (B : Set (U × H)) (u : U) : Set H := {x | (u,x) ∈ B}

variable {B : Set (U × H)} {Γ : Set H} {u : U}

private theorem target_iff {z : H} {ρ : ℝ} {D : Set H} :
    z ∈ Γ + ρ • D ↔ ∃ x ∈ D, z - ρ • x ∈ Γ := by
  constructor
  · intro hz
    obtain ⟨g,hg,y,hy,rfl⟩ := mem_add.mp hz
    obtain ⟨x,hx,rfl⟩ := mem_smul_set.mp hy
    exact ⟨x,hx,by rwa [add_sub_cancel_right]⟩
  · rintro ⟨x,hx,hg⟩
    exact mem_add.mpr ⟨_,hg,_,mem_smul_set.mpr ⟨_,hx,rfl⟩,sub_add_cancel _ _⟩

/-- Simultaneous convergence of the base point and the covering scale.
The cover is only needed in a tail of the sequence. -/
theorem cover_limit (hB : IsCompact B) (hΓ : IsClosed Γ)
    {v : ℕ → U} {r : ℕ → ℝ} {ρ : ℝ} (hv : Tendsto v atTop (𝓝 u))
    (hr : Tendsto r atTop (𝓝 ρ))
    (hc : ∀ᶠ i in atTop, Γ + r i • fiber B (v i) = univ) :
    Γ + ρ • fiber B u = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨N,hN⟩ := eventually_atTop.1 hc
  have hi (i : ℕ) : ∃ x, (v (i+N),x) ∈ B ∧ z - r (i+N) • x ∈ Γ :=
    target_iff.mp (eq_univ_iff_forall.mp (hN (i+N) (Nat.le_add_left _ _)) z)
  choose x hx hxΓ using hi
  obtain ⟨⟨w,y⟩,hwy,φ,hφ,hlim⟩ :=
    hB.tendsto_subseq (x := fun i => (v (i+N),x i)) hx
  have hidx := (tendsto_add_atTop_nat N).comp hφ.tendsto_atTop
  have he : w = u := tendsto_nhds_unique hlim.fst_nhds (hv.comp hidx)
  subst w
  refine target_iff.mpr ⟨y,hwy,?_⟩
  have hsub : Tendsto (fun i => z - r (φ i + N) • x (φ i)) atTop (𝓝 (z - ρ • y)) :=
    tendsto_const_nhds.sub ((hr.comp hidx).smul hlim.snd_nhds)
  exact hΓ.mem_of_tendsto hsub (Eventually.of_forall fun i => hxΓ (φ i))

variable [NormedSpace ℝ U] {m : ℕ}

/-- Arithmetic mean of a nonempty finite sample, allowing repetitions. -/
def avg (x : Fin (m+1) → E) : E := ∑ i, ((m:ℝ)+1)⁻¹ • x i

def minkowski (D : Fin (m+1) → Set H) : Set H :=
  {z | ∃ x : Fin (m+1) → H, (∀ i, x i ∈ D i) ∧ avg x = z}

/-- Convexity couples the two coordinate averages. -/
theorem average_subset (hconv : Convex ℝ B) (v : Fin (m+1) → U) :
    minkowski (fun i => fiber B (v i)) ⊆ fiber B (avg v) := by
  rintro _ ⟨x,hx,rfl⟩
  have hs : ∑ _i : Fin (m+1), ((m:ℝ)+1)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one, mul_inv_cancel₀ (by positivity)]
  have hh := hconv.sum_mem (z := fun i => (v i,x i)) (fun _ _ => by positivity)
    hs (fun i _ => hx i)
  have he : (∑ i, ((m:ℝ)+1)⁻¹ • (v i,x i)) = (avg v, avg x) := by
    apply Prod.ext <;> simp only [Prod.fst_sum, Prod.snd_sum, Prod.smul_mk, avg]
  rw [he] at hh
  exact hh

theorem average_cover (hconv : Convex ℝ B) {v : Fin (m+1) → U} {ρ : ℝ}
    (hc : Γ + ρ • minkowski (fun i => fiber B (v i)) = univ) :
    Γ + ρ • fiber B (avg v) = univ := by
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,hx,hg⟩ := target_iff.mp (eq_univ_iff_forall.mp hc z)
  exact target_iff.mpr ⟨x,average_subset hconv v hx,hg⟩

private theorem scaled_subset (D : Fin (m+1) → Set H) (b : ℝ) :
    minkowski (fun i => b • D i) ⊆ b • minkowski D := by
  rintro _ ⟨x,hx,rfl⟩
  choose y hy hxy using fun i => mem_smul_set.mp (hx i)
  refine mem_smul_set.mpr ⟨avg y,⟨y,hy,rfl⟩,?_⟩
  rw [avg, avg, Finset.smul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_comm, hxy i]

/-- Undo the dilation of the lattice and the individual sampled fibers. -/
theorem scaled_average_cover (hconv : Convex ℝ B) {v : Fin (m+1) → U}
    {t b : ℝ} (ht : 0 < t)
    (hc : t • Γ + (2:ℝ) • minkowski (fun i => b • fiber B (v i)) = univ) :
    Γ + (2*b/t) • fiber B (avg v) = univ := by
  apply average_cover hconv
  apply eq_univ_of_forall
  intro z
  obtain ⟨x,hx,hg⟩ := target_iff.mp (eq_univ_iff_forall.mp hc (t • z))
  obtain ⟨y,hy,rfl⟩ := mem_smul_set.mp (scaled_subset (fun i => fiber B (v i)) b hx)
  obtain ⟨g,hg,he⟩ := mem_smul_set.mp hg
  refine target_iff.mpr ⟨y,hy,?_⟩
  have h : g = z - (2*b/t) • y := by
    apply (smul_right_inj ht.ne').mp
    rw [smul_sub, smul_smul, mul_div_cancel₀ _ ht.ne', ← smul_smul]
    exact he
  rwa [← h]

variable {N : ℕ → ℕ} {samples : (k : ℕ) → Fin (N k + 1) → U}

/-- Finite average covers with a varying radius pass to the limiting fiber. -/
theorem of_samples (hB : IsCompact B) (hconv : Convex ℝ B) (hΓ : IsClosed Γ)
    (hv : Tendsto (fun k => avg (samples k)) atTop (𝓝 u))
    {r : ℕ → ℝ} {ρ : ℝ} (hr : Tendsto r atTop (𝓝 ρ))
    (hc : ∀ᶠ k in atTop, Γ + r k • minkowski (fun i => fiber B (samples k i)) = univ) :
    Γ + ρ • fiber B u = univ :=
  cover_limit hB hΓ hv hr (hc.mono fun _ h => average_cover hconv h)

/-- In the normalization of Corollary 2.2 the dilated translating set
is tΓ. The finite covers need only hold eventually for each fixed b,
with no uniform sample size requirement as b approaches √I₀/2. -/
theorem of_scaled_samples (hB : IsCompact B) (hconv : Convex ℝ B) (hΓ : IsClosed Γ)
    {t I₀ : ℝ} (ht : 0 < t)
    (hv : Tendsto (fun k => avg (samples k)) atTop (𝓝 u))
    (hc : ∀ b : ℝ, Real.sqrt I₀ / 2 < b → ∀ᶠ k in atTop,
      t • Γ + (2:ℝ) • minkowski (fun i => b • fiber B (samples k i)) = univ) :
    Γ + (Real.sqrt I₀ / t) • fiber B u = univ := by
  have hfixed (b : ℝ) (hb : Real.sqrt I₀ / 2 < b) :
      Γ + (2*b/t) • fiber B u = univ :=
    cover_limit hB hΓ hv tendsto_const_nhds
      ((hc b hb).mono fun _ h => scaled_average_cover hconv ht h)
  let b (i : ℕ) := Real.sqrt I₀ / 2 + 1 / ((i:ℝ)+1)
  have hb : Tendsto b atTop (𝓝 (Real.sqrt I₀ / 2)) := by
    simpa [b] using (tendsto_const_nhds (x := Real.sqrt I₀ / 2)).add
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hr : Tendsto (fun i => 2*b i/t) atTop (𝓝 (Real.sqrt I₀ / t)) := by
    simpa only [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 from two_ne_zero)] using
      ((tendsto_const_nhds (x := (2:ℝ))).mul hb).div_const t
  exact cover_limit hB hΓ tendsto_const_nhds hr
    (Eventually.of_forall fun i => hfixed (b i) (lt_add_of_pos_right _ (by positivity)))

end IPGeometry.MeanFiber
