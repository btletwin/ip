import IPGeometry.FormMetric
import IPGeometry.UniformEstimate
import IPGeometry.TorusMeasure

/-!
# A common sequence of residue grids for all positive definite forms

The grid coordinates are independent of the metric. With the metric
chosen by Q, the limit of their finite means is the Haar integral of the
squared distance on the transformed torus. This identity also makes
order comparison possible without any choice of fundamental domain.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace IPGeometry.Forms

open IPGeometry.Sampling IPGeometry.TorusGrid

variable {m d p : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

def gridPoint (c : Fin m → Fin p) : Vec m :=
  (p:ℝ)⁻¹ • ∑ i, ((c i).val : ℝ) • e i

def observation (p : ℕ) (Q : Mat m) (c : Fin m → Fin p) : ℝ :=
  distanceSq (lattice e) Q (gridPoint e c)

def value (Q : Mat m) : ℝ :=
  limUnder atTop fun p => mean (observation e p Q)

variable {Q : Mat m}
    (T : Vec m ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m)) (ht : ∀ x, ‖T x‖^2 = eval Q x)

theorem map_lattice (z : EuclideanSpace ℝ (Fin m)) :
    z ∈ lattice (e.map T) ↔ ∃ y ∈ lattice e, T y = z := by
  constructor
  · intro hz
    obtain ⟨a,rfl⟩ := (mem_lattice _).mp hz
    refine ⟨_,(mem_lattice e).mpr ⟨a,rfl⟩,?_⟩
    simp [map_sum]
  · rintro ⟨y,hy,rfl⟩
    obtain ⟨a,rfl⟩ := (mem_lattice _).mp hy
    exact (mem_lattice _).mpr ⟨a,by simp [map_sum]⟩

section Measure

variable [MeasurableSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T))] [BorelSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T))] (μ : Measure (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)))
    [IsProbabilityMeasure μ] [μ.IsAddLeftInvariant]

include ht

theorem grid_Haar (h : Traced Q) {b : ℝ}
    (hb : 0 < b) (hu : b ≤ 1) (hp : 20/b ≤ (p:ℝ)) :
    Grid (observation e p Q) (f μ) b := by
  have hcost := metric_cost h (lattice e) (lattice (e.map T)) T ht (map_lattice e T)
  constructor
  · intro c
    refine ⟨distanceSq_nonneg h _ _,?_⟩
    rw [observation, hcost, ← QuotientAddGroup.norm_mk]
    exact sq_le_four μ _
  · have h : observation e p Q = fun c : Fin m → Fin p =>
        Metric.infDist ((p:ℝ)⁻¹ • ∑ i, ((c i).val : ℝ) • (e.map T) i) (lattice (e.map T) : Set _)^2 := by
      funext c
      rw [observation, hcost]
      simp [gridPoint, map_sum]
    rw [h]
    exact relative_residues (e.map T) μ hb hu hp

theorem mean_tendsto_Haar (h : Traced Q) :
    Tendsto (fun p => mean (observation e p Q)) atTop (𝓝 (f μ)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hf := f_nonneg μ
  let b := min 1 (ε/(f μ + 1))
  have hb : 0 < b := by unfold b; positivity
  have he : b * f μ < ε := by
    have hs : b*(f μ+1) ≤ ε :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (20/b))] with p hp
  rw [Real.dist_eq]
  exact (grid_Haar e T ht μ h hb (min_le_left _ _) hp).bias.trans_lt he

theorem value_eq_Haar (h : Traced Q) : value e Q = f μ :=
  (mean_tendsto_Haar e T ht μ h).limUnder_eq

end Measure

theorem limit_compare {Q R : Mat m} {a : ℝ} (ha : 0 < a)
    (hQ : Traced Q) (hR : Traced R) (le : ∀ x, eval Q x ≤ a * eval R x)
    (q : Tendsto (fun p => mean (observation e p Q)) atTop (𝓝 (value e Q)))
    (r : Tendsto (fun p => mean (observation e p R)) atTop (𝓝 (value e R))) :
    value e Q ≤ a * value e R := by
  apply le_of_tendsto_of_tendsto q (r.const_mul a)
  exact Eventually.of_forall fun p => by
    change mean (observation e p Q) ≤ a * mean (observation e p R)
    rw [mean,mean,← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun _ _ => distanceSq_compare _ _ hQ hR ha le) (by positivity)

end IPGeometry.Forms
