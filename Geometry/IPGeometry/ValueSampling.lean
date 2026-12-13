import IPGeometry.ContinuousValue
import IPGeometry.Empirical

/-!
# Simultaneous sampling for a lattice in any positive rank

The error event quantifies over all regularized forms on a single draw.
The basis, accuracy and confidence are the only inputs. The metric,
Haar law, range, bias and comparisons are constructed in the proof.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace IPGeometry.Forms

open IPGeometry.Sampling IPGeometry.TorusGrid

variable {m d p : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m)) {Q : Mat m}

theorem regular_limit (hm : 0 < m) (hd : 0 < d) (h : Regular d Q) :
    Tendsto (fun p => mean (observation e p Q)) atTop (𝓝 (value e Q)) := by
  obtain ⟨T,ht⟩ := realize hm hd h
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := ⟨rfl⟩
  rw [value_eq_Haar e T ht (haar (e.map T)) h.toTraced]
  exact mean_tendsto_Haar e T ht (haar (e.map T)) h.toTraced

theorem regular_grid (hm : 0 < m) (hd : 0 < d) (hp : 20*d ≤ p) (h : Regular d Q) :
    Grid (observation e p Q) (value e Q) (1/d) := by
  obtain ⟨T,ht⟩ := realize hm hd h
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := ⟨rfl⟩
  rw [value_eq_Haar e T ht (haar (e.map T)) h.toTraced]
  refine grid_Haar e T ht _ h.toTraced (by positivity) ?_ ?_
  · exact (div_le_iff₀ (by positivity)).mpr (by rw [one_mul]; exact_mod_cast hd)
  · rw [one_div, div_inv_eq_mul]
    exact_mod_cast hp

theorem sample_bound (hm : 0 < m) (hd : 4 ≤ d) (hp : 20*d ≤ p) (k : ℕ) :
    Rare (Fin (draws d (bits m d) k) → Fin m → Fin p) k (fun ω =>
      ∃ Q : Domain m d, 6*(1/(d:ℝ))*value e Q.val <
        |sample (observation e p Q.val) ω - value e Q.val|) := by
  have dp : 0 < d := by omega
  letI : NeZero p := ⟨by omega⟩
  apply uniform_estimate (X := fun Q => observation e p Q.val)
    (F := fun Q => value e Q.val) hm hd _ k
  constructor
  · exact fun Q => regular_grid e hm dp hp Q.property
  · exact fun Q R h z => distanceSq_compare _ _ Q.property.toTraced R.property.toTraced
      (by positivity) h
  · exact fun Q R h => limit_compare e (by positivity) Q.property.toTraced R.property.toTraced h
      (regular_limit e hm dp Q.property) (regular_limit e hm dp R.property)

end IPGeometry.Forms
