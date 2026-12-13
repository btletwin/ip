import IPGeometry.ValueSampling
import IPGeometry.Singular

/-!
# Comparing the empirical optimum to the lattice functional

The supremum defining the functional ranges over the entire positive
semidefinite trace-one slice. Only the empirical problem is regularized.
A sample that works simultaneously permits a data-dependent choice of
the returned form.
-/

open Filter Topology MeasureTheory
noncomputable section
namespace IPGeometry.Forms

open IPGeometry.Sampling IPGeometry.TorusGrid

variable {m d N : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

def fullValue : ℝ := ⨆ Q : {Q : Mat m // Traced Q}, value e Q.val

theorem regular_positive {Q : Mat m} (hm : 0 < m) (hd : 0 < d) (h : Regular d Q) :
    0 < value e Q := by
  obtain ⟨T,ht⟩ := realize hm hd h
  letI : MeasurableSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := borel _
  letI : BorelSpace (EuclideanSpace ℝ (Fin m) ⧸ lattice (e.map T)) := ⟨rfl⟩
  rw [value_eq_Haar e T ht (haar (e.map T)) h.toTraced]
  let x := e.equivFun.symm (fun _ => (1:ℝ)/2)
  have hx : x ∉ lattice e := by
    intro hx
    obtain ⟨z,hz⟩ := AddMonoidHom.mem_range.mp (show x ∈ (vector e).range from hx)
    have hz' : (fun i => (z i : ℝ)) = fun _ => (1:ℝ)/2 := e.equivFun.symm.injective hz
    have he : (z ⟨0,hm⟩ : ℝ) = 1/2 := congrFun hz' ⟨0,hm⟩
    have hl : 0 < z ⟨0,hm⟩ := by exact_mod_cast (show (0:ℝ) < z ⟨0,hm⟩ by linarith)
    have hu : z ⟨0,hm⟩ < 1 := by exact_mod_cast (show (z ⟨0,hm⟩ : ℝ) < 1 by linarith)
    omega
  have hx' : T x ∉ lattice (e.map T) := by
    rw [map_lattice e T]
    rintro ⟨z,hz,he⟩
    exact hx (T.injective he ▸ hz)
  have hb := haar_range (e.map T) (QuotientAddGroup.mk' _ (T x))
  obtain ⟨y,hy,he⟩ := closest (e.map T) (T x)
  rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.norm_mk, he] at hb
  have hn : T x - y ≠ 0 := sub_ne_zero.mpr (by rintro he; exact hx' (he.symm ▸ hy))
  linarith only [hb, sq_pos_of_pos (norm_pos_iff.mpr hn)]

theorem le_fullValue {Q : Mat m} (hm : 0 < m)
    (hq : Traced Q) : value e Q ≤ fullValue e := by
  have hb : BddAbove (Set.range fun R : {R : Mat m // Traced R} => value e R.val) := by
    refine ⟨m*value e (uniform m),?_⟩
    rintro _ ⟨R,rfl⟩
    have hp : 0 < (m:ℝ) := by positivity
    refine limit_compare e hp R.property (trace_uniform hm) ?_
      (mean_tendsto e hm R.property) (mean_tendsto e hm (trace_uniform hm))
    intro x
    rw [eval_uniform, mul_div_cancel₀ _ hp.ne']
    exact R.property.eval_le_energy x
  exact le_ciSup hb ⟨Q,hq⟩

theorem mix_lower {Q : Mat m} (hm : 0 < m) (hd : 0 < d)
    (hq : Traced Q) :
    (1-1/(d:ℝ))*value e Q ≤ value e (mix Q (uniform m) (1/d)) := by
  apply le_of_tendsto_of_tendsto ((mean_tendsto e hm hq).const_mul _)
    (mean_tendsto e hm (regularize hq hm hd).toTraced)
  exact Eventually.of_forall fun p => by
    change (1-1/(d:ℝ))*mean (observation e p Q) ≤ mean (observation e p _)
    rw [mean,mean,← mul_div_assoc, Finset.mul_sum]
    exact div_le_div_of_nonneg_right
      (Finset.sum_le_sum fun _ _ => distanceSq_regularize _ _ hq hm hd) (by positivity)

def AccurateSample (d : ℕ) (ω : Fin N → Vec m) : Prop :=
  ∀ R : Domain m d, |empirical (lattice e) ω R.val - value e R.val| ≤
    6*(1/(d:ℝ))*value e R.val

def NearBest (d : ℕ) (ω : Fin N → Vec m) (Q : Mat m) : Prop :=
  Regular d Q ∧ optimum (lattice e) ω {R | Regular d R} ≤
    empirical (lattice e) ω Q + 1/(d:ℝ)*empirical (lattice e) ω (uniform m)

end IPGeometry.Forms
