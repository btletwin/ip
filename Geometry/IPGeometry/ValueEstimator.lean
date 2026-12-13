import IPGeometry.ValueAccuracy
import IPGeometry.Singular
import IPGeometry.RationalCost
import IPGeometry.EmpiricalGrid
import IPGeometry.RandomBits
import IPGeometry.RealSelection

/-!
# A reference value estimate at the precision needed by lattice search

The output is the rational empirical value of a maximizing regular
candidate on an explicit finite grid. The definitions use choice for
the maximum and nearest vectors. This file concerns accuracy and the
number of random bits. Computing the output within the desired bit
budget requires a separate implementation.
-/

noncomputable section
namespace IPGeometry.Estimator

open IPGeometry.Forms IPGeometry.Sampling IPGeometry.TorusGrid
open IPGeometry.RationalCost IPGeometry.RealSelection

variable {m p N : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

def denom (J : ℕ) : ℕ := 1000*(J+1)

theorem denom_bound (J : ℕ) : 1000 ≤ denom J := by unfold denom; omega

theorem tolerance (J : ℕ) : 100*(1/(denom J:ℝ)) = epsilon J := by
  simp only [denom, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, epsilon, D]
  field_simp
  ring

def trials (m J k : ℕ) := draws (denom J) (bits m (denom J)) k
def precision (J : ℕ) := width (denom J)
def coinCount (m J k : ℕ) := trials m J k * (m * precision J)
abbrev Experiment (m J k : ℕ) := Fin (trials m J k) → Fin m → Fin (2^precision J)

def Valid (J : ℕ) (ω : Fin N → Fin m → Fin p) (q : ℚ) : Prop :=
  ∃ u : EmpiricalGrid.Code m (denom J),
    NearBest e (denom J) (fun i => gridPoint e (ω i)) (EmpiricalGrid.form u) ∧
    (∀ w : EmpiricalGrid.Code m (denom J), Regular (denom J) (EmpiricalGrid.form w) →
      empirical (lattice e) (fun i => gridPoint e (ω i)) (EmpiricalGrid.form w) ≤ (q:ℝ)) ∧
    (q:ℝ) = empirical (lattice e) (fun i => gridPoint e (ω i)) (EmpiricalGrid.form u)

theorem valid_exists (hm : 0 < m) (he : RationalBasis e) (J : ℕ)
    (ω : Fin N → Fin m → Fin p) : ∃ q, Valid e J ω q := by
  have hd := denom_bound J
  obtain ⟨u,hr,hbest,hopt,_⟩ := EmpiricalGrid.maximum (lattice e)
    (fun i => gridPoint e (ω i)) hm (show 4 ≤ denom J by omega)
  have hq : RationalMatrix (EmpiricalGrid.form u) := ⟨EmpiricalGrid.rational u,fun _ _ => rfl⟩
  obtain ⟨q,hq'⟩ := empirical_rational hm (by omega) he hq hr ω
  refine ⟨q,u,⟨hr,?_⟩,?_,hq'⟩
  · rwa [one_div, ← div_eq_inv_mul]
  · rw [hq']
    exact hbest

def estimate (hm : 0 < m) (he : RationalBasis e) (J : ℕ)
    (ω : Fin N → Fin m → Fin p) : ℚ :=
  (valid_exists e hm he J ω).choose

def Within (J : ℕ) (q : ℚ) : Prop :=
  (1-epsilon J)*fullValue e ≤ (q:ℝ) ∧ (q:ℝ) ≤ (1+epsilon J)*fullValue e

theorem valid_accuracy (hm : 0 < m) (J : ℕ) (ω : Fin N → Fin m → Fin p)
    (ha : AccurateSample e (denom J) (fun i => gridPoint e (ω i)))
    {q : ℚ} (hq : Valid e J ω q) : Within e J q := by
  obtain ⟨u,hbest,_,he⟩ := hq
  unfold Within
  rw [he, ← tolerance]
  exact accuracy e hm (denom_bound J) ha hbest

theorem failure (hm : 0 < m) (he : RationalBasis e) (J k : ℕ) :
    Rare (Experiment m J k) k (fun ω => ¬ Within e J (estimate e hm he J ω)) := by
  have hd := denom_bound J
  have hp := (width_bounds (show 0 < denom J by omega)).1
  apply (sample_bound e hm (by omega) hp k).mono
  intro ω bad
  by_contra h
  apply bad
  refine valid_accuracy e hm J ω ?_ (valid_exists e hm he J ω).choose_spec
  exact fun Q => le_of_not_gt fun hf => h ⟨Q,hf⟩

end IPGeometry.Estimator
