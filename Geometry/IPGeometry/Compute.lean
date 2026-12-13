import IPGeometry.ValueMain
import IPGeometry.ClosestBox
import IPGeometry.RegularTest

/-!
# Executing the finite estimator using rational arithmetic

Each candidate is tested by symmetric elimination. The score of an
admissible form uses the certified finite closest-vector search. Invalid
candidates score zero, which cannot increase the maximum.
-/

namespace IPGeometry.Estimator

open Finset IPGeometry.Forms IPGeometry.TorusGrid IPGeometry.RationalCost

variable {m p N d : ℕ}

def score (A B : Entries m) (ω : Fin N → Fin m → Fin p)
    (u : EmpiricalGrid.Code m d) : ℚ :=
  match PSD.regularTest d (EmpiricalGrid.rational u) with
  | true => empiricalCost d A B (EmpiricalGrid.rational u) ω
  | false => 0

def compute (d : ℕ) (A B : Entries m) (ω : Fin N → Fin m → Fin p) : ℚ :=
  (univ : Finset (EmpiricalGrid.Code m d)).sup' ⟨fun _ _ => ⟨0,Nat.succ_pos _⟩,mem_univ _⟩ (score A B ω)

variable {e : Module.Basis (Fin m) ℝ (Vec m)} {A B : Entries m}
    (hm : 0 < m) (hA : ∀ i j, e i j = (A i j : ℝ))
    (hB : ∀ x i, e.equivFun x i = ∑ j, (B i j : ℝ)*x j)

include hm hA hB

theorem score_regular (hd : 0 < d) (ω : Fin N → Fin m → Fin p)
    {u : EmpiricalGrid.Code m d} (hr : Regular d (EmpiricalGrid.form u)) :
    (score A B ω u:ℝ) =
      empirical (lattice e) (fun i => gridPoint e (ω i)) (EmpiricalGrid.form u) := by
  have hs := (PSD.regularTest_iff d (EmpiricalGrid.rational u)).mpr hr
  simp only [score, hs]
  exact empiricalCost_spec hm hd hA hB (fun _ _ => rfl) hr ω

theorem compute_spec (J : ℕ) (ω : Fin N → Fin m → Fin p) :
    compute (denom J) A B ω = estimate e hm ⟨A,hA⟩ J ω := by
  let q := estimate e hm ⟨A,hA⟩ J ω
  have hd : 0 < denom J := lt_of_lt_of_le (by decide) (denom_bound J)
  have hv : Valid e J ω q := (valid_exists e hm ⟨A,hA⟩ J ω).choose_spec
  obtain ⟨u,hu,hbest,huq⟩ := hv
  have hq : 0 ≤ (q:ℝ) := by
    rw [huq]
    exact empirical_nonneg _ _ hu.1.toTraced
  change _ = q
  apply le_antisymm
  · unfold compute
    apply sup'_le
    intro v _
    rw [← Rat.cast_le (K := ℝ)]
    by_cases hr : Regular (denom J) (EmpiricalGrid.form v)
    · rw [score_regular hm hA hB hd ω hr]
      exact hbest v hr
    · have hs : PSD.regularTest (denom J) (EmpiricalGrid.rational v) = false :=
        Bool.eq_false_iff.mpr (fun h => hr ((PSD.regularTest_iff _ _).mp h))
      simpa only [score, hs, Rat.cast_zero] using hq
  · have eq : q = score A B ω u := by
      rw [← Rat.cast_inj (α := ℝ), score_regular hm hA hB hd ω hu.1]
      exact huq
    rw [eq]
    exact le_sup' (score A B ω) (mem_univ u)

end IPGeometry.Estimator
