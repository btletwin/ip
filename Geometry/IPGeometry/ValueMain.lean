import IPGeometry.ValueEstimator
import IPGeometry.TableRisk

/-!
# The shared value estimate and one index-two selection

Read 'main' for one lattice, then 'selection' for the simultaneous
guarantee over all masks. Every input is a rational basis of positive
rank. The inequalities count actual binary words of the stated length.
The reference estimator uses a finite maximum and closest vectors.
-/

noncomputable section
namespace IPGeometry.Estimator

open IPGeometry.Forms IPGeometry.Sampling IPGeometry.RationalCost IPGeometry.RealSelection
open IP.LatticeSearch (Move pick moves)
open IP.BitMachine (Bits)

variable {m : ℕ}

/-- With probability at least 1−2⁻ᵏ, the returned rational estimate is
within relative error 1/(10(J+1)) of the supremum over all forms. -/
theorem main (e : Module.Basis (Fin m) ℝ (Vec m)) (hm : 0 < m)
    (he : RationalBasis e) (J k : ℕ) :
    (rejects (coinCount m J k) (fun w => ¬ Within e J
      (estimate e hm he J (decode (trials m J k) m (precision J) w)))).length * 2^k ≤
      2^(coinCount m J k) :=
  (failure e hm he J k).words_bound

abbrev Family (m : ℕ) := Move m → Module.Basis (Fin m) ℝ (Vec m)

variable (E : Family m) (hm : 0 < m) (he : ∀ a, RationalBasis (E a)) (J k : ℕ)

def choices (ω : Experiment m J (k+m)) (a : Move m) : ℚ :=
  estimate (E a) hm (he a) J ω

def Best (ω : Experiment m J (k+m)) : Prop :=
  ∃ a ∈ moves m, pick (choices E hm he J k ω) = some a ∧
    ∀ b ∈ moves m, factor J * fullValue (E b) ≤ fullValue (E a)

/-- The same N samples may be used for every admissible move. Increasing
the confidence index by m pays for the whole table of 2^m−1 entries. -/
theorem selection :
    (rejects (coinCount m J (k+m)) (fun w => ¬ Best E hm he J k
      (decode (trials m J (k+m)) m (precision J) w))).length * 2^k ≤
        2^(coinCount m J (k+m)) := by
  refine Rare.words_bound (N := trials m J (k+m)) (m := m) (r := precision J)
    (E := fun ω => ¬ Best E hm he J k ω) ?_
  have len : (moves m).length ≤ 2^m := by
    have := IP.LatticeSearch.move_count m
    omega
  have failed := list_risk (k := k) (moves m)
    (fun a (ω : Experiment m J (k+m)) => ¬ Within (E a) J (choices E hm he J k ω a))
    len (fun a _ => failure (E a) hm (he a) J (k+m))
  refine failed.mono ?_
  intro ω bad
  by_contra h
  have good : Accurate J (fun a => fullValue (E a)) (choices E hm he J k ω) :=
    fun a ha => Classical.byContradiction fun nh => h ⟨a,ha,nh⟩
  obtain ⟨a,hpick⟩ := IP.LatticeSearch.pick_exists (choices E hm he J k ω) hm
  obtain ⟨ha,hbest⟩ := RealSelection.pick_best good hpick
  exact bad ⟨a,ha,hpick,hbest⟩

end IPGeometry.Estimator
