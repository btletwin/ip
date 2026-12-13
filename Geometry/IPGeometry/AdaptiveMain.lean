import IPGeometry.AdaptiveSearch

/-!
# Value guarantee over an adaptive sequence of index-two moves

The step count i is an input, up to the phase budget J+1. The program
recomputes the dual and all the empirical values at every step, using
disjoint blocks of the one input word.
-/

open IPGeometry.Forms IPGeometry.OptimizerRange IPGeometry.DualMove
open IPGeometry.RationalCost (Entries)
open IPGeometry.Sampling (rejects)
open IP.BitMachine (Bits)

namespace IPGeometry.Search

variable {m : ℕ}

def confidence (k i : ℕ) := k + (i.log2+1)

def wordLength (m J k i : ℕ) := i * block m J (confidence k i)

/-- The first j steps of the planned i-step computation. -/
def state (J k i j : ℕ) (A : Entries m) (w : Bits) : Entries m :=
  walk J (confidence k i) j A w

def Retained (J k i : ℕ) (A : Entries m) (e : Basis m) (w : Bits) : Prop :=
  ∃ (j : ℕ) (f : Basis m), j ≤ i ∧ Represents (state J k i j A w) f ∧
    Descendant e f j ∧ (j = i ∨ Interior f) ∧ (4/5:ℝ)*fullValue e ≤ fullValue f

/-- With the indicated probability, the endpoint or an earlier
full-rank optimum retains at least four fifths of the starting value.
In particular, estimates need no promise of simultaneous success. -/
theorem adaptive {A : Entries m} {e : Basis m} (hm : 0 < m) (he : Represents A e)
    (J k i : ℕ) (hi : i ≤ J+1) :
    (rejects (wordLength m J k i) (fun w => ¬ Retained J k i A e w)).length * 2^k ≤
      2^wordLength m J k i := by
  refine Nat.le_trans ?_ (successful_bound hm he J k i)
  apply Nat.mul_le_mul_right
  apply WordRisk.rejects_mono
  intro w _ bad good
  obtain ⟨j,f,hj,hf,hd,hend,hv⟩ := successful_prefix hm he good
  exact bad ⟨j,f,hj,hf,hd,hend,(mul_le_mul_of_nonneg_right
    (RealSelection.factor_pow (hj.trans hi)) (fullValue_pos e hm).le).trans hv⟩

theorem wordLength_bound (m J k i : ℕ) :
    wordLength m J k i ≤ i*(2^35*(m+J+confidence k i+2)^7) :=
  Nat.mul_le_mul_left _ (Estimator.table_coin_bound m J (confidence k i))

end IPGeometry.Search
