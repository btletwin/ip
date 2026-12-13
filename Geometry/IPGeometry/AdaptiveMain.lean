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

/-- At prefix `t` of a walk planned for `i` steps, either the current basis
or an earlier basis admitting a definite optimizer retains the initial value
up to the stated factor. The confidence and block length stay fixed at `i`. -/
def RetainedAt (J k i t : ℕ) (A : Entries m) (e : Basis m) (w : Bits) : Prop :=
  ∃ (j : ℕ) (f : Basis m), j ≤ t ∧ Represents (state J k i j A w) f ∧
    (j = t ∨ Interior f) ∧ (4/5:ℝ)*fullValue e ≤ fullValue f

def Retained (J k i : ℕ) (A : Entries m) (e : Basis m) (w : Bits) : Prop :=
  RetainedAt J k i i A e w

/-- One good event controls every prefix of the same random walk. -/
theorem adaptive_prefixes {A : Entries m} {e : Basis m} (hm : 0 < m) (he : Represents A e)
    (J k i : ℕ) (hi : i ≤ J+1) :
    (rejects (wordLength m J k i) (fun w => ¬ ∀ t ≤ i, RetainedAt J k i t A e w)).length *
      2^k ≤ 2^wordLength m J k i := by
  apply le_trans _ (successful_bound hm he J k i)
  apply Nat.mul_le_mul_right
  apply WordRisk.rejects_mono
  intro w _ bad good
  apply bad
  intro t ht
  have prefixGood : successful J (confidence k i) t A w := WordRisk.AllGood.prefix good t ht
  obtain ⟨j,f,hj,hf,hend,hv⟩ := successful_prefix hm he prefixGood
  exact ⟨j,f,hj,hf,hend,(mul_le_mul_of_nonneg_right
    (RealSelection.factor_pow (hj.trans (ht.trans hi))) (fullValue_pos e hm).le).trans hv⟩

/-- The stopping index may be chosen from the realized word. Its failure
count is bounded by that of the single simultaneous event. -/
theorem adaptive_stop {A : Entries m} {e : Basis m} (hm : 0 < m) (he : Represents A e)
    (J k i : ℕ) (hi : i ≤ J+1) (stop : Bits → ℕ)
    (bounded : ∀ w, w.length = wordLength m J k i → stop w ≤ i) :
    (rejects (wordLength m J k i) (fun w => ¬ RetainedAt J k i (stop w) A e w)).length *
      2^k ≤ 2^wordLength m J k i := by
  apply le_trans _ (adaptive_prefixes hm he J k i hi)
  apply Nat.mul_le_mul_right
  exact WordRisk.rejects_mono fun w hw bad good => bad (good (stop w) (bounded w hw))

/-- With the indicated probability, the endpoint or an earlier
full-rank optimum retains at least four fifths of the starting value.
In particular, estimates need no promise of simultaneous success. -/
theorem adaptive {A : Entries m} {e : Basis m} (hm : 0 < m) (he : Represents A e)
    (J k i : ℕ) (hi : i ≤ J+1) :
    (rejects (wordLength m J k i) (fun w => ¬ Retained J k i A e w)).length * 2^k ≤
      2^wordLength m J k i :=
  adaptive_stop hm he J k i hi (fun _ => i) (fun _ _ => le_rfl)

theorem wordLength_bound (m J k i : ℕ) :
    wordLength m J k i ≤ i*(2^35*(m+J+confidence k i+2)^7) :=
  Nat.mul_le_mul_left _ (Estimator.table_coin_bound m J (confidence k i))

end IPGeometry.Search
