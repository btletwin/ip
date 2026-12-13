import IPGeometry.SearchMain
import IPGeometry.RetainingMove
import IPGeometry.OptimizerRange
import IPGeometry.WordRisk
import IPGeometry.SampleSize

/-!
# Adaptive index-two search on a single finite coin word

Every next table is computed in the dual basis produced by earlier
tables. The first full-rank optimum encountered, or the actual endpoint
when there is none, retains a constant fraction of the starting value.
This is the inner loop of Appendix A.3 with a prescribed step count.
-/

open IPGeometry.Forms IPGeometry.OptimizerRange IPGeometry.DualMove
open IPGeometry.RationalCost (Entries)
open IPGeometry.RealSelection (factor factor_pos)
open IPGeometry.Sampling (rejects)
open IPGeometry.Estimator (coinCount)
open IP.BitMachine (Bits)
open IP.LatticeSearch (moves Move)

namespace IPGeometry.Search

variable {m : ℕ}

def advance (J k : ℕ) (A : Entries m) (w : Bits) : Entries m :=
  match chooseMove A J k w with
  | some a => columns a A
  | none => A

def block (m J k : ℕ) := coinCount m J (k+m)

def walk (J k : ℕ) := WordRisk.run (block m J k) (advance (m := m) J k)

def Represents (A : Entries m) (e : Basis m) : Prop := ∀ i j, e i j = (A i j:ℝ)

def Valid (A : Entries m) := ∃ e, Represents A e

def success (J k : ℕ) (A : Entries m) (w : Bits) : Prop :=
  ∃ e, Represents A e ∧ Good e J (chooseMove A J k w)

def successful (J k : ℕ) :=
  WordRisk.AllGood (block m J k) (advance (m := m) J k) (success J k)

variable {A : Entries m} {e : Basis m} {J k i : ℕ} {w : Bits}

theorem Represents.unique {f : Basis m} (he : Represents A e) (hf : Represents A f) :
    e = f := by
  apply DFunLike.ext
  intro j
  exact funext fun l => (he j l).trans (hf j l).symm

theorem success_step (hm : 0 < m) (he : Represents A e) (h : success J k A w) :
    ∃ a ∈ moves m, chooseMove A J k w = some a ∧
      Represents (advance J k A w) (family e a) ∧
      fullValue (family e a) ≤ fullValue e ∧
      (Interior e ∨ factor J * fullValue e ≤ fullValue (family e a)) := by
  obtain ⟨f,hf,hg⟩ := h
  obtain rfl := he.unique hf
  obtain ⟨a,ha,hpick,hbest⟩ := hg
  refine ⟨a,ha,hpick,?_,fullValue_mono e _ hm (lattice_le e a),?_⟩
  · rw [advance,hpick]
    exact columns_cast a he
  · obtain ⟨Q,hq,opt⟩ := fullValue_attained e hm
    by_cases hpos : Definite Q
    · exact Or.inl ⟨Q,hq,opt,hpos⟩
    unfold Definite at hpos
    push_neg at hpos
    obtain ⟨v,hv,hzero⟩ := hpos
    obtain ⟨b,hb,hbe⟩ := retaining_move e hm hq opt hv (le_antisymm hzero (hq.positive v))
    exact Or.inr (by simpa only [hbe] using hbest b hb)

theorem successful_bound (hm : 0 < m) (he : Represents A e) (J k i : ℕ) :
    let k' := k + (i.log2+1)
    let n := i * block m J k'
    (rejects n (fun w => ¬ successful J k' i A w)).length * 2^k ≤ 2^n := by
  let k' := k + (i.log2+1)
  refine WordRisk.failure_small (block m J k') k i (advance J k') (success J k')
    Valid ?_ ?_ ⟨e,he⟩
  · rintro B ⟨f,hf⟩
    apply le_trans _ (main hm hf J k')
    apply Nat.mul_le_mul_right
    exact WordRisk.rejects_mono fun _ _ hbad good => hbad ⟨f,hf,good⟩
  · rintro B u ⟨f,hf⟩ _ hs
    obtain ⟨a,_,_,hr,_⟩ := success_step hm hf hs
    exact ⟨family f a,hr⟩

private theorem walk_zero (J k : ℕ) (A : Entries m) (w : Bits) :
    walk J k 0 A w = A := rfl

theorem walk_succ (J k j : ℕ) (A : Entries m) (w : Bits) :
    walk J k (j+1) A w = walk J k j (advance J k A (w.take (block m J k)))
      (w.drop (block m J k)) := WordRisk.run_succ _ _ _ _ _

private theorem successful_succ (h : successful J k (i+1) A w) :
    success J k A (w.take (block m J k)) ∧
    successful J k i (advance J k A (w.take (block m J k))) (w.drop (block m J k)) :=
  WordRisk.AllGood.succ h

theorem successful_prefix (hm : 0 < m) (he : Represents A e)
    (h : successful J k i A w) :
    ∃ (j : ℕ) (f : Basis m), j ≤ i ∧ Represents (walk J k j A w) f ∧
      (j = i ∨ Interior f) ∧ factor J ^ j * fullValue e ≤ fullValue f := by
  induction i generalizing A w e with
  | zero => exact ⟨0,e,le_rfl,by rwa [walk_zero],Or.inl rfl,by simp⟩
  | succ i ih =>
    obtain ⟨now,tail⟩ := successful_succ h
    obtain ⟨a,_,_,hr,_,hkeep⟩ := success_step hm he now
    rcases hkeep with hfull | hkeep
    · exact ⟨0,e,Nat.zero_le _,by rwa [walk_zero],Or.inr hfull,by simp⟩
    obtain ⟨j,f,hj,hf,hend,hv⟩ := ih hr tail
    refine ⟨j+1,f,Nat.succ_le_succ hj,by rwa [walk_succ],hend.imp_left (congrArg Nat.succ),?_⟩
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left hkeep (pow_nonneg (factor_pos J).le _)).trans hv

end IPGeometry.Search
