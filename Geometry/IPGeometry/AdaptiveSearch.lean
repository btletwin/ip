import IPGeometry.SearchMain
import IPGeometry.MoveVolume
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
  rw [← he.unique hf] at hg
  obtain ⟨a,ha,hpick,hbest⟩ := hg
  refine ⟨a,ha,hpick,?_,fullValue_mono e _ hm (lattice_le e a),?_⟩
  · rw [advance,hpick]
    exact columns_cast (e := e) (A := A) a he
  · obtain ⟨Q,hq,opt⟩ := fullValue_attained e hm
    by_cases hpos : Definite Q
    · exact Or.inl ⟨Q,hq,opt,hpos⟩
    unfold Definite at hpos
    push_neg at hpos
    obtain ⟨v,hv,hzero⟩ := hpos
    obtain ⟨b,hb,hbe⟩ := retaining_move e hm hq opt hv (le_antisymm hzero (hq.positive v))
    have hl := hbest b hb
    rw [hbe] at hl
    exact Or.inr hl

theorem successful_bound (hm : 0 < m) (he : Represents A e) (J k i : ℕ) :
    let k' := k + (i.log2+1)
    let n := i * block m J k'
    (rejects n (fun w => ¬ successful J k' i A w)).length * 2^k ≤ 2^n := by
  let k' := k + (i.log2+1)
  refine WordRisk.failure_small (α := Entries m) (a := A) (block m J k') k i (advance J k') (success J k')
    Valid ?_ ?_ ⟨e,he⟩
  · rintro B ⟨f,hf⟩
    refine Nat.le_trans ?_ (main (A := B) (e := f) hm hf J k')
    apply Nat.mul_le_mul_right
    apply WordRisk.rejects_mono
    intro v _ hbad good
    exact hbad ⟨f,hf,good⟩
  · rintro B u ⟨f,hf⟩ _ hs
    obtain ⟨a,_,_,hr,_⟩ := success_step hm hf hs
    exact ⟨family f a,hr⟩

/-- The determinant and inclusion are tracked on the same prefix as the value. -/
def Descendant (e f : Basis m) (j : ℕ) : Prop :=
  TorusGrid.lattice (dualBasis f) ≤ TorusGrid.lattice (dualBasis e) ∧
  detAbs (dualBasis f) = 2^j * detAbs (dualBasis e)

theorem Descendant.start (e : Basis m) : Descendant e e 0 :=
  ⟨le_rfl,by rw [pow_zero,one_mul]⟩

theorem Descendant.extend {f : Basis m} {a : Move m} {j : ℕ}
    (ha : a ∈ moves m) (h : Descendant (family e a) f j) : Descendant e f (j+1) := by
  refine ⟨h.1.trans (primal_inclusion e a ha),?_⟩
  rw [h.2,primal_volume _ _ ha,pow_succ,mul_assoc]

private theorem prefix_induction (steps : Entries m → Bits → Entries m)
    (ok : Entries m → Bits → Prop) (r : ℕ)
    (hs : ∀ {B : Entries m} {f : Basis m} {u : Bits}, Represents B f → ok B u →
      ∃ a ∈ moves m, Represents (steps B u) (family f a) ∧
        (Interior f ∨ factor J * fullValue f ≤ fullValue (family f a)))
    (he : Represents A e) (h : WordRisk.AllGood r steps ok i A w) :
    ∃ (j : ℕ) (f : Basis m), j ≤ i ∧ Represents (WordRisk.run r steps j A w) f ∧
      Descendant e f j ∧ (j = i ∨ Interior f) ∧ factor J ^ j * fullValue e ≤ fullValue f := by
  induction i generalizing A w e with
  | zero => exact ⟨0,e,le_rfl,he,.start e,Or.inl rfl,by rw [pow_zero,one_mul]⟩
  | succ i ih =>
    rw [WordRisk.AllGood] at h
    obtain ⟨a,ha,hr,hkeep⟩ := hs he h.1
    rcases hkeep with hfull | hkeep
    · exact ⟨0,e,Nat.zero_le _,he,.start e,Or.inr hfull,by rw [pow_zero,one_mul]⟩
    obtain ⟨j,f,hj,hf,hd,hend,hv⟩ := ih hr h.2
    refine ⟨j+1,f,Nat.succ_le_succ hj,?_,hd.extend ha,hend.imp_left (congrArg Nat.succ),?_⟩
    · rw [WordRisk.run]
      exact hf
    · rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left hkeep (pow_nonneg (factor_pos J).le _)).trans hv

theorem successful_prefix (hm : 0 < m) (he : Represents A e)
    (h : successful J k i A w) :
    ∃ (j : ℕ) (f : Basis m), j ≤ i ∧ Represents (walk J k j A w) f ∧
      Descendant e f j ∧ (j = i ∨ Interior f) ∧ factor J ^ j * fullValue e ≤ fullValue f := by
  refine prefix_induction (J := J) (advance J k) (success J k) (block m J k) ?_ he h
  intro B f u hf hu
  obtain ⟨a,ha,_,hr,_,hk⟩ := success_step hm hf hu
  exact ⟨a,ha,hr,hk⟩

end IPGeometry.Search
