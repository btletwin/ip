import IPGeometry.PhaseBudget
import IPGeometry.PhaseDrop

/-!
# One randomized lattice-search phase

The executable part computes a rational endpoint from one finite fair
word. The rank-drop conclusion identifies the exact section to take
in the starting lattice using the short span at that endpoint. The
real basis in that conclusion is existential. This does not implement
saturation in bit time.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.Density
open IPGeometry.Sampling (rejects)
open IPGeometry.RationalCost (Entries)
open IP.BitMachine (Bits)
open scoped Real
namespace IPGeometry.Search

variable {m L : ℕ} {e : Basis m} {A : Entries m}

def phaseBits (m L k : ℕ) := wordLength m (rounds m L) k (rounds m L)

def endpoint (A : Entries m) (L k : ℕ) (w : Bits) : Entries m :=
  let i := rounds m L
  state i k i i A w

/-- Either the recorded lattice is within √m times an absolute
constant of the best normalized determinant, or there is a genuine
rank drop retaining at least four fifths of the initial value. -/
def PhaseResult (A : Entries m) (e : Basis m) (L k : ℕ) (w : Bits) : Prop :=
  nd (dualBasis e) ≤ √(m:ℝ) * ballConstant * tau e ∨
  ∃ f, Represents (endpoint A L k w) f ∧ Descendant e f (rounds m L) ∧
    Drop e f (2^radiusBits m L) ((4/5:ℝ)*fullValue e)

theorem phase (hm : 0 < m) (ha : Represents A e) (he : Separated e) (hl : LengthBound e L)
    (k : ℕ) :
    (rejects (phaseBits m L k) (fun w => ¬ PhaseResult A e L k w)).length * 2^k ≤
      2^phaseBits m L k := by
  let i := rounds m L
  refine Nat.le_trans ?_ (adaptive hm ha i k i (Nat.le_succ _))
  apply Nat.mul_le_mul_right
  apply WordRisk.rejects_mono
  intro w _ bad good
  apply bad
  have hp := fullValue_pos e hm
  have hv : 0 < (4/5:ℝ)*fullValue e := by positivity
  have hH : (1:ℝ) ≤ 2^heightBits m L := one_le_pow₀ (by norm_num)
  have ht : (1:ℝ) ≤ 2^radiusBits m L := one_le_pow₀ (by norm_num)
  rcases phase_alternative hm (comparison_dim m) he hv le_rfl hH (height_large hm hl)
      (radius_large m L) good with hsmall | ⟨f,hf,hd,hs⟩
  · left
    apply ratio hm (nd_pos _).le
    have hle : √(fullValue e) ≤ 2 * √((4/5:ℝ)*fullValue e) := by
      apply le_of_sq_le_sq _ (by positivity)
      rw [Real.sq_sqrt hp.le,mul_pow,Real.sq_sqrt hv.le]
      linarith only [hp]
    refine (mul_le_mul_of_nonneg_left hle (nd_pos _).le).trans ?_
    rw [mul_left_comm]
    linarith only [hsmall]
  · exact Or.inr ⟨f,hf,hd,phase_drop hm he ht (rounds_large hm he L) hd hs⟩

theorem phaseBits_bound (m L k : ℕ) :
    let i := rounds m L
    phaseBits m L k ≤ i*(2^35*(m+i+(k+(i+1))+2)^7) := by
  let i := rounds m L
  have h : confidence k i ≤ k+(i+1) :=
    Nat.add_le_add_left (Nat.succ_le_succ (Nat.log2_le_self _)) k
  exact (wordLength_bound m i k i).trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
      (Nat.add_le_add_right (Nat.add_le_add_left h _) _) _)))

end IPGeometry.Search
