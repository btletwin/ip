import IPGeometry.Sampling
import IP.BitMachine
import Mathlib.Algebra.BigOperators.Fin

/-!
# Decoding the finite grid sample from fair bits

Each residue reads exactly r bits, least significant bit first. The
decoder is a bijection on the fixed-length coin words. No rejection
sampling or unbounded loop is required.
-/

namespace IPGeometry.Sampling

open IP.BitMachine

def width (d : ℕ) := (20*d).log2 + 1

theorem width_bounds {d : ℕ} (hd : 0 < d) : 20*d ≤ 2^width d ∧ 2^width d ≤ 40*d := by
  refine ⟨Nat.le_of_lt Nat.lt_log2_self,?_⟩
  rw [width, pow_succ]
  have := Nat.log2_self_le (by omega : 20*d ≠ 0)
  omega

def groupBits (n r : ℕ) : (Fin (n*r) → Bool) ≃ (Fin n → Fin r → Bool) :=
  (finProdFinEquiv.symm.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry _ _ _)

def digit (r : ℕ) : (Fin r → Bool) ≃ Fin (2^r) :=
  ((Equiv.refl _).arrowCongr finTwoEquiv.symm).trans finFunctionFinEquiv

def batch (N m r : ℕ) :
    (Fin (N*(m*r)) → Bool) ≃ (Fin N → Fin m → Fin (2^r)) :=
  (groupBits N (m*r)).trans ((Equiv.refl _).arrowCongr
    ((groupBits m r).trans ((Equiv.refl _).arrowCongr (digit r))))

def read (n : ℕ) (w : Bits) (i : Fin n) : Bool := w[i.val]?.getD false

theorem read_injective {n : ℕ} {w z : Bits} (hw : w.length = n) (hz : z.length = n)
    (h : read n w = read n z) : w = z := by
  apply List.ext_getElem (hw.trans hz.symm)
  intro i hi hj
  have hh := congrFun h ⟨i,by omega⟩
  simpa only [read, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj,
    Option.getD_some] using hh

def decode (N m r : ℕ) (w : Bits) : Fin N → Fin m → Fin (2^r) :=
  batch N m r (read _ w)

open scoped Classical in
noncomputable def rejects (n : ℕ) (E : Bits → Prop) : List Bits :=
  (words n).filter fun w => decide (E w)

theorem rejects_mem {n : ℕ} {E : Bits → Prop} {w : Bits} :
    w ∈ rejects n E ↔ w.length = n ∧ E w := by
  simp [rejects]

theorem Rare.words_bound {N m r k : ℕ} {E : (Fin N → Fin m → Fin (2^r)) → Prop}
    (h : Rare _ k E) :
    (rejects (N*(m*r)) (fun w => E (decode N m r w))).length * 2^k ≤ 2^(N*(m*r)) := by
  let S := rejects (N*(m*r)) (fun w => E (decode N m r w))
  have hn : S.Nodup := (words_nodup _).filter _
  have hs : S.toFinset.card ≤ (selected E).card := by
    apply Finset.card_le_card_of_injOn (decode N m r)
    · intro w hw
      exact mem_selected.mpr (rejects_mem.mp (List.mem_toFinset.mp hw)).2
    · intro w hw z hz he
      exact read_injective (rejects_mem.mp (List.mem_toFinset.mp hw)).1
        (rejects_mem.mp (List.mem_toFinset.mp hz)).1 ((batch N m r).injective he)
  rw [List.toFinset_card_of_nodup hn] at hs
  refine (Nat.mul_le_mul_right _ hs).trans (le_trans h ?_)
  rw [← Fintype.card_congr (batch N m r), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin]

end IPGeometry.Sampling
