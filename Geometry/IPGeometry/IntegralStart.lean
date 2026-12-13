import IPGeometry.ShortSection

/-!
# Initial tables for a search on an integral primal basis

The input rows are the primal basis vectors. Inversion supplies the rational
dual rows. Integer coordinates give separation at unit scale, while the bit
length of the sum of squares bounds every input vector. The latter length
is linear in the dimension and the largest entry width.
-/

open IPGeometry.Forms IPGeometry.DualMove IPGeometry.TorusGrid
open IPGeometry.RationalCost (Entries)

namespace IPGeometry.Search

variable {m : ℕ} {d : Basis m}

/-- Embed each integer entry into the executable rational table. -/
def integerTable (A : Fin m → Fin m → ℤ) : Entries m := fun i j => A i j

def dualTable (A : Fin m → Fin m → ℤ) := RationalCost.inverse (integerTable A)

def tableEnergy (A : Fin m → Fin m → ℤ) : ℕ := ∑ i, ∑ j, (A i j).natAbs ^ 2

def lengthBits (A : Fin m → Fin m → ℤ) : ℕ := IP.BitSize.bits (tableEnergy A)

theorem lengthBits_le {A : Fin m → Fin m → ℤ} {L : ℕ}
    (h : ∀ i j, (A i j).natAbs ≤ 2^L) : lengthBits A ≤ (m+L)*2 + 1 := by
  have he : tableEnergy A ≤ 2^((m+L)*2) := by
    calc
      tableEnergy A ≤ ∑ _i : Fin m, ∑ _j : Fin m, (2^L : ℕ)^2 :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
          Nat.pow_le_pow_left (h i j) _
      _ = (m * 2^L)^2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
        ring
      _ ≤ (2^m * 2^L)^2 := Nat.pow_le_pow_left
        (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := m)).le) _
      _ = 2^((m+L)*2) := by rw [← pow_add, ← pow_mul]
  unfold lengthBits IP.BitSize.bits
  rcases eq_or_ne (tableEnergy A) 0 with hz|hz
  · simp [hz]
  exact (Nat.log2_lt hz).mpr (he.trans_lt
    (pow_lt_pow_right₀ (by decide : 1 < (2:ℕ)) (Nat.lt_succ_self _)))

theorem integer_represents (A : Fin m → Fin m → ℤ) (hd : ∀ i j, d i j = (A i j : ℝ)) :
    Represents (dualTable A) (dualBasis d) := by
  have ha : ∀ i j, d i j = ((integerTable A i j : ℚ) : ℝ) := by
    intro i j
    simp [integerTable,hd]
  exact dualBasis_cast ha

/-- Every vector in the primal lattice has integer coordinates. -/
theorem integral_coordinates (A : Fin m → Fin m → ℤ) (hd : ∀ i j, d i j = (A i j : ℝ))
    {x : Vec m} (hx : x ∈ lattice d) : ∃ z : Fin m → ℤ, ∀ i, x i = (z i : ℝ) := by
  obtain ⟨v,rfl⟩ := (mem_lattice d).mp hx
  refine ⟨fun j => ∑ i, v i * A i j, ?_⟩
  intro j
  simp [Finset.sum_apply, hd]

theorem integer_separated (A : Fin m → Fin m → ℤ) (hd : ∀ i j, d i j = (A i j : ℝ)) :
    Separated (dualBasis d) := by
  intro x hx hn
  rw [dualBasis_involutive] at hx
  obtain ⟨z,hz⟩ := integral_coordinates A hd hx
  have he : energy x = ((∑ i, z i ^ 2 : ℤ) : ℝ) := by simp [energy,hz]
  have hp := energy_pos hn
  rw [he] at hp ⊢
  have hi : (0:ℤ) < ∑ i, z i^2 := by exact_mod_cast hp
  exact_mod_cast (show (1:ℤ) ≤ ∑ i, z i^2 from hi)

theorem integer_length (A : Fin m → Fin m → ℤ) (hd : ∀ i j, d i j = (A i j : ℝ))
    (i : Fin m) : energy (d i) ≤ ((2:ℝ)^lengthBits A)^2 := by
  have he : energy (d i) = ((∑ j, (A i j).natAbs ^ 2 : ℕ) : ℝ) := by
    simp only [energy, hd, Nat.cast_sum, Nat.cast_pow, Int.cast_natAbs, Int.cast_abs, sq_abs]
  have hrow : (∑ j, (A i j).natAbs ^ 2) ≤ tableEnergy A :=
    Finset.single_le_sum (f := fun k => ∑ j, (A k j).natAbs ^ 2)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have ht : tableEnergy A ≤ 2^lengthBits A := Nat.le_of_lt Nat.lt_log2_self
  rw [he]
  refine le_trans ?_ (le_self_pow₀ (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2))
    (by decide : (2:ℕ) ≠ 0))
  exact_mod_cast hrow.trans ht

/-- An integer specification of a basis suffices for all three geometric
initialization conditions of the search. -/
theorem integer_start (hm : 0 < m) (A : Fin m → Fin m → ℤ)
    (hd : ∀ i j, d i j = (A i j : ℝ)) :
    Represents (dualTable A) (dualBasis d) ∧ Separated (dualBasis d) ∧
      (∃ x ∈ lattice (dualBasis (dualBasis d)), x ≠ 0 ∧ energy x ≤ ((2:ℝ)^lengthBits A)^2) := by
  let i : Fin m := ⟨0,hm⟩
  refine ⟨integer_represents A hd,integer_separated A hd,d i,?_,d.ne_zero i,
    integer_length A hd i⟩
  rw [dualBasis_involutive, mem_lattice]
  refine ⟨Pi.single i 1, ?_⟩
  rw [Fintype.sum_eq_single i]
  · simp
  · intro j hj
    simp [Pi.single_eq_of_ne hj]

end IPGeometry.Search
