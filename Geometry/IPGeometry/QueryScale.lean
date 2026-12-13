import IP.Recovery
import IPGeometry.GaussianTree
import IPGeometry.Nested

/-!
# Scale choices from the binary size of one bounded decision query

Only the fixed lattice search constant needs rounding. The search for
the first positive Gaussian index then uses natural numbers. The same
query length controls the initial width in the multiple recursion.
-/

namespace IPGeometry.QueryScale

open IP

private def integerScale (C j : ℕ) : ℕ := 4096 * (128 + 2*C)^j

private theorem integerScale_bound (C j : ℕ) :
    4096 * 2^j ≤ integerScale C j :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

private theorem reaches (C n B : ℕ) :
    ∃ j : ℕ, 0 < j ∧ Gaussian.rootScale n B < integerScale C j := by
  let j := BitSize.bits (Gaussian.rootScale n B)
  have h : Gaussian.rootScale n B < 2^j := Nat.lt_log2_self
  exact ⟨j, Nat.succ_pos _, lt_of_lt_of_le (by omega) (integerScale_bound C j)⟩

/-- Executable search with the integer constant C supplied directly. -/
def indexNat (C n B : ℕ) : ℕ := Nat.find (reaches C n B)

/-- Use the parameter's rounded search constant for the integer search. -/
noncomputable def index (cfg : GaussianTree.Parameters) (n B : ℕ) : ℕ :=
  indexNat ⌈cfg.C₁⌉₊ n B

private theorem cast_scale (cfg : GaussianTree.Parameters) (j : ℕ) :
    (integerScale ⌈cfg.C₁⌉₊ j : ℝ) = Scales.b cfg.R j := by
  unfold integerScale Scales.b GaussianTree.Parameters.R Scales.ratio
  push_cast
  rfl

theorem index_spec (cfg : GaussianTree.Parameters) (n B : ℕ) :
    0 < index cfg n B ∧
    (Gaussian.rootScale n B : ℝ) < Scales.b cfg.R (index cfg n B) := by
  have h := Nat.find_spec (reaches ⌈cfg.C₁⌉₊ n B)
  rw [← cast_scale, Nat.cast_lt]
  exact h

theorem index_min (cfg : GaussianTree.Parameters) {n B j : ℕ} (hj : 0 < j)
    (h : (Gaussian.rootScale n B : ℝ) < Scales.b cfg.R j) :
    index cfg n B ≤ j := by
  rw [← cast_scale, Nat.cast_lt] at h
  exact Nat.find_min' (reaches ⌈cfg.C₁⌉₊ n B) ⟨hj,h⟩

theorem index_before (cfg : GaussianTree.Parameters) {n B j : ℕ}
    (hj : 0 < j) (hlt : j < index cfg n B) :
    Scales.b cfg.R j ≤ (Gaussian.rootScale n B : ℝ) :=
  le_of_not_gt fun h => (Nat.not_le_of_lt hlt) (index_min cfg hj h)

variable {n : ℕ}

theorem indexNat_le_queryBits (C : ℕ) (q : System n) (B : ℕ) :
    indexNat C n B ≤ Recovery.queryBits q B := by
  have hw : BitSize.bits n + BitSize.bits B ≤ Recovery.queryBits q B := by
    unfold Recovery.queryBits
    omega
  have hn : n < 2^BitSize.bits n := Nat.lt_log2_self
  have hb : B + 1 ≤ 2^BitSize.bits B := Nat.lt_log2_self
  have hm : n * (B+1) ≤ 2^Recovery.queryBits q B := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hn.le hb
  apply Nat.find_min' (reaches C n B)
  refine ⟨by unfold BitSize.bits at hw; omega, ?_⟩
  apply lt_of_lt_of_le _ (integerScale_bound _ _)
  have hp : 0 < 2^Recovery.queryBits q B := Nat.pow_pos (by decide)
  rw [Gaussian.rootScale, Nat.mul_assoc]
  omega

theorem index_bound (cfg : GaussianTree.Parameters) (q : System n) (B : ℕ) :
    index cfg n B ≤ (n + Recovery.queryBits q B) + 4 :=
  Nat.le_trans (indexNat_le_queryBits ⌈cfg.C₁⌉₊ q B) (by omega)

/-- The slack of a half integer uses the next larger integral box. -/
theorem relaxed_index_bound (cfg : GaussianTree.Parameters) (q : System n) (B : ℕ) :
    index cfg n (B+1) ≤ (n + Recovery.queryBits q B) + 4 := by
  have hw : BitSize.bits n + BitSize.bits B ≤ Recovery.queryBits q B := by
    unfold Recovery.queryBits
    omega
  have hn : n < 2^BitSize.bits n := Nat.lt_log2_self
  have hb : B + 1 ≤ 2^BitSize.bits B := Nat.lt_log2_self
  have hm : n * (B+1) ≤ 2^Recovery.queryBits q B := by
    apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) hw)
    rw [Nat.pow_add]
    exact Nat.mul_le_mul hn.le hb
  suffices h : index cfg n (B+1) ≤ Recovery.queryBits q B by omega
  apply Nat.find_min' (reaches ⌈cfg.C₁⌉₊ n (B+1))
  refine ⟨by unfold BitSize.bits at hw; omega, ?_⟩
  apply lt_of_lt_of_le _ (integerScale_bound _ _)
  have hp : 0 < 2^Recovery.queryBits q B := Nat.pow_pos (by decide)
  have h := Nat.mul_le_mul_left n (show B+1+1 ≤ (B+1)+(B+1) by omega)
  rw [Nat.mul_add n (B+1) (B+1)] at h
  rw [Gaussian.rootScale, Nat.mul_assoc]
  omega

theorem width_bound (q : System n) (B : ℕ) :
    2*B+2 ≤ 2^(n + Recovery.queryBits q B) := by
  have hb : B + 1 ≤ 2^BitSize.bits B := Nat.lt_log2_self
  have h : BitSize.bits B + 1 ≤ n + Recovery.queryBits q B := by
    unfold Recovery.queryBits BitSize.bits
    omega
  apply Nat.le_trans _ (Nat.pow_le_pow_right (by decide) h)
  rw [Nat.pow_succ]
  omega

end IPGeometry.QueryScale
