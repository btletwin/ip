import IPGeometry.ValueEstimator

/-!
# Polynomial random-bit budget for the entire comparison table

m extra confidence bits suffice for all moves. This controls the
number of fair bits even on failed draws. Deterministic work to process
the draws is outside the statement.
-/

namespace IPGeometry.Estimator

open IPGeometry.Sampling IPGeometry.Forms

private theorem logs {m J B : ℕ} (hm : m ≤ B) (hj : J+1 ≤ B) :
    IP.BitSize.bits (bins m (denom J)) ≤ 26*B ∧ precision J ≤ 16*B := by
  have db : denom J ≤ 1000*B := Nat.mul_le_mul_left _ hj
  have hp : B < 2^B := Nat.lt_two_pow_self
  have dp : denom J ≤ 2^(10+B) := by
    rw [pow_add]
    exact db.trans (Nat.mul_le_mul (by decide) hp.le)
  have mp : m ≤ 2^B := hm.trans hp.le
  have hres : resolution m (denom J) ≤ 2^((10+B)*2+B*2) := by
    rw [pow_add _ ((10+B)*2), pow_mul, pow_mul]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left dp 2) (Nat.pow_le_pow_left mp 2)
  have hbins : bins m (denom J) < 2^((10+B)*2+B*2+2) := by
    rw [pow_add _ _ 2]
    unfold bins
    have hp' : 0 < 2^((10+B)*2+B*2) := by positivity
    omega
  have hprec : 20 * denom J < 2^(15+B) := by
    rw [pow_add]
    apply lt_of_le_of_lt (Nat.mul_le_mul_left 20 db)
    exact lt_of_le_of_lt (by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))
      (Nat.mul_lt_mul_of_pos_left hp (by decide : 0 < 2^15))
  have lb := (Nat.log2_lt (show bins m (denom J) ≠ 0 by unfold bins; omega)).mpr hbins
  have dd := denom_bound J
  have lp := (Nat.log2_lt (show 20 * denom J ≠ 0 by omega)).mpr hprec
  unfold IP.BitSize.bits precision width
  omega

/-- The bit budget includes every candidate in the exponential table. -/
theorem table_coin_bound (m J k : ℕ) :
    coinCount m J (k+m) ≤ 2^35*(m+J+k+2)^7 := by
  let B := m+J+k+2
  have hm : m ≤ B := by unfold B; omega
  have hj : J+1 ≤ B := by unfold B; omega
  have hk : k+m+1 ≤ B := by unfold B; omega
  obtain ⟨hbits,hp⟩ := logs hm hj
  have hd : denom J ≤ 1000*B := Nat.mul_le_mul_left _ hj
  have hw : bits m (denom J) + (k+m) + 1 ≤ 27*B^3 := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul hbits hm) hm
    have hl : B ≤ B^3 := Nat.le_self_pow (by decide) _
    unfold bits
    nlinarith only [h,hl,hk]
  calc
    _ ≤ 64*(1000*B)^2*(27*B^3) * (B*(16*B)) :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left hd 2)) hw)
        (Nat.mul_le_mul hm hp)
    _ = (64*1000^2*27*16)*B^7 := by ring
    _ ≤ 2^35*B^7 := Nat.mul_le_mul_right _ (by decide)

end IPGeometry.Estimator
