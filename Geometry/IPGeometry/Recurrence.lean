import IPGeometry.TorusMeasure
import IPGeometry.Forms

/-!
# Recurrence along a line modulo a full lattice

Compactness gives close returns of the sequence of integer multiples
on the torus. A difference of sufficiently separated indices gives a
large positive multiplier. The distance bound excludes the zero
translation for any nonzero direction.
-/

namespace IPGeometry.TorusGrid

variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Integer multiples return arbitrarily close to the zero coset,
including beyond any prescribed index. -/
theorem small_return (e : Module.Basis (Fin m) ℝ E) (v : E)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ Metric.infDist ((n:ℝ) • v) (lattice e : Set E) < ε := by
  let q := QuotientAddGroup.mk' (lattice e)
  let orbit (n : ℕ) := q ((n:ℝ) • v)
  obtain ⟨_,_,φ,hφ,ht⟩ := isCompact_univ.tendsto_subseq
    (x := orbit) (fun _ => Set.mem_univ _)
  obtain ⟨N,hN⟩ := Metric.cauchySeq_iff'.mp ht.cauchySeq ε hε
  let j := N + φ N + K + 1
  have hj : N ≤ j := by unfold j; omega
  have hk : φ N + K < φ j :=
    lt_of_lt_of_le (by unfold j; omega : φ N + K < j) (hφ.id_le j)
  have hd : dist (q ((φ j:ℝ) • v)) (q ((φ N:ℝ) • v)) < ε := hN j hj
  rw [dist_eq_norm, ← map_sub, ← sub_smul, ← Nat.cast_sub (by omega : φ N ≤ φ j)] at hd
  refine ⟨φ j - φ N,by omega,?_⟩
  rw [← QuotientAddGroup.norm_mk]
  exact hd

/-- The approximating lattice point is nonzero, and the integer time
can be chosen arbitrarily large. -/
theorem recurrence_nat (e : Module.Basis (Fin m) ℝ E) {v : E} (hv : v ≠ 0)
    {ε : ℝ} (hε : 0 < ε) (K : ℕ) :
    ∃ n : ℕ, K < n ∧ ∃ z : IP.Point m, z ≠ 0 ∧ ‖(n:ℝ) • v - vector e z‖ < ε := by
  obtain ⟨n,hn,hclose⟩ := small_return e v (lt_min hε (norm_pos_iff.mpr hv)) K
  obtain ⟨z,hz⟩ := closest_coefficients e ((n:ℝ) • v)
  rw [hz,lt_min_iff] at hclose
  refine ⟨n,hn,z,?_,hclose.1⟩
  intro he
  have h := hclose.2
  rw [he, map_zero, sub_zero, norm_smul, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n)] at h
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  exact h.not_ge (le_mul_of_one_le_left (norm_nonneg _) hn')

theorem recurrence (e : Module.Basis (Fin m) ℝ (Forms.Vec m))
    {v : Forms.Vec m} (hv : v ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, ∃ z : IP.Point m, z ≠ 0 ∧ ‖t • v - vector e z‖ < ε := by
  obtain ⟨n,_,z,hz,hclose⟩ := recurrence_nat e hv hε 0
  exact ⟨n,z,hz,hclose⟩

end IPGeometry.TorusGrid
