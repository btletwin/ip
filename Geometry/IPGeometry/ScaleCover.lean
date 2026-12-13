import IPGeometry.SectionVolume
import IPGeometry.CoveringProblems

/-!
# A volume obstruction to a normalized lattice cover

In standard coordinates the integer lattice has covolume one. A cover
after dividing a compact set by a scale and dilating by a factor thus
bounds the scale in terms of the original set's volume.
-/

open MeasureTheory IPGeometry.Forms IPGeometry.TorusGrid Set
open scoped Pointwise
noncomputable section
namespace IPGeometry.DualMove

variable {m : ℕ}

theorem detAbs_standard : detAbs (Pi.basisFun ℝ (Fin m)) = 1 := by
  have h : Matrix.of (Pi.basisFun ℝ (Fin m)) = 1 := by
    ext i j
    rw [Matrix.one_eq_pi_single, Matrix.of_apply, Pi.basisFun_apply]
  change |(Matrix.of (Pi.basisFun ℝ (Fin m))).det| = 1
  rw [h, Matrix.det_one, abs_one]

theorem scale_cover {K : Set (Vec m)} {s G : ℝ} (hs : 0 < s) (hg : 0 < G)
    (hc : IsCompact K)
    (h : (Set.range fun z : Fin m → ℤ =>
          (WithLp.toLp 2 (fun i => (z i : ℝ)) : CoveringProblems.Space m)) +
          G • ((fun x : Vec m => WithLp.toLp 2 (s⁻¹ • x)) '' K) = Set.univ) :
    s^m ≤ G^m * volume.real K := by
  have hcover : ∀ x, ∃ y ∈ lattice (Pi.basisFun ℝ (Fin m)), x - y ∈ (G/s) • K := by
    intro x
    obtain ⟨_, ⟨z, rfl⟩, _, hw, he⟩ :=
      Set.mem_add.mp (h.ge (Set.mem_univ (WithLp.toLp 2 x)))
    obtain ⟨_, ⟨u, hu, rfl⟩, rfl⟩ := Set.mem_smul_set.mp hw
    refine ⟨(fun i => (z i : ℝ)), ?_, Set.mem_smul_set.mpr ⟨u,hu,?_⟩⟩
    · apply AddMonoidHom.mem_range.mpr
      refine ⟨z, ?_⟩
      change (Pi.basisFun ℝ (Fin m)).equivFun.symm (fun i => (z i : ℝ)) = _
      rw [Pi.basisFun_equivFun]
      rfl
    · have he' := congrArg WithLp.ofLp he
      change (fun i => (z i : ℝ)) + G • (s⁻¹ • u) = x at he'
      rw [div_eq_mul_inv, ← smul_smul, eq_sub_iff_add_eq, add_comm]
      exact he'
  have hv := detAbs_le_volume _ hcover
  rw [detAbs_standard, ENNReal.ofReal_one] at hv
  have hb := ENNReal.toReal_mono (hc.smul (G/s)).measure_lt_top.ne hv
  have hr : Module.finrank ℝ (Vec m) = m := by
    rw [Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin m)), Fintype.card_fin]
  rw [ENNReal.toReal_one, Measure.addHaar_smul_of_nonneg volume (div_pos hg hs).le K,
    hr, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), div_pow,
    div_mul_eq_mul_div, le_div_iff₀ (pow_pos hs m), one_mul] at hb
  exact hb

end IPGeometry.DualMove
