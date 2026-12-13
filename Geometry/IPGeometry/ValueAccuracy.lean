import IPGeometry.ValueBound

/-!
# Error of an approximately optimal empirical form

Appendix A.2 uses b = ε/100. There are three losses in the lower
estimate, coming from mixing, sampling and additive maximization.
The upper estimate only needs the sampling loss.
-/

open Filter Topology
noncomputable section
namespace IPGeometry.Forms

open IPGeometry.Sampling IPGeometry.TorusGrid
variable {m d N : ℕ} (e : Module.Basis (Fin m) ℝ (Vec m))

theorem accuracy (hm : 0 < m) (hd : 1000 ≤ d)
    {ω : Fin N → Vec m} (ha : AccurateSample e d ω) {Q : Mat m} (hq : NearBest e d ω Q) :
    let estimate := empirical (lattice e) ω Q
    let ε := 100*(1/(d:ℝ))
    (1-ε)*fullValue e ≤ estimate ∧ estimate ≤ (1+ε)*fullValue e := by
  let b := 1/(d:ℝ)
  have dp : 0 < d := by omega
  have bp : 0 < b := by unfold b; positivity
  have bu : b ≤ 1/1000 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hd)
  have fp : 0 < fullValue e := lt_of_lt_of_le
    (regular_positive e hm dp (uniform_regular hm dp)) (le_fullValue e hm (trace_uniform hm))
  let opt := optimum (lattice e) ω {R | Regular d R}
  let result := empirical (lattice e) ω Q
  have good : (1-b)*opt ≤ result :=
    additive_relative (lattice e) ω hm dp bp.le hq.2
  have hb : BddAbove (Set.range fun R : Domain m d => empirical (lattice e) ω R.val) := by
    refine ⟨m*empirical (lattice e) ω (uniform m),?_⟩
    rintro _ ⟨R,rfl⟩
    exact empirical_upper _ _ hm R.property.toTraced
  have lower (R : {R : Mat m // Traced R}) :
      (1-b)*(1-6*b)*(1-b)*value e R.val ≤ result := by
    let P : Domain m d := ⟨_,regularize R.property hm dp⟩
    have l : (1-6*b)*value e P.val ≤ empirical (lattice e) ω P.val := by
      unfold b
      linarith only [(abs_le.mp (ha P)).1]
    calc
      _ = (1-b)*((1-6*b)*((1-b)*value e R.val)) := by ring
      _ ≤ (1-b)*((1-6*b)*value e P.val) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mix_lower e hm dp R.property) (by linarith)) (by linarith)
      _ ≤ (1-b)*opt := mul_le_mul_of_nonneg_left (l.trans (le_ciSup hb P)) (by linarith)
      _ ≤ result := good
  have hw : 0 < (1-b)*(1-6*b)*(1-b) :=
    mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have ll : (1-b)*(1-6*b)*(1-b)*fullValue e ≤ result := by
    letI : Nonempty {R : Mat m // Traced R} := ⟨⟨_,trace_uniform hm⟩⟩
    exact (le_div_iff₀' hw).mp (ciSup_le fun R => (le_div_iff₀' hw).mpr (lower R))
  constructor
  · apply le_trans _ ll
    apply mul_le_mul_of_nonneg_right _ fp.le
    change 1-100*b ≤ _
    linarith only [bp, sq_nonneg b, mul_le_mul_of_nonneg_right bu (sq_nonneg b)]
  · have h : result ≤ (1+6*b)*value e Q := by
      change empirical (lattice e) ω Q ≤ _
      unfold b
      have ha' : |empirical (lattice e) ω Q - value e Q| ≤
          6*(1/(d:ℝ))*value e Q := ha ⟨Q,hq.1⟩
      linarith only [(abs_le.mp ha').2]
    exact h.trans ((mul_le_mul_of_nonneg_left (le_fullValue e hm hq.1.toTraced)
      (by positivity)).trans (mul_le_mul_of_nonneg_right
        (show 1+6*b ≤ 1+100*b by linarith) fp.le))

end IPGeometry.Forms
