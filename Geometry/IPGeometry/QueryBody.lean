import IPGeometry.Root
import IP.Recovery

/-!
# A bounded decision query as a Gaussian root

Take the real relaxation of the rows and scale all coordinates by the
same positive reciprocal as the executable Gaussian solver. The scaled
integer lattice intersects this compact convex set exactly at the scaled
solutions of the bounded query. No full-dimensionality is required.
-/

open IP
open IP.Gaussian (rootScale)
open scoped Real InnerProductSpace
noncomputable section

namespace IPGeometry.QueryBody

variable {n : ℕ} {q : IP.System n} {B : ℕ}

/-- The real relaxation in the initial hidden coordinates. -/
def body (q : IP.System n) (B : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (∀ i, |x i| ≤ (B : ℝ) / rootScale n B) ∧
       ∀ r ∈ q, (∑ i, (r.a i : ℝ) * x i) ≤ (r.b : ℝ) / rootScale n B}

/-- The embedding of the original integer lattice at the initial scale. -/
def scaled (B : ℕ) (x : IP.Point n) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (fun i => (x i : ℝ) / rootScale n B)

private theorem scale_pos (n B : ℕ) : 0 < (rootScale n B : ℝ) := by
  exact_mod_cast (show 0 < rootScale n B from Nat.zero_lt_succ _)

theorem scaled_injective (B : ℕ) : Function.Injective (scaled (n := n) B) := by
  intro x y he
  funext i
  have hh : (x i : ℝ) / rootScale n B = (y i : ℝ) / rootScale n B :=
    congrArg (fun v : EuclideanSpace ℝ (Fin n) => v i) he
  exact_mod_cast (div_left_inj' (scale_pos n B).ne').mp hh

theorem scaled_row (B : ℕ) (a x : IP.Point n) :
    (∑ i, (a i : ℝ) * scaled B x i) = (dot a x : ℝ) / rootScale n B := by
  change (∑ i, (a i : ℝ) * ((x i : ℝ) / rootScale n B)) = _
  simp [dot, List.finRange, List.map_ofFn, List.sum_ofFn, Finset.sum_div, mul_div_assoc]

/-- Exact correspondence on the scaled lattice, including boundary points. -/
theorem scaled_mem_iff {x : IP.Point n} :
    scaled B x ∈ body q B ↔ Feasible q x ∧ InBox B x := by
  have hrow (r : IP.Row n) :
      (∑ i, (r.a i : ℝ) * scaled B x i) ≤ (r.b : ℝ) / rootScale n B ↔
        dot r.a x ≤ r.b := by
    rw [scaled_row, div_le_div_iff_of_pos_right (scale_pos n B), Int.cast_le]
  have hbox (i : Fin n) : |scaled B x i| ≤ (B : ℝ) / rootScale n B ↔
      (x i).natAbs ≤ B := by
    change |(x i : ℝ) / rootScale n B| ≤ _ ↔ _
    rw [abs_div, abs_of_pos (scale_pos n B), div_le_div_iff_of_pos_right (scale_pos n B),
      ← Int.cast_abs, ← Int.cast_natAbs, Nat.cast_le]
  simp only [body, Set.mem_setOf_eq, hrow, hbox, Feasible, InBox, and_comm]

theorem closed (q : IP.System n) (B : ℕ) : IsClosed (body q B) := by
  have hcoord (i : Fin n) : Continuous (fun x : EuclideanSpace ℝ (Fin n) => x i) :=
    PiLp.continuous_apply _ _ _
  rw [body, Set.setOf_and, Set.setOf_forall, Set.setOf_forall]
  apply IsClosed.inter
  · exact isClosed_iInter fun i => isClosed_le (hcoord i).abs continuous_const
  · refine isClosed_iInter fun r => ?_
    rw [Set.setOf_forall]
    refine isClosed_iInter fun _ => isClosed_le ?_ continuous_const
    exact continuous_finset_sum _ (fun i _ => continuous_const.mul (hcoord i))

theorem compact (q : IP.System n) (B : ℕ) : IsCompact (body q B) := by
  let R := Real.sqrt (∑ _i : Fin n, ((B : ℝ) / rootScale n B)^2)
  apply (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) R).of_isClosed_subset (closed q B)
  intro x hx
  rw [Metric.mem_closedBall, dist_zero_right, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _)
    ((Real.norm_eq_abs _).trans_le (hx.1 i)) 2

theorem convex (q : IP.System n) (B : ℕ) : Convex ℝ (body q B) := by
  intro x hx y hy a b ha hb hab
  have mix {u v z : ℝ} (hu : u ≤ z) (hv : v ≤ z) : a*u + b*v ≤ z := by
    refine (add_le_add (mul_le_mul_of_nonneg_left hu ha)
      (mul_le_mul_of_nonneg_left hv hb)).trans_eq ?_
    rw [← add_mul, hab, one_mul]
  constructor
  · intro i
    change |a*x i + b*y i| ≤ _
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
    exact mix (hx.1 i) (hy.1 i)
  · intro r hr
    change (∑ i, (r.a i : ℝ) * (a*x i + b*y i)) ≤ _
    refine le_trans (le_of_eq ?_) (mix (hx.2 r hr) (hy.2 r hr))
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-- The initial hidden Wills mass for any nonempty real relaxation. -/
theorem mass (hn : (body q B).Nonempty) :
    1 ≤ wills (body q B) ∧ wills (body q B) < 2 := by
  apply root_mass (EuclideanSpace.basisFun (Fin n) ℝ) (compact q B) hn B
  intro x hx i
  rw [← OrthonormalBasis.repr_apply_apply, EuclideanSpace.basisFun_repr]
  exact hx.1 i

theorem mass_of_feasible {x : IP.Point n} (hx : Feasible q x) (hb : InBox B x) :
    1 ≤ wills (body q B) ∧ wills (body q B) < 2 :=
  mass ⟨scaled B x, scaled_mem_iff.mpr ⟨hx, hb⟩⟩

end IPGeometry.QueryBody
