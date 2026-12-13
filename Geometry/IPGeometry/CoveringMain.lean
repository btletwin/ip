import IPGeometry.AveragedLine
import IPGeometry.Isotropic

/-!
# Geometric prerequisites

The targets `Averaged` and `Stable` have no free lattice or dimension
parameters. Here the two full statements are reduced to dimensions
at least two. The low-dimensional cases use the exact same tests.
-/

open Set
open scoped Pointwise

namespace IPGeometry.CoveringProblems

def AveragedAt (n : ℕ) : Prop :=
  ∀ (L : Set (Space n)), Admissible L →
    ∀ m (D : Fin (m+1) → Set (Space n)), Tests D →
      L + (2:ℝ) • MeanFiber.minkowski D = univ

def StableAt (G n : ℕ) : Prop :=
  ∀ (L D : Set (Space n)), IsStable L → Isotropic D → L + (G:ℝ) • D = univ

/-- Both assertions in dimensions zero and one. -/
theorem small_dimensions : ∀ n ≤ 1, AveragedAt n ∧ ∀ G ≥ 1, StableAt G n := by
  rintro (_ | _ | n) hn
  · refine ⟨?_, ?_⟩
    · intro L hl m D tests
      obtain ⟨e, he⟩ := hl.1
      choose x hx using fun i => (tests.1 i).2.2
      have hav : MeanFiber.avg x ∈ MeanFiber.minkowski D :=
        ⟨x,fun i => interior_subset (hx i),rfl⟩
      exact zero_dim he hav _
    · intro G _ L D hl hd
      obtain ⟨e, he, _⟩ := hl.1
      obtain ⟨x, hx⟩ := hd.1.2.2
      exact zero_dim he (interior_subset hx) _
  · refine ⟨fun _ hl _ _ tests => averaged_one hl tests, ?_⟩
    intro G hg L D hl hd
    have h : (1:ℝ) ≤ G := by exact_mod_cast hg
    exact stable_one_scaled hl hd (by linarith)
  · omega
where
  zero_dim {L D : Set (Space 0)} {e : Module.Basis (Fin 0) ℝ (Space 0)} {x}
      (he : Generated L e) (hx : x ∈ D) (r : ℝ) : L + r • D = univ := by
    obtain ⟨l, hl⟩ : L.Nonempty := he.symm ▸ Set.range_nonempty _
    exact eq_univ_of_forall fun z =>
      mem_add.mpr ⟨_, hl, _, mem_smul_set.mpr ⟨_,hx,rfl⟩, Subsingleton.elim _ z⟩

theorem averaged_iff : Averaged ↔ ∀ n ≥ 2, AveragedAt n := by
  refine ⟨fun h n _ => h n, fun h n => ?_⟩
  rcases le_or_gt 2 n with hn | hn
  · exact h n hn
  · exact (small_dimensions n (by omega)).1

theorem stable_iff : Stable ↔ ∃ G ≥ 1, ∀ n ≥ 2, StableAt G n := by
  constructor
  · rintro ⟨G,hG,h⟩
    exact ⟨G,hG,fun n _ => h n⟩
  · rintro ⟨G,hG,h⟩
    refine ⟨G,hG,fun n => ?_⟩
    rcases le_or_gt 2 n with hn | hn
    · exact h n hn
    · exact (small_dimensions n (by omega)).2 G hG

end IPGeometry.CoveringProblems
