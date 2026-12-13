import IPGeometry.RandomBits

/-!
# One random word for an entire table of estimates

The entries may share all their randomness. The extra confidence bits
are determined by a bound on the length of the list of requests.
-/

namespace IPGeometry.Sampling

variable {Ω ι : Type*} [Fintype Ω] {k n : ℕ}

theorem list_risk (l : List ι) (E : ι → Ω → Prop) (hl : l.length ≤ 2^n)
    (h : ∀ i ∈ l, Rare Ω (k+n) (E i)) :
    Rare Ω k (fun w => ∃ i ∈ l, E i w) := by
  classical
  have bound (s : List ι) (hs : ∀ i ∈ s, Rare Ω (k+n) (E i)) :
      (selected (fun w => ∃ i ∈ s, E i w)).card * 2^(k+n) ≤ s.length * Fintype.card Ω := by
    induction s with
    | nil => simp [selected]
    | cons a s ih =>
      have hu : selected (fun w => ∃ i ∈ a :: s, E i w) ⊆
          selected (E a) ∪ selected (fun w => ∃ i ∈ s, E i w) := by
        intro w hw
        obtain ⟨i,hi,he⟩ := mem_selected.mp hw
        apply Finset.mem_union.mpr
        rcases List.mem_cons.mp hi with rfl|hi
        · exact Or.inl (mem_selected.mpr he)
        · exact Or.inr (mem_selected.mpr ⟨i,hi,he⟩)
      have hc := (Finset.card_le_card hu).trans (Finset.card_union_le _ _)
      apply (Nat.mul_le_mul_right _ hc).trans
      rw [Nat.add_mul, List.length_cons, Nat.succ_mul, Nat.add_comm (s.length * _)]
      exact Nat.add_le_add (hs a (List.mem_cons_self ..))
        (ih fun i hi => hs i (List.mem_cons_of_mem _ hi))
  have hb := (bound l h).trans (Nat.mul_le_mul_right _ hl)
  rw [pow_add, ← Nat.mul_assoc, Nat.mul_comm (2^n)] at hb
  exact Nat.le_of_mul_le_mul_right hb (by positivity)

end IPGeometry.Sampling
