import IP.BitMachine
import IP.Risk

/-!
# First failures on fair-coin machine runs

Every split and every call partitions its actual sample words by a list
permutation. At a call, only words surviving all earlier calls proceed to
the continuation. Both rejected words and successful leaves must certify
termination in the allotted number of bit operations.
-/

namespace IP.MachineRisk

open BitMachine Risk

/-- Absolute probability of a collection of length-T coin words. -/
def fraction (T : Nat) (ws : List Bits) : Rat := (ws.length : Rat) / ((2^T : Nat) : Rat)

theorem fraction_append (T : Nat) (xs ys : List Bits) :
    fraction T (xs ++ ys) = fraction T xs + fraction T ys := by
  simp only [fraction, List.length_append, Rat.natCast_add, Rat.div_def, Rat.add_mul]

@[simp] theorem fraction_nil (T : Nat) : fraction T [] = 0 := by
  rw [fraction, Rat.div_def]
  exact Rat.zero_mul _

@[simp] theorem fraction_words (T : Nat) : fraction T (words T) = 1 := by
  have h := Rat.mul_div_cancel (a := 1) (Rat.ne_of_gt (Rat.natCast_pos.mpr
    (Nat.pow_pos (n := T) (show 0 < 2 by decide))))
  rw [Rat.one_mul] at h
  rw [fraction, words_length]
  exact h

theorem fraction_le (T : Nat) {xs ys : List Bits} (h : xs.length ≤ ys.length) :
    fraction T xs ≤ fraction T ys := by
  have hp : 0 < ((2^T : Nat) : Rat) := Rat.natCast_pos.mpr (Nat.pow_pos (by decide))
  apply Rat.le_of_mul_le_mul_right _ hp
  rw [fraction, fraction, Rat.div_mul_cancel (Rat.ne_of_gt hp),
    Rat.div_mul_cancel (Rat.ne_of_gt hp)]
  exact Rat.natCast_le_natCast.mpr h

/-- A witness that a first-failure tree accounts for the given words. -/
inductive Accounts (T : Nat) (Good Bad : Bits → Prop) : List Bits → Tree → Prop where
  | done {ws : List Bits} (success : ∀ c ∈ ws, Good c) :
      Accounts T Good Bad ws (.done (fraction T ws))
  | step {ws : List Bits} {t : Tree} (tail : Accounts T Good Bad ws t) :
      Accounts T Good Bad ws (.step t)
  | call {ws xs ys : List Bits} {t : Tree} (perm : ws.Perm (xs ++ ys))
      (lost : ∀ c ∈ xs, Bad c) (tail : Accounts T Good Bad ys t) :
      Accounts T Good Bad ws (.call (fraction T xs) t)
  | split {ws xs ys : List Bits} {l r : Tree} (perm : ws.Perm (xs ++ ys))
      (left : Accounts T Good Bad xs l) (right : Accounts T Good Bad ys r) :
      Accounts T Good Bad ws (.split l r)

namespace Accounts

variable {T : Nat} {Good Bad : Bits → Prop} {ws : List Bits} {t : Tree}

theorem mass (h : Accounts T Good Bad ws t) : t.mass = fraction T ws := by
  induction h with
  | done => rfl
  | step _ ih => exact ih
  | call hp _ _ ih =>
    rw [Tree.mass, ih, ← fraction_append, fraction, fraction, hp.length_eq]
  | split hp _ _ ih₁ ih₂ =>
    rw [Tree.mass, ih₁, ih₂, ← fraction_append, fraction, fraction, hp.length_eq]

private theorem append_all {p : Bits → Prop} {x y : List Bits}
    (hx : ∀ c ∈ x, p c) (hy : ∀ c ∈ y, p c) :
    ∀ c ∈ x ++ y, p c := fun c hc => (List.mem_append.mp hc).elim (hx c) (hy c)

/-- Each word has a single place in the partition. The lost side has
exactly the tree's first-failure mass. -/
theorem partition (h : Accounts T Good Bad ws t) :
    ∃ xs ys : List Bits, ws.Perm (xs ++ ys) ∧ (∀ c ∈ xs, Bad c) ∧
      (∀ c ∈ ys, Good c) ∧ t.firstFailure = fraction T xs := by
  induction h with
  | @done ws hs => exact ⟨[], ws, List.Perm.refl _, by simp, hs, (fraction_nil _).symm⟩
  | step _ ih => exact ih
  | @call ws xs ys t hp lost _ ih =>
    obtain ⟨u, v, huv, hu, hv, he⟩ := ih
    refine ⟨xs ++ u, v, ?_, append_all lost hu, hv, ?_⟩
    · rw [List.append_assoc]
      exact hp.trans (huv.append_left _)
    · rw [Tree.firstFailure, he, fraction_append]
  | split hp _ _ ih₁ ih₂ =>
    obtain ⟨u, v, huv, hu, hv, he⟩ := ih₁
    obtain ⟨a, b, hab, ha, hb, hf⟩ := ih₂
    refine ⟨u ++ a, v ++ b, ?_, append_all hu ha, append_all hv hb, ?_⟩
    · refine (hp.trans (huv.append hab)).trans ?_
      rw [List.append_assoc, List.append_assoc]
      exact (List.perm_append_comm_assoc v a b).append_left u
    · rw [Tree.firstFailure, he, hf, fraction_append]

theorem cover (h : Accounts T Good Bad ws t) (c : Bits) (hc : c ∈ ws) : Good c ∨ Bad c := by
  obtain ⟨_, _, hp, hb, hg, _⟩ := h.partition
  exact (List.mem_append.mp (hp.mem_iff.mp hc)).elim (fun h => .inr (hb c h))
    (fun h => .inl (hg c h))

/-- A union bound on a concrete experiment. Any accepting path is allowed
to occur among the charged words. A timed-out path always counts as failure. -/
theorem filtered_le (h : Accounts T Good Bad ws t) (reject : Bits → Bool)
    (hg : ∀ c ∈ ws, Good c → ¬ reject c = true) :
    fraction T (ws.filter reject) ≤ t.firstFailure := by
  obtain ⟨xs, ys, hp, _, hd, he⟩ := h.partition
  have hz : ys.filter reject = [] := List.filter_eq_nil_iff.mpr fun c hc =>
    hg c (hp.mem_iff.mpr (List.mem_append.mpr (.inr hc))) (hd c hc)
  rw [he]
  apply fraction_le
  rw [(hp.filter reject).length_eq, List.filter_append, hz, List.append_nil]
  exact List.length_filter_le _ _

theorem bound (h : Accounts T Good Bad (words T) t)
    {P : Program} {input : Bits} {ok : Bits → Prop}
    (hg : ∀ c : Bits, c.length = T → Good c → ∃ out, P.run input c = some out ∧ ok out)
    (hb : ∀ c : Bits, c.length = T → Bad c → ∃ out, P.run input c = some out) :
    P.HaltsWithin input T ∧ P.bad input ok T ≤ t.firstFailure ∧ t.mass = 1 := by
  refine ⟨?_, ?_, h.mass.trans (fraction_words T)⟩
  · intro c hc
    rcases h.cover c (mem_words.mpr hc) with hgood | hbad
    · obtain ⟨out, ho, _⟩ := hg c hc hgood
      exact ⟨out, ho⟩
    · exact hb c hc hbad
  · refine h.filtered_le (fun c => failed ok (P.run input c)) ?_
    intro c hc hgood hfail
    exact (failed_iff _ _).mp hfail (hg c (mem_words.mp hc) hgood)

end Accounts

end IP.MachineRisk
