import IPGeometry.RandomBits
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Adaptive use of independent blocks of fair bits

The state may be arbitrary and the next event may depend on all
earlier blocks. Count words by their first block, charging all
continuations after a rejected block and applying the inductive bound
to the state reached after an accepted block.
-/

open IP.BitMachine IPGeometry.Sampling
namespace IPGeometry.WordRisk

variable {α : Type*}

/-- Consume exactly one block per step. -/
def run (r : ℕ) (step : α → Bits → α) : ℕ → α → Bits → α
  | 0, a, _ => a
  | i+1, a, w => run r step i (step a (w.take r)) (w.drop r)

theorem run_succ (r : ℕ) (step : α → Bits → α) (i : ℕ) (a : α) (w : Bits) :
    run r step (i+1) a w = run r step i (step a (w.take r)) (w.drop r) := rfl

def AllGood (r : ℕ) (step : α → Bits → α) (ok : α → Bits → Prop) : ℕ → α → Bits → Prop
  | 0, _, _ => True
  | i+1, a, w => ok a (w.take r) ∧ AllGood r step ok i (step a (w.take r)) (w.drop r)

theorem AllGood.succ {r i : ℕ} {step : α → Bits → α} {ok : α → Bits → Prop}
    {a : α} {w : Bits} (h : AllGood r step ok (i+1) a w) :
    ok a (w.take r) ∧ AllGood r step ok i (step a (w.take r)) (w.drop r) := h

/-- Every prefix uses the same blocks and states as the planned run. -/
theorem AllGood.prefix {r i : ℕ} {step : α → Bits → α} {ok : α → Bits → Prop}
    {a : α} {w : Bits} (h : AllGood r step ok i a w) :
    ∀ j ≤ i, AllGood r step ok j a w := by
  induction i generalizing a w with
  | zero =>
    intro j hj
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact h
  | succ i ih =>
    rintro (_ | j) hj
    · trivial
    · exact ⟨h.1, ih h.2 j (Nat.le_of_succ_le_succ hj)⟩

private theorem lengths {i r : ℕ} {w : Bits} (h : w.length = (i+1)*r) :
    (w.take r).length = r ∧ (w.drop r).length = i*r := by
  rw [Nat.succ_mul] at h
  rw [List.length_take, List.length_drop, h]
  omega

theorem allGood_valid (r i : ℕ) (step : α → Bits → α) (ok : α → Bits → Prop)
    (valid : α → Prop)
    (hstep : ∀ a w, valid a → w.length = r → ok a w → valid (step a w))
    {a : α} (ha : valid a) {w : Bits} (hw : w.length = i*r)
    (hg : AllGood r step ok i a w) : valid (run r step i a w) := by
  induction i generalizing a w with
  | zero => exact ha
  | succ i ih =>
    obtain ⟨h₁,h₂⟩ := lengths hw
    rw [AllGood] at hg
    rw [run]
    exact ih (hstep _ _ ha h₁ hg.1) h₂ hg.2

/-- Bounding a rejection count by any covering list allows duplicates in the cover. -/
theorem rejects_cover {n : ℕ} {E : Bits → Prop} {xs : List Bits}
    (h : ∀ w, w.length = n → E w → w ∈ xs) : (rejects n E).length ≤ xs.length := by
  have hn : (rejects n E).Nodup := (words_nodup n).filter _
  rw [← List.toFinset_card_of_nodup hn]
  refine (Finset.card_le_card ?_).trans xs.toFinset_card_le
  intro w hw
  obtain ⟨h₁,h₂⟩ := rejects_mem.mp (List.mem_toFinset.mp hw)
  exact List.mem_toFinset.mpr (h w h₁ h₂)

theorem rejects_mono {n : ℕ} {E F : Bits → Prop}
    (h : ∀ w, w.length = n → E w → F w) :
    (rejects n E).length ≤ (rejects n F).length :=
  rejects_cover fun w hw hE => rejects_mem.mpr ⟨hw, h w hw hE⟩

theorem rejects_le (n : ℕ) (E : Bits → Prop) : (rejects n E).length ≤ 2^n := by
  rw [← words_length]
  exact rejects_cover fun _ hw _ => mem_words.mpr hw

private theorem blocks_bound (xs : List Bits) (ys : Bits → List Bits)
    (C B : ℕ) (h : ∀ x ∈ xs, (ys x).length * C ≤ B) :
    (xs.flatMap fun x => (ys x).map (x ++ ·)).length * C ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_map, List.length_cons,
      Nat.add_mul, Nat.succ_mul]
    have h₁ := h x List.mem_cons_self
    have h₂ := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    omega

/-- One split into a rejected first block or a rejected continuation
after an accepted first block. -/
theorem split_bound {r n C B : ℕ} (ok : Bits → Prop) (tail : Bits → Bits → Prop)
    (h : ∀ x, x.length = r → ok x → (rejects n (tail x)).length * C ≤ B) :
    (rejects (n+r) (fun w => ¬ (ok (w.take r) ∧ ¬ tail (w.take r) (w.drop r)))).length * C ≤
    (rejects r (fun x => ¬ ok x)).length * (2^n * C) + 2^r * B := by
  let bad := rejects r fun x => ¬ ok x
  let good := rejects r ok
  let first := bad.flatMap fun x => (words n).map (x ++ ·)
  let later := good.flatMap fun x => (rejects n (tail x)).map (x ++ ·)
  have cover : (rejects (n+r)
      (fun w => ¬ (ok (w.take r) ∧ ¬ tail (w.take r) (w.drop r)))).length ≤
      (first ++ later).length := by
    apply rejects_cover
    intro w hw he
    have hl : (w.take r).length = r := by rw [List.length_take, hw]; omega
    have ht : (w.drop r).length = n := by rw [List.length_drop, hw]; omega
    apply List.mem_append.mpr
    by_cases hgood : ok (w.take r)
    · have hb : tail (w.take r) (w.drop r) :=
        Classical.byContradiction fun h' => he ⟨hgood,h'⟩
      exact Or.inr (List.mem_flatMap.mpr ⟨w.take r, rejects_mem.mpr ⟨hl,hgood⟩,
        List.mem_map.mpr ⟨w.drop r, rejects_mem.mpr ⟨ht,hb⟩, List.take_append_drop _ _⟩⟩)
    · exact Or.inl (List.mem_flatMap.mpr ⟨w.take r, rejects_mem.mpr ⟨hl,hgood⟩,
        List.mem_map.mpr ⟨w.drop r, mem_words.mpr ht, List.take_append_drop _ _⟩⟩)
  refine (Nat.mul_le_mul_right C cover).trans ?_
  rw [List.length_append, Nat.add_mul]
  refine Nat.add_le_add (blocks_bound bad (fun _ => words n) C (2^n * C) (by simp)) ?_
  refine (blocks_bound good (fun x => rejects n (tail x)) C B ?_).trans
    (Nat.mul_le_mul_right B (rejects_le r ok))
  intro x hx
  obtain ⟨hl,hx'⟩ := rejects_mem.mp hx
  exact h x hl hx'

theorem failure_bound (r k i : ℕ) (step : α → Bits → α) (ok : α → Bits → Prop)
    (valid : α → Prop)
    (hrisk : ∀ a, valid a → (rejects r (fun w => ¬ ok a w)).length * 2^k ≤ 2^r)
    (hstep : ∀ a w, valid a → w.length = r → ok a w → valid (step a w))
    {a : α} (ha : valid a) :
    (rejects (i*r) (fun w => ¬ AllGood r step ok i a w)).length * 2^k ≤ i * 2^(i*r) := by
  induction i generalizing a with
  | zero => simp [AllGood, rejects]
  | succ i ih =>
    have h := split_bound (r := r) (n := i*r) (C := 2^k) (B := i * 2^(i*r))
      (ok a) (fun x y => ¬ AllGood r step ok i (step a x) y)
      (fun x hx ho => ih (hstep a x ha hx ho))
    simp only [not_not] at h
    rw [Nat.succ_mul i r]
    refine h.trans ?_
    rw [Nat.mul_comm (2^(i*r)) (2^k), ← Nat.mul_assoc]
    refine (Nat.add_le_add_right (Nat.mul_le_mul_right _ (hrisk a ha)) _).trans ?_
    rw [pow_add]
    exact le_of_eq (by ring)

/-- Any integer exponent covering the number of rounds suffices. -/
theorem failure_small_of_le (r k i j : ℕ) (hi : i ≤ 2^j)
    (step : α → Bits → α) (ok : α → Bits → Prop) (valid : α → Prop)
    (hrisk : ∀ a, valid a → (rejects r (fun w => ¬ ok a w)).length * 2^(k+j) ≤ 2^r)
    (hstep : ∀ a w, valid a → w.length = r → ok a w → valid (step a w))
    {a : α} (ha : valid a) :
    (rejects (i*r) (fun w => ¬ AllGood r step ok i a w)).length * 2^k ≤ 2^(i*r) := by
  have h := (failure_bound r (k+j) i step ok valid hrisk hstep ha).trans
    (Nat.mul_le_mul_right _ hi)
  rw [pow_add, ← Nat.mul_assoc, Nat.mul_comm (2^j)] at h
  exact Nat.le_of_mul_le_mul_right h (by positivity)

theorem failure_small (r k i : ℕ) (step : α → Bits → α) (ok : α → Bits → Prop)
    (valid : α → Prop)
    (hrisk : ∀ a, valid a →
      (rejects r (fun w => ¬ ok a w)).length * 2^(k + (i.log2 + 1)) ≤ 2^r)
    (hstep : ∀ a w, valid a → w.length = r → ok a w → valid (step a w))
    {a : α} (ha : valid a) :
    (rejects (i*r) (fun w => ¬ AllGood r step ok i a w)).length * 2^k ≤ 2^(i*r) :=
  failure_small_of_le r k i (i.log2 + 1) (Nat.le_of_lt Nat.lt_log2_self)
    step ok valid hrisk hstep ha

end IPGeometry.WordRisk
