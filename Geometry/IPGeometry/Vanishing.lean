import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Choosing a finite set of vanishing inequalities

The finite-dimensional step in §7.1 of the long manuscript, §3.3 of the
isotropic covering manuscript and §6.2 of the Gaussian draft. We construct
probability vectors supported on at most two indices. For arbitrary real
arrays they test domination of a positive multiple of a chosen profile.
-/

open Real Set Finset
noncomputable section
namespace IPGeometry.Vanishing
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def atom (i : ι) : ι → ℝ := Pi.single i 1

def pair (a : ι → ℝ) (i j k : ι) :=
  (-a j * atom i k + a i * atom j k) / (a i - a j)

def tests (a : ι → ℝ) : Set (ι → ℝ) :=
  {q | (∃ i, 0 ≤ a i ∧ q = atom i) ∨
       (∃ i j, 0 < a i ∧ a j < 0 ∧ q = pair a i j)}

def dot (q b : ι → ℝ) := ∑ i, q i * b i

theorem finite (a : ι → ℝ) : (tests a).Finite := by
  apply ((Set.finite_range (atom (ι := ι))).union
    (Set.finite_range (fun p : ι × ι => pair a p.1 p.2))).subset
  rintro q (⟨i,_,rfl⟩ | ⟨i,j,_,_,rfl⟩)
  · exact Or.inl ⟨i,rfl⟩
  · exact Or.inr ⟨(i,j),rfl⟩

theorem atom_dot (i : ι) (b : ι → ℝ) : dot (atom i) b = b i := by
  unfold dot
  rw [sum_eq_single i]
  · simp [atom]
  · intro j _ h
    simp [atom, Pi.single_eq_of_ne h]
  · simp

omit [DecidableEq ι] in
private theorem sumDiv (f : ι → ℝ) (x : ℝ) :
    (∑ i, f i) / x = ∑ i, f i / x := by
  simp only [div_eq_mul_inv, sum_mul]

theorem pair_dot (a b : ι → ℝ) (i j : ι) :
    dot (pair a i j) b = (-a j * b i + a i * b j) / (a i - a j) := by
  simp only [dot, pair, div_mul_eq_mul_div, add_mul, mul_assoc, ← sumDiv, sum_add_distrib,
    ← mul_sum]
  rw [show (∑ k, atom i k * b k) = b i from atom_dot i b,
      show (∑ k, atom j k * b k) = b j from atom_dot j b]

theorem probability {a q : ι → ℝ} (h : q ∈ tests a) :
    (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧ 0 ≤ dot q a := by
  have hn (i j : ι) : 0 ≤ atom i j := by
    rcases eq_or_ne j i with rfl | hh
    · simp [atom]
    · simp [atom, Pi.single_eq_of_ne hh]
  have ha (i : ι) : ∑ k, atom i k = 1 := by
    simpa [dot] using atom_dot i (fun _ => 1)
  rcases h with ⟨i,hi,rfl⟩ | ⟨i,j,hi,hj,rfl⟩
  · exact ⟨hn i, ha i, (atom_dot i a).symm ▸ hi⟩
  · have hp : 0 < a i - a j := sub_pos.mpr (hj.trans hi)
    refine ⟨fun k => div_nonneg (add_nonneg (mul_nonneg (neg_nonneg.mpr hj.le) (hn i k))
      (mul_nonneg hi.le (hn j k))) hp.le, ?_, ?_⟩
    · simp only [pair, ← sumDiv, sum_add_distrib, ← mul_sum, ha, mul_one]
      rw [show -a j + a i = a i - a j by ring, div_self hp.ne']
    · rw [pair_dot, show -a j * a i + a i * a j = 0 by ring, zero_div]

/-- The two-point inequalities are sufficient, with no boundedness
assumptions on the entries of the arrays. -/
theorem domination {a b : ι → ℝ} (ha : ∃ i, 0 < a i) (hb : ∃ j, b j < 0)
    (h : ∀ q ∈ tests a, 0 ≤ dot q b) : ∃ t : ℝ, 0 < t ∧ ∀ i, t * a i ≤ b i := by
  have hu (i : ι) (hi : 0 ≤ a i) : 0 ≤ b i := by
    rw [← atom_dot i b]
    exact h _ (Or.inl ⟨i,hi,rfl⟩)
  let P := univ.filter fun i => 0 < a i
  have hp : P.Nonempty := by
    obtain ⟨i,hi⟩ := ha
    exact ⟨i,mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩
  obtain ⟨i,hi,hmin⟩ := P.exists_min_image (fun k => b k / a k) hp
  have hi' := (mem_filter.mp hi).2
  let t := b i / a i
  have ht : 0 ≤ t := div_nonneg (hu i hi'.le) hi'.le
  have he : t * a i = b i := div_mul_cancel₀ _ hi'.ne'
  have hm (j : ι) : t * a j ≤ b j := by
    rcases lt_trichotomy 0 (a j) with h₁|h₁|h₁
    · exact (le_div_iff₀ h₁).mp (hmin j (mem_filter.mpr ⟨Finset.mem_univ _,h₁⟩))
    · have hh := hu j h₁.le
      rwa [← h₁, mul_zero]
    · have hh := h _ (Or.inr ⟨i,j,hi',h₁,rfl⟩)
      rw [pair_dot, le_div_iff₀ (sub_pos.mpr (h₁.trans hi')), zero_mul, ← he] at hh
      apply le_of_mul_le_mul_left _ hi'
      linarith only [hh]
  refine ⟨t,ht.lt_of_ne ?_,hm⟩
  obtain ⟨j,hj⟩ := hb
  intro heq
  have := hm j
  rw [← heq, zero_mul] at this
  exact hj.not_ge this

def objective (c a : ι → ℝ) := ∑ i, c i * exp (-a i)

omit [DecidableEq ι] in
theorem objective_anti {a b c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (h : ∀ i, a i ≤ b i) :
    objective c b ≤ objective c a :=
  sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg (h i))) (hc i)

/-- Minima with zero-dimensional image give a finite simultaneous
certificate. The analytic implication from the certificate to a lattice
point is the distinct vanishing criterion. -/
theorem certificate {T : Type*} (H : T → ι → ℝ) (cost : T → ℝ) (dimension : T → ℕ)
    {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i)
    (zero : ∃ z, H z = 0 ∧ dimension z ≠ 0)
    (neg : ∀ v, 0 < cost v → ∃ i, H v i < 0)
    (pos : ∀ v i, 0 < H v i → 0 < cost v)
    (scale : ∀ v (t : ℝ), 0 < t → ∃ w, dimension w = dimension v ∧ ∀ i, H w i = H v i / t)
    {x : T} (least : ∀ v, objective c (H x) ≤ objective c (H v))
    (isolated : ∀ v, objective c (H v) = objective c (H x) → dimension v = 0) :
    ∃ Q : Set (ι → ℝ), Q.Finite ∧ Q.Nonempty ∧
      (∀ q ∈ Q, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1) ∧
      (∃ v, 0 < cost v ∧ ∀ q ∈ Q, 0 ≤ dot q (H v)) ∧
      (∀ v, 0 < cost v → (∀ q ∈ Q, 0 ≤ dot q (H v)) → dimension v = 0) := by
  have ha : ∃ i, 0 < H x i := by
    obtain ⟨z,hz,hd⟩ := zero
    by_contra! he
    refine hd (isolated z (le_antisymm (objective_anti hc ?_) (least z)))
    rw [hz]
    exact he
  obtain ⟨i,hi⟩ := ha
  refine ⟨tests (H x), finite _, ⟨atom i, Or.inl ⟨i,hi.le,rfl⟩⟩,
    fun _ hq => ⟨(probability hq).1,(probability hq).2.1⟩,
    ⟨x,pos x i hi,fun _ hq => (probability hq).2.2⟩, ?_⟩
  intro v hv hh
  obtain ⟨t,ht,hm⟩ := domination ⟨i,hi⟩ (neg v hv) hh
  obtain ⟨w,hd,he⟩ := scale v t ht
  rw [← hd]
  apply isolated
  refine le_antisymm (objective_anti hc ?_) (least w)
  intro j
  rw [he, le_div_iff₀ ht, mul_comm]
  exact hm j

end IPGeometry.Vanishing
