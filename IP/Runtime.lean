import IP.Specification
import IP.Trace
import IP.Budget
import IP.MachineRisk

/-!
# From local runs to a uniform bit-time bound

`Solves` in Specification.lean fixes the public claim. The proof of
`assemble` below separates the machine, optimization and probability
arguments. A simulation must account for the actual program on arbitrarily
long finite coin tapes. It need not know the final time cap. Only the
prefix charged on each history is available to the program on that path.
-/

namespace IP.Runtime

open IP.BitMachine IP.Policy IP.MachineRisk

/-- A local allocation for the first failed randomized operation. -/
inductive Allocation (k : Nat) : Risk.Tree → Prop where
  | fixed {N : Nat} {t : Risk.Tree} : 0 < N → t.calls ≤ N →
      Risk.Controlled (Risk.fixed (Risk.dyadic k) N) 0 t → Allocation k t
  | adaptive {t : Risk.Tree} :
      Risk.Controlled (Risk.adaptive (Risk.dyadic k)) 0 t → Allocation k t

abbrev Family := (n k : Nat) → DecisionRun n
abbrev Schedule := Nat → Risk.Tree → Prop

variable {P : Program} {n k A C : Nat} {p : Rational.System n} {c : Rational.Coeff n}

/-- On a successful history the answer must come from the adaptive
policy. Its charged work includes every bounded decision along that path.
The extra allowance pays for the reduction and input/output. -/
def Successful (D : DecisionRun n) (P : Program) (p : Rational.System n)
    (c : Rational.Coeff n) (k A C : Nat) (coins : Bits) : Prop :=
  ∃ overhead, Trace D P k (Policy.optimize p c) (initial (Encoding.input p c k)) coins overhead ∧
    overhead ≤ price A C n (BitSize.input p c) k

/-- A failed history may return any packet. The watchdog must still halt. -/
def Stopped (P : Program) (p : Rational.System n) (c : Rational.Coeff n)
    (k A C : Nat) (coins : Bits) : Prop :=
  ∃ out, P.run (Encoding.input p c k)
    (coins.take (price A (7*C+5) n (BitSize.input p c) k)) = some out

/-- A local simulation obligation. The tree may depend on the entire
input and on the available tape length. Every tape occurs exactly once.
No global failure probability or correctness predicate occurs here. -/
def Simulates (plan : Schedule) (D : Family) (P : Program) (A C : Nat) : Prop :=
  ∀ {n : Nat} (p : Rational.System n) (c : Rational.Coeff n) (k : Nat), 2 ≤ k →
    ∀ minTape : Nat, ∃ H : Nat, minTape ≤ H ∧ ∃ t : Risk.Tree,
      Accounts H (Successful (D n k) P p c k A C) (Stopped P p c k A C) (words H) t ∧
      plan k t

private theorem take_extend {input coins out : Bits} {u v : Nat}
    (h : P.run input (coins.take u) = some out) (hu : u ≤ v) :
    P.run input (coins.take v) = some out := by
  have hh := Program.run_append h ((coins.take v).drop u)
  have ht : (coins.take v).take u = coins.take u := by rw [List.take_take, Nat.min_eq_left hu]
  rw [← ht, List.take_append_drop] at hh
  exact hh

private theorem take_finish {input coins out : Bits} {u : Nat}
    (h : P.run input (coins.take u) = some out) : P.run input coins = some out := by
  simpa only [List.take_append_drop] using Program.run_append h (coins.drop u)

/-- **Global reduction.** A single program works on every input. Only
the local decision trees, their work estimates and their implementation
are supplied by the particular algorithm. -/
theorem assemble {plan : Schedule} {D : Family}
    (risk : ∀ {i t}, plan i t → Allocation i t)
    (exactD : ∀ d i, Exact (D d i))
    (priced : ∀ d i, Priced (D d i) A C i)
    (sim : Simulates plan D P A C) : Solves P := by
  refine ⟨A, 7*C+5, ?_⟩
  intro n p c k hk
  let input := Encoding.input p c k
  let T := price A (7*C+5) n (BitSize.input p c) k
  obtain ⟨H, hT, t, audit, allocation⟩ := sim p c k hk T
  have good (u : Bits) (hu : Successful (D n k) P p c k A C u) :
      ∃ out, P.run input (u.take T) = some out ∧ GoodOutput p c out := by
    obtain ⟨overhead, trace, within⟩ := hu
    obtain ⟨a, w, e, run⟩ := trace.run within
    obtain ⟨ha, hw⟩ := e.bound (exactD n k) (priced n k)
    exact ⟨_, take_extend run hw, a, rfl, ha⟩
  have stop : P.HaltsWithin input T := by
    intro u hu
    let v := u ++ List.replicate (H-T) false
    have hv : v ∈ words H := mem_words.mpr (by simp [v, hu, Nat.add_sub_of_le hT])
    have cut : v.take T = u := by unfold v; rw [← hu, List.take_left]
    rcases audit.cover v hv with hs | hs
    · obtain ⟨o, ho, _⟩ := good v hs
      exact ⟨o, cut ▸ ho⟩
    · obtain ⟨o, ho⟩ := hs
      exact ⟨o, by rw [← cut]; exact ho⟩
  refine ⟨stop, ?_⟩
  have hh := audit.bound (P := P) (input := input) (ok := GoodOutput p c)
    (fun u _ hs => by
      obtain ⟨o, ho, ok⟩ := good u hs
      exact ⟨o, take_finish ho, ok⟩)
    (fun _ _ hs => by
      obtain ⟨o, ho⟩ := hs
      exact ⟨o, take_finish ho⟩)
  rw [stop.bad_eq _ hT] at hh
  exact Rat.le_trans hh.2.1 (first_failure (risk allocation) hh.2.2)
where
  first_failure {i : Nat} {tree : Risk.Tree} (h : Allocation i tree) (hm : tree.mass = 1) :
      tree.firstFailure ≤ Risk.dyadic i := by
    have hd : 0 ≤ Risk.dyadic i := by
      unfold Risk.dyadic
      rw [← Rat.not_lt, Rat.div_lt_iff (Rat.natCast_pos.mpr (Nat.pow_pos (by decide))),
        Rat.zero_mul]
      decide
    rw [← tree.cap_exact (Nat.le_refl tree.work)]
    cases h with
    | fixed pos calls hc => exact Risk.gaussian_risk hd pos hc hm (Nat.le_refl _) calls
    | adaptive hc => exact Risk.nested_risk hd hc hm (Nat.le_refl _)

end IP.Runtime
