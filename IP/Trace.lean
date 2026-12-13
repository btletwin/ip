import IP.QueryPacket
import IP.Policy
import IP.BitMachine

/-!
# Actual transitions for each adaptive query

The input stack at entry to the decision procedure contains the request.
The output stack is empty on entry and holds one answer bit on return.
The two work stacks can carry arbitrary saved state. The body of every
call is charged its own number of machine transitions, with no overlap
between calls. The remaining steps pay for setup, recovery and output.
-/

namespace IP.Runtime

open IP.BitMachine IP.Policy

variable {n : Nat} {D : DecisionRun n} {P : Program} {k : Nat}

inductive Trace (D : DecisionRun n) (P : Program) (k : Nat) :
    Plan n (Answer n) → State → Bits → Nat → Prop where
  | done {a s} {finish spare : Bits} :
      P.trace s finish = .done (Encoding.output a) →
      Trace D P k (.done a) s (finish ++ spare) finish.length
  | ask {s i j q B next b overhead} {entry reply : Store} {prep block rest : Bits} :
      P.trace s prep = .live i entry →
      entry.input = Encoding.query q B k → entry.output = [] →
      P.trace (.live i entry) block = .live j reply → reply.output = [b] →
      D q B b block.length →
      Trace D P k (next b) (.live j reply) rest overhead →
      Trace D P k (.ask q B next) s (prep ++ block ++ rest) (prep.length + overhead)

variable {plan : Plan n (Answer n)} {s : State} {coins : Bits} {overhead : Nat}

/-- Erasing the machine states gives precisely an execution of the
adaptive policy. The used prefix pays for the sum of the two accounts. -/
theorem Trace.erase (h : Trace D P k plan s coins overhead) :
    ∃ a w, ∃ used spare : Bits, coins = used ++ spare ∧
      Executes D plan a w ∧ used.length = w + overhead ∧
      P.trace s used = .done (Encoding.output a) := by
  induction h with
  | @done a s finish spare halt =>
    exact ⟨a,0,finish,spare,rfl,.done _,(Nat.zero_add _).symm,halt⟩
  | @ask s i j q B next b overhead entry reply prep block rest setup _ _ step _ decide _ ih =>
    obtain ⟨a,w,used,spare,rfl,run,len,halt⟩ := ih
    refine ⟨a,block.length+w,prep ++ block ++ used,spare,(List.append_assoc ..).symm,
      .ask decide run,?_,?_⟩
    · simp only [List.length_append]; omega
    · rw [Program.trace_append, Program.trace_append, setup, step, halt]

theorem Trace.run {input : Bits} {allowance : Nat}
    (h : Trace D P k plan (initial input) coins overhead) (hu : overhead ≤ allowance) :
    ∃ a w, Executes D plan a w ∧
      P.run input (coins.take (w + allowance)) = some (Encoding.output a) := by
  obtain ⟨a,w,used,spare,rfl,run,len,halt⟩ := h.erase
  refine ⟨a,w,run,?_⟩
  have hlen : used.length ≤ w + allowance := by omega
  rw [Program.run, List.take_append, List.take_of_length_le hlen, Program.trace_append,
      halt, Program.trace_done]
  rfl

end IP.Runtime
