import IP.Policy
import IP.Gaussian

/-!
# Composing the adaptive query budgets

The price at input length L is 2^(A n) (L + k + 2)^C. A single
global allowance includes the charged decision runs on the actual path
and one additional price at the original input length. A separate
simulation has to account for the work performed between requests.
-/

namespace IP.Policy

theorem price_mono_all {A A' C C' n n' u v k k' : Nat}
    (ha : A ≤ A') (hc : C ≤ C') (hn : n ≤ n') (hs : u ≤ v) (hk : k ≤ k') :
    price A C n u k ≤ price A' C' n' v k' := by
  unfold price
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul ha hn))
    (Nat.le_trans (Nat.pow_le_pow_left (by omega : u+k+2 ≤ v+k'+2) _)
      (Nat.pow_le_pow_right (by omega) hc))

theorem price_mono_params {A A' C C' n u k : Nat} (ha : A ≤ A') (hc : C ≤ C') :
    price A C n u k ≤ price A' C' n u k :=
  price_mono_all ha hc (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _)

private theorem linear_le_power {x : Nat} (hx : 2 ≤ x) {d : Nat} (hd : 1 ≤ d) :
    x ≤ x^d := by
  simpa using Nat.pow_le_pow_right (by omega : x > 0) hd

/-- Pad a query by the dimension and accuracy parameter. -/
theorem query_allowance {L n : Nat} (hn : n ≤ L) (k : Nat) :
    n + Recovery.queryBudget L + k + 2 ≤ (L+k+2)^7 := by
  let x := L+k+2
  have hx : 2 ≤ x := by omega
  have hlin := linear_le_power hx (by decide : 1 ≤ 3)
  have hprod := Nat.mul_le_mul (by omega : 2*L+2 ≤ 2*x)
    (Nat.mul_le_mul (by omega : L+1 ≤ x) (by omega : 2*L+2 ≤ 2*x))
  have he : 2*x * (x * (2*x)) = 4*x^3 := by
    rw [show (4 : Nat) = 2*2 by rfl, Nat.pow_succ, Nat.pow_succ, Nat.pow_one]
    ac_rfl
  rw [he] at hprod
  have hfour : 10 ≤ x^4 := Nat.le_trans (by decide : 10 ≤ 2^4)
    (Nat.pow_le_pow_left hx _)
  calc
    _ ≤ 10 * x^3 := by unfold Recovery.queryBudget; omega
    _ ≤ x^4 * x^3 := Nat.mul_le_mul_right _ hfour
    _ = x^7 := (Nat.pow_add x 4 3).symm

/-- The extra unit covers one price at the original input length. -/
theorem calls_allowance {L n : Nat} (hn : n ≤ L) (k : Nat) :
    3 + 2*L + 2*n*(L+1) + 1 ≤ (L+k+2)^5 := by
  let x := L+k+2
  have hx : 2 ≤ x := by omega
  have hlin := linear_le_power hx (by decide : 1 ≤ 2)
  have hprod := Nat.mul_le_mul (by omega : 2*n ≤ 2*x) (by omega : L+1 ≤ x)
  rw [Nat.mul_assoc 2 x x, ← Nat.pow_two] at hprod
  have hthree : 4 ≤ x^3 := Nat.le_trans (by decide : 4 ≤ 2^3)
    (Nat.pow_le_pow_left hx _)
  calc
    _ ≤ 4 * x^2 := by omega
    _ ≤ x^3 * x^2 := Nat.mul_le_mul_right _ hthree
    _ = x^5 := (Nat.pow_add x 3 2).symm

theorem charge_allowance {L n calls bits work A C k : Nat}
    (hn : n ≤ L) (hc : calls ≤ 3 + 2*L + 2*n*(L+1))
    (hb : bits ≤ Recovery.queryBudget L)
    (hw : work ≤ calls * price A C n (n + bits) k) :
    work + price A C n L k ≤ price A (7*C+5) n L k := by
  let x := L+k+2
  have hx : 2 ≤ x := by omega
  have hq : n + bits + k + 2 ≤ x^7 :=
    Nat.le_trans (by omega) (query_allowance hn k)
  have hscale {s : Nat} (hs : s+k+2 ≤ x^7) :
      price A C n s k ≤ price A (7*C) n L k := by
    unfold price
    rw [Nat.pow_mul _ 7 C]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hs _)
  have hcount : calls + 1 ≤ x^5 := Nat.le_trans (by omega) (calls_allowance hn k)
  calc
    _ ≤ calls * price A (7*C) n L k + price A (7*C) n L k :=
      Nat.add_le_add (Nat.le_trans hw (Nat.mul_le_mul_left _ (hscale hq)))
        (hscale (linear_le_power hx (by decide)))
    _ = (calls+1) * price A (7*C) n L k := (Nat.succ_mul _ _).symm
    _ ≤ x^5 * price A (7*C) n L k := Nat.mul_le_mul_right _ hcount
    _ = price A (7*C+5) n L k := by
      unfold price x
      rw [Nat.pow_add]
      ac_rfl

/-- A path with exact, individually priced decisions returns a correct
answer. Its charge leaves an additional original-size price in the budget. -/
theorem Executes.bound {n A C k : Nat} {D : DecisionRun n} {p : Rational.System n}
    {c : Rational.Coeff n} {a : Answer n} {work : Nat}
    (e : Executes D (optimize p c) a work) (ex : Exact D) (pr : Priced D A C k) :
    Rational.Correct p c a ∧
    work + price A C n (BitSize.input p c) k ≤ price A (7*C+5) n (BitSize.input p c) k := by
  have ha := e.account ex pr (o := Gaussian.decideBox) Gaussian.decideBox_iff
  rw [eval_optimize] at ha
  refine ⟨ha.1.symm ▸ (Recovery.run_correct Gaussian.decideBox Gaussian.decideBox_iff p c).1, ?_⟩
  exact charge_allowance (BitSize.dimension_le p c)
    (Nat.le_of_eq (Recovery.run_calls Gaussian.decideBox p c))
    (Recovery.run_maxBits Gaussian.decideBox p c) ha.2

end IP.Policy
