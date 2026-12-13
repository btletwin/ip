import IP.Recovery

/-!
# Adaptive decision requests for optimization

A policy is a binary decision tree. At each request a run continues only
along the branch for the actual Boolean reply. The top-level policy below
produces the full answer including the unboundedness certificate. Its
interpreter agrees with the existing deterministic reduction on all three
fields, including the largest query size. A separate relation charges the
work of the bounded decision runs along this same path.
-/

namespace IP.Policy
variable {n : Nat} {α β : Type}

inductive Plan (n : Nat) (α : Type) where
  | done (value : α)
  | ask (rows : System n) (radius : Nat) (next : Bool → Plan n α)

def Plan.bind : Plan n α → (α → Plan n β) → Plan n β
  | .done x, f => f x
  | .ask q B next, f => .ask q B fun b => (next b).bind f

def eval (o : Recovery.Decision n) : Plan n α → Recovery.Result α
  | .done a => ⟨a,0,0⟩
  | .ask p B next =>
    let s := eval o (next (o p B))
    ⟨s.answer, 1 + s.calls, max (Recovery.queryBits p B) s.maxBits⟩

/-- Minimize the signed objective, recovering one bit per request. -/
def bisect (B : Nat) (p : System n) (c : Point n) : Nat → Int → Plan n Int
  | 0, a => .done a
  | k+1, a =>
    let half : Int := (2 ^ k : Nat)
    .ask (⟨c,a+half-1⟩ :: p) B fun yes => bisect B p c k (a + half * (!yes).toNat)

def minimum (B k : Nat) (p : System n) (c : Point n) :=
  bisect B p c (k+1) (-((2^k : Nat) : Int))

def recover (B L : Nat) : List (Fin n) → System n → Plan n (Point n)
  | [], _ => .done (fun _ => 0)
  | i :: is, p =>
    let u := Recovery.unitRow i
    (minimum B L p u).bind fun a =>
      (recover B L is (⟨u,a⟩ :: p)).bind fun x =>
        .done fun j => u j * a + (1-u j) * x j

def maximize (B L : Nat) (p : System n) (c : Point n) :=
  let a := fun i => -c i
  (minimum B (2*L) p a).bind fun v => recover B L (List.finRange n) (⟨a,v⟩ :: p)

/-- The recovery policy accepts fresh answers at every invocation,
including repetitions of an identical query on a path. -/
def optimize (p : Rational.System n) (c : Rational.Coeff n) : Plan n (Answer n) :=
  let L := BitSize.input p c
  let s := Rational.clear p
  let a := Rational.objective c
  let q := improvement s a
  .ask s (bound s) fun ok =>
    .ask q (bound q) fun ray =>
      (maximize (bound s) L s a).bind fun x =>
        (recover (bound q) L (List.finRange n) q).bind fun d =>
          .done (Recovery.classify ok ray x d)

private theorem eval_bind (o : Recovery.Decision n) (t : Plan n α) (f : α → Plan n β) :
    eval o (t.bind f) =
      let r := eval o t
      let s := eval o (f r.answer)
      (⟨s.answer, r.calls+s.calls, max r.maxBits s.maxBits⟩ : Recovery.Result β) := by
  induction t with
  | done x => simp [eval, Plan.bind]
  | ask p B g ih =>
    simp only [Plan.bind, eval, ih, Nat.add_assoc, Nat.max_assoc]

private theorem eval_bisect (o : Recovery.Decision n) (B : Nat) (p : System n)
    (c : Point n) (k : Nat) (a : Int) :
    eval o (bisect B p c k a) = Recovery.bisect o B p c k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih => simp only [eval, bisect, Recovery.bisect, Recovery.ask, ih]

private theorem eval_minimum (o : Recovery.Decision n) (B k : Nat)
    (p : System n) (c : Point n) :
    eval o (minimum B k p c) = Recovery.minimum o B k p c :=
  eval_bisect _ _ _ _ _ _

private theorem eval_recover (o : Recovery.Decision n) (B L : Nat)
    (is : List (Fin n)) (p : System n) :
    eval o (recover B L is p) = Recovery.recover o B L is p := by
  induction is generalizing p with
  | nil => rfl
  | cons i is ih =>
    simp only [recover, Recovery.recover, eval_bind, eval_minimum, ih, eval,
      Nat.add_zero, Nat.max_zero]

private theorem eval_maximize (o : Recovery.Decision n) (B L : Nat) (p : System n) (c : Point n) :
    eval o (maximize B L p c) = Recovery.maximize o B L p c := by
  simp only [maximize, Recovery.maximize, eval_bind, eval_minimum, eval_recover]

theorem eval_optimize (o : Recovery.Decision n) (p : Rational.System n) (c : Rational.Coeff n) :
    eval o (optimize p c) = Recovery.run o p c := by
  simp only [optimize, Recovery.run, Recovery.solve, Recovery.ask, eval_bind, eval_maximize,
    eval_recover, eval, Nat.add_zero, Nat.max_zero, Nat.max_assoc]
  congr 1
  omega

abbrev DecisionRun (n : Nat) := System n → Nat → Bool → Nat → Prop

/-- The sum is over the queries on one adaptive path, without charging
unvisited alternatives. Deterministic work outside the requests is
accounted for by the bit-machine simulation. -/
inductive Executes (D : DecisionRun n) : Plan n α → α → Nat → Prop where
  | done (a : α) : Executes D (.done a) a 0
  | ask {p B next b a price rest} :
      D p B b price → Executes D (next b) a rest →
      Executes D (.ask p B next) a (price + rest)

def Exact (D : DecisionRun n) : Prop :=
  ∀ {p B b t}, D p B b t → (b = true ↔ ∃ x, Feasible p x ∧ InBox B x)

def price (A C n size k : Nat) := 2^(A*n) * (size+k+2)^C

def Priced (D : DecisionRun n) (A C k : Nat) : Prop :=
  ∀ {p B b t}, D p B b t → t ≤ price A C n (n + Recovery.queryBits p B) k

theorem price_mono {A C k u v : Nat} (h : u ≤ v) :
    price A C n u k ≤ price A C n v k :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem Executes.account {D : DecisionRun n} {t : Plan n α} {a : α} {work A C k : Nat}
    (e : Executes D t a work) (exactD : Exact D) (priced : Priced D A C k)
    {o : Recovery.Decision n} (ho : Recovery.Exact o) :
    a = (eval o t).answer ∧
      work ≤ (eval o t).calls * price A C n (n + (eval o t).maxBits) k := by
  induction e with
  | done => simp [eval]
  | @ask p B next b a cost rest hq _ ih =>
    have hb : b = o p B := Bool.eq_iff_iff.mpr ((exactD hq).trans ho.symm)
    subst b
    simp only [eval, Nat.add_mul, Nat.one_mul]
    exact ⟨ih.1,Nat.add_le_add
      (Nat.le_trans (priced hq) (price_mono (Nat.add_le_add_left (Nat.le_max_left _ _) _)))
      (Nat.le_trans ih.2 (Nat.mul_le_mul_left _ (price_mono
        (Nat.add_le_add_left (Nat.le_max_right _ _) _))))⟩

end IP.Policy
