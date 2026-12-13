import IP.ProjectionSize
import IP.LatticeSearch

/-!
# Integer branch-and-cut certificates

The tree type is shared with the cost analysis. A positive certificate
contains the point itself. Negative leaves derive an impossible inequality
using the original constraints, box bounds, and integral cutting planes.
Branches annotate each child with extra constraints. Their regions must
cover the entire integer box, independently of the parent constraints.
-/

namespace IP.Certificates

open LatticeSearch (unit dot_unit dot_swap)

variable {n B : Nat} {p : System n} {a : Point n} {b : Int}

/-- A derivation of a·x ≤ b. Division requires an exact common factor of
all coefficients, but the right side may be rounded down. -/
inductive Derived (p : System n) (B : Nat) : Point n → Int → Prop where
  | row (r : Row n) (hr : r ∈ p) : Derived p B r.a r.b
  | upper (i : Fin n) : Derived p B (unit i) B
  | lower (i : Fin n) : Derived p B (fun j => -unit i j) B
  | add {a c : Point n} {b d : Int} (left : Derived p B a b) (right : Derived p B c d) :
      Derived p B (fun i => a i + c i) (b+d)
  | scale {a : Point n} {b : Int} (k : Int) (hk : 0 ≤ k) (h : Derived p B a b) :
      Derived p B (fun i => k * a i) (k*b)
  | divide {a : Point n} {b : Int} (k : Int) (hk : 0 < k)
      (h : Derived p B (fun i => k * a i) b) : Derived p B a (b/k)

private theorem dot_neg (a x : Point n) : dot (fun i => -a i) x = -dot a x := by
  rw [dot_swap _ x, dot_swap a x]
  simpa only [Int.neg_one_mul] using dot_smul x (-1) a

theorem Derived.valid (h : Derived p B a b) {x : Point n} (hp : Feasible p x)
    (hx : InBox B x) : dot a x ≤ b := by
  induction h with
  | row r hr => exact hp r hr
  | upper i =>
    rw [dot_swap, dot_unit]
    have := hx i
    omega
  | lower i =>
    rw [dot_neg, dot_swap, dot_unit]
    have := hx i
    omega
  | add _ _ ih₁ ih₂ =>
    rw [dot_swap, dot_add, dot_swap x, dot_swap x]
    exact Int.add_le_add ih₁ ih₂
  | scale k hk _ ih =>
    rw [dot_swap, dot_smul, dot_swap x]
    exact Int.mul_le_mul_of_nonneg_left ih hk
  | @divide a b k hk _ ih =>
    rw [dot_swap, dot_smul, dot_swap x, Int.mul_comm] at ih
    exact (Int.le_ediv_iff_mul_le hk).mpr ih

variable {T : Type u} {children : T → List T} {t : T}

/-- The list of child annotations has exactly the order and multiplicity
of the tree's children. Inductive certificates require finite evidence. -/
inductive Certified (children : T → List T) : System n → Nat → T → Bool → Prop where
  | yes {p : System n} {B : Nat} {t : T} (x : Point n)
      (hp : Feasible p x) (hx : InBox B x) : Certified children p B t true
  | no {p : System n} {B : Nat} {t : T} {b : Int} (leaf : children t = [])
      (cut : Derived p B (fun _ => 0) b) (neg : b < 0) : Certified children p B t false
  | branch {p : System n} {B : Nat} {t : T} (cases : List (T × System n))
      (nodes : cases.map Prod.fst = children t)
      (cover : ∀ x, InBox B x → ∃ z ∈ cases, Feasible z.2 x)
      (sub : ∀ z ∈ cases, Certified children (z.2 ++ p) B z.1 false) :
      Certified children p B t false

theorem Certified.exact {b : Bool} (h : Certified children p B t b) :
    b = true ↔ ∃ x, Feasible p x ∧ InBox B x := by
  induction h with
  | yes x hp hx => exact ⟨fun _ => ⟨x, hp, hx⟩, fun _ => rfl⟩
  | no _ cut neg =>
    refine ⟨by intro h; contradiction, ?_⟩
    rintro ⟨x, hp, hx⟩
    have hn := cut.valid hp hx
    have hz : dot (fun _ => 0) x = 0 := by
      rw [dot_swap]
      simpa using dot_smul x 0 x
    rw [hz] at hn
    omega
  | branch cases _ cover _ ih =>
    refine ⟨by intro h; contradiction, ?_⟩
    rintro ⟨x, hp, hx⟩
    obtain ⟨z, hz, he⟩ := cover x hx
    refine (ih z hz).mpr ⟨x, ?_, hx⟩
    intro r hr
    exact (List.mem_append.mp hr).elim (he r) (hp r)

/-- A branch at an arbitrary integral hyperplane. The two integer
halfspaces are consecutive, so the split covers every lattice point. -/
theorem Certified.split {l r : T} (nodes : children t = [l,r]) (a : Point n) (k : Int)
    (lo : Certified children (⟨a,k⟩ :: p) B l false)
    (hi : Certified children (⟨fun i => -a i,-(k+1)⟩ :: p) B r false) :
    Certified children p B t false := by
  refine .branch [(l,[⟨a,k⟩]),(r,[⟨fun i => -a i,-(k+1)⟩])] nodes.symm ?_ ?_
  · intro x _
    by_cases h : dot a x ≤ k
    · refine ⟨_, List.mem_cons_self, ?_⟩
      simpa [Feasible] using h
    · refine ⟨_, List.Mem.tail _ List.mem_cons_self, ?_⟩
      simp [Feasible, dot_neg]
      omega
  · intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact lo
    · rw [List.mem_singleton.mp hz]
      exact hi

/-- Two divisions and one addition certify an empty projected strip.
The signed generator of an arbitrary row is computed by column reduction.
The rounded upper and lower bounds are in coordinates of the projected lattice. -/
theorem empty_strip {a : Point (n+1)} {p : System (n+1)} {u v : Int}
    (upper : Derived p B a u) (lower : Derived p B (fun i => -a i) v)
    (leaf : children t = []) (nonzero : (IntegralFiber.normalize a).generator ≠ 0)
    (empty : let g : Int := (IntegralFiber.normalize a).generator.natAbs
             u / g + v / g < 0) : Certified children p B t false := by
  let g : Int := (IntegralFiber.normalize a).generator.natAbs
  have hg : 0 < g := by
    change 0 < ((IntegralFiber.normalize a).generator.natAbs : Int)
    omega
  let c : Point (n+1) := fun i => a i / g
  have he (i : Fin (n+1)) : g * c i = a i := by
    rw [Int.mul_comm]
    apply Int.ediv_mul_cancel
    exact Int.natAbs_dvd.mpr ((IntegralFiber.image_iff _ _).mp ⟨unit i, dot_unit a i⟩)
  have hu : Derived p B c (u/g) :=
    .divide g hg ((funext he).symm ▸ upper)
  have hv : Derived p B (fun i => -c i) (v/g) := by
    apply Derived.divide g hg
    simpa only [Int.mul_neg, he] using lower
  have cut := hu.add hv
  rw [show (fun i => c i + -c i) = (fun _ => 0) by funext i; omega] at cut
  exact .no leaf cut empty

/-- Two divisions and an addition exclude the entire odd-sum family
at one leaf, with no dependence on the magnitude of m or of the box. -/
theorem oddSum (m B : Nat) (leaf : children t = []) :
    Certified children (ProjectionSize.oddSum m) B t false := by
  have hi : Derived (ProjectionSize.oddSum m) B (fun _ => 1) ((2*(m:Int)+1)/2) := by
    apply Derived.divide 2 (by decide)
    exact Derived.row ⟨fun _ => 2,2*(m:Int)+1⟩ List.mem_cons_self
  have lo : Derived (ProjectionSize.oddSum m) B (fun _ => -1) ((-(2*(m:Int)+1))/2) := by
    apply Derived.divide 2 (by decide)
    exact Derived.row ⟨fun _ => -2,-(2*(m:Int)+1)⟩ (.tail _ List.mem_cons_self)
  exact .no leaf (hi.add lo) (by omega)


/-! ## Completeness by a finite box partition

This construction is an existence proof. Its possible width grows as
(2B+1)^n, even for instances with a short cutting-plane certificate.
-/

/-- One leaf for every integer point of the box. -/
def boxChildren (n B : Nat) : Option (Point n) → List (Option (Point n))
  | none => (Nested.enumerate [] B).map some
  | some _ => []

theorem box_width (n B : Nat) : (boxChildren n B none).length ≤ (2*B+1)^n := by
  rw [boxChildren, List.length_map]
  exact Nested.enumerate_length_le _ _

/-- The cell associated with x requires each left side to be at least
its value at x. Every x lies in its own cell. -/
def cell (p : System n) (x : Point n) : System n :=
  p.map fun r => ⟨fun i => -r.a i, -dot r.a x⟩

theorem mem_cell (p : System n) (x : Point n) : Feasible (cell p x) x := by
  intro r hr
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp hr
  simp [dot_neg]

/-- A row violated at x is contradicted by the corresponding cell bound.
The contradiction requires just one addition. -/
theorem cell_leaf {x : Point n} (h : ¬ Feasible p x) (B : Nat) :
    Certified (boxChildren n B) (cell p x ++ p) B (some x) false := by
  simp only [Feasible, Classical.not_forall, Int.not_le] at h
  obtain ⟨r, hr, hv⟩ := h
  have hx : Derived (cell p x ++ p) B r.a r.b :=
    .row r (List.mem_append.mpr (.inr hr))
  have hy : Derived (cell p x ++ p) B (fun i => -r.a i) (-dot r.a x) :=
    .row ⟨fun i => -r.a i, -dot r.a x⟩
      (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨r, hr, rfl⟩)))
  have he := hx.add hy
  rw [show (fun i => r.a i + -r.a i) = (fun _ => 0) by funext i; omega] at he
  exact .no rfl he (by omega)

theorem refutation (h : ¬ ∃ x, Feasible p x ∧ InBox B x) :
    Certified (boxChildren n B) p B none false := by
  let xs := Nested.enumerate ([] : System n) B
  refine .branch (xs.map fun x => (some x, cell p x)) ?_ ?_ ?_
  · simp [xs, boxChildren, Function.comp_def]
  · intro x hx
    have hm : x ∈ xs := Nested.mem_enumerate.mpr ⟨by simp [Feasible], hx⟩
    exact ⟨_, List.mem_map.mpr ⟨x, hm, rfl⟩, mem_cell p x⟩
  · intro z hz
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hz
    exact cell_leaf (fun hp => h ⟨x, hp, (Nested.mem_enumerate.mp hx).2⟩) B

/-- The proof system is complete for bounded decisions. -/
theorem complete (p : System n) (B : Nat) :
    ∃ b, Certified (boxChildren n B) p B none b := by
  by_cases h : ∃ x, Feasible p x ∧ InBox B x
  · obtain ⟨x, hp, hx⟩ := h
    exact ⟨true, .yes x hp hx⟩
  · exact ⟨false, refutation h⟩

/-- The exhaustive certificate shape can certify either solver's answer.
It need not have the shape or running time of the solver's execution. -/
theorem both_decisions (p : System n) (B : Nat) :
    Certified (boxChildren n B) p B none (Gaussian.decideBox p B) ∧
    Certified (boxChildren n B) p B none (Nested.decideBox p B) := by
  obtain ⟨b, hb⟩ := complete p B
  have hg : Gaussian.decideBox p B = b :=
    Bool.eq_iff_iff.mpr (Gaussian.decideBox_iff.trans hb.exact.symm)
  have hn : Nested.decideBox p B = b :=
    Bool.eq_iff_iff.mpr (Nested.decideBox_iff.trans hb.exact.symm)
  rw [hg, hn]
  exact ⟨hb, hb⟩

end IP.Certificates
