import IP.NestedCuts
import IPGeometry.Nested
import IPGeometry.Transfer
import IPGeometry.MidpointSections

/-!
# Polyhedral shells and the residual-section estimate

The rational rows in §4.4 give one central polyhedron and one outer
polyhedron per row at each dyadic scale. These lemmas interpret the
constructed inequalities over the reals. On an outer piece the
contracted point violates the strict inner envelope. Log-concavity
and the midpoint estimate (4.1) then give the exponential term of (2.4).
-/

open IP.NestedCuts IP.Rational IPGeometry.Transfer
namespace IPGeometry.NestedCuts

variable {n : ℕ}

private theorem eval_embed (a c : Coeff n) : eval a (embed c) = (IP.Transfer.linear a c : ℝ) := by
  unfold eval IP.Transfer.linear
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons]
    simp [embed]

private theorem eval_neg (a : Coeff n) (x : Vec n) :
    eval (fun i => -a i) x = -eval a x := by
  unfold eval
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, Rat.cast_neg]
    ring

private theorem eval_mix (a : Coeff n) (c x : Vec n) (u v : ℝ) :
    eval a (u • c + v • x) = u * eval a c + v * eval a x := by
  unfold eval
  induction List.finRange n with
  | nil => simp
  | cons i is ih =>
    rw [List.map_cons, List.sum_cons, ih]
    simp only [List.map_cons, List.sum_cons, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

theorem inside_convex (p : System n) : Convex ℝ {x | Inside p x} := by
  intro x hx y hy a b ha hb hab r hr
  rw [eval_mix]
  have h := add_le_add (mul_le_mul_of_nonneg_left (hx r hr) ha)
    (mul_le_mul_of_nonneg_left (hy r hr) hb)
  rwa [← add_mul, hab, one_mul] at h

theorem outer_iff (c : Coeff n) (p : System n) (t : ℚ) (x : Vec n) :
    (∃ s ∈ shell c p t, Inside s x) ↔
      Inside (central c p t) x ∧ ∃ r ∈ p, ((dilate c t r).b : ℝ) ≤ eval r.a x := by
  have he (r : Row n) : Inside (IP.NestedCuts.exterior (dilate c t r) :: central c p t) x ↔
      ((dilate c t r).b : ℝ) ≤ eval r.a x ∧ Inside (central c p t) x := by
    simp only [Inside, List.forall_mem_cons, IP.NestedCuts.exterior, dilate, eval_neg,
      Rat.cast_neg, neg_le_neg_iff]
  constructor
  · rintro ⟨s,hs,hx⟩
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hs
    exact ⟨((he r).mp hx).2, r, hr, ((he r).mp hx).1⟩
  · rintro ⟨hx,r,hr,hp⟩
    exact ⟨_, List.mem_map.mpr ⟨r,hr,rfl⟩, (he r).mpr ⟨hp,hx⟩⟩

/-- Every point in the last dilate belongs to a constructed piece,
including points on any number of shared faces. -/
theorem pieces_cover (c : Coeff n) (p : System n) (t : ℚ) (k : ℕ) (x : Vec n)
    (hx : Inside (central c p (2^k*t)) x) :
    ∃ s ∈ pieces c p t k, Inside s x := by
  induction k with
  | zero =>
    simp only [pow_zero, one_mul] at hx
    exact ⟨_, List.mem_cons_self, hx⟩
  | succ k ih =>
    by_cases h : Inside (central c p (2^k*t)) x
    · obtain ⟨s,hs,hi⟩ := ih h
      exact ⟨s, List.mem_append_left _ hs, hi⟩
    · simp only [Inside, central, List.forall_mem_map] at h
      push_neg at h
      obtain ⟨r,hr,hv⟩ := h
      have hs : 2 * (2^k*t) = 2^(k+1)*t := by ring
      rw [hs] at hv
      obtain ⟨s,hs,hi⟩ := (outer_iff c p (2^(k+1)*t) x).mpr ⟨hx, r, hr, hv.le⟩
      exact ⟨s, List.mem_append_right _ hs, hi⟩

def mix (c x : Vec n) (u : ℝ) : Vec n := (1-u) • c + u • x

private theorem threshold_iff (c : Coeff n) (x : Vec n) (t : ℚ) (ht : 0 < t)
    (r : Row n) :
    ((dilate c t r).b : ℝ) ≤ eval r.a x ↔ (r.b : ℝ) ≤ eval r.a (mix (embed c) x (t:ℝ)⁻¹) := by
  have ht' : (0 : ℝ) < t := by exact_mod_cast ht
  rw [mix, eval_mix, eval_embed]
  simp only [dilate, Rat.cast_add, Rat.cast_mul, Rat.cast_sub]
  field_simp [ht']
  constructor <;> intro h <;> linarith

/-- Each point of an outer piece contracts outside the inner high-volume
region whenever the envelope's rows have strictly positive slack there. -/
theorem excludes_inner (c : Coeff n) (p : System n) (t : ℚ) (ht : 0 < t)
    {inner : Set (Vec n)} (slack : ∀ y ∈ inner, ∀ r ∈ p, eval r.a y < r.b)
    {s : System n} (hs : s ∈ shell c p t) {x : Vec n} (hx : Inside s x) :
    mix (embed c) x (t:ℝ)⁻¹ ∉ inner := by
  obtain ⟨_,r,hr,hv⟩ := (outer_iff c p t x).mp ⟨s,hs,hx⟩
  exact fun hz => (slack _ hz r hr).not_ge ((threshold_iff c x t ht r).mp hv)

/-- The usual logarithmic concavity inequality on the positive support.
A zero boundary fiber is allowed. -/
def LogConcaveOn (Y : Set (Vec n)) (g : Vec n → ℝ) : Prop :=
  ∀ c ∈ Y, ∀ x ∈ Y, ∀ u : ℝ, 0 ≤ u → u ≤ 1 → 0 < g c → 0 < g x →
    0 < g (mix c x u) ∧
      (1-u)*Real.log (g c) + u*Real.log (g x) ≤ Real.log (g (mix c x u))

/-- For a particular row piece, the section-volume interpolation (4.1)
continues to pay for boundary points whose own full-dimensional fiber has
zero volume. This is the second inequality of (2.4), with c = 49/50. -/
theorem residual_bound {Y : Set (Vec n)} (cv : Convex ℝ Y) (c : Coeff n)
    (hc : embed c ∈ Y) (p : System n) {q : ℕ} (hq : 0 < q) {t : ℚ}
    (ht : 2 ≤ t) {g φ : Vec n → ℝ} {v : ℝ}
    (hg : ∀ y ∈ Y, 0 ≤ g y) (lc : LogConcaveOn Y g)
    (pos : 0 < g (embed c)) (near : 99*v ≤ 100*g (embed c))
    (slack : ∀ y ∈ Y, Real.exp (-(q:ℝ))*v ≤ g y → ∀ r ∈ p, eval r.a y < r.b)
    (midpoint : ∀ x ∈ Y, φ x ≤ g (mix (embed c) x (1/2)) ^ 2 / g (embed c))
    {s : System n} (hs : s ∈ shell c p t) {x : Vec n} (hx : x ∈ Y) (hi : Inside s x) :
    φ x ≤ g (embed c) * Real.exp (-(49/50:ℝ) * t * q) := by
  let m := mix (embed c) x (1/2)
  let z := mix (embed c) x (t:ℝ)⁻¹
  have ht' : (2:ℝ) ≤ t := by exact_mod_cast ht
  have tp : (0:ℝ) < t := by linarith
  have hm : m ∈ Y := cv hc hx (by norm_num) (by norm_num) (by norm_num)
  have hz : z ∈ Y := cv hc hx (by
    have h := (inv_le_one_of_one_le₀ (by linarith : (1:ℝ) ≤ t)); linarith)
    (inv_nonneg.mpr tp.le) (by ring)
  have he := excludes_inner c p t (by linarith) (inner :=
    {y | y ∈ Y ∧ Real.exp (-(q:ℝ))*v ≤ g y}) (fun y hy => slack y hy.1 hy.2) hs hi
  have hout : g z ≤ Real.exp (-(q:ℝ))*v := le_of_not_ge (fun h => he ⟨hz,h⟩)
  by_cases hp : 0 < g m
  · have hmid : mix (embed c) m (2/(t:ℝ)) = z := by
      ext i
      simp only [z, m, mix, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv]
      ring
    obtain ⟨hpz,hlog⟩ := lc _ hc _ hm (2/(t:ℝ)) (by positivity)
      ((div_le_one tp).mpr ht') pos hp
    rw [hmid] at hpz hlog
    have hq' : (1:ℝ) ≤ q := by exact_mod_cast hq
    have hratio : (51/50:ℝ) ≤ Real.exp ((q:ℝ)/50) := by
      linarith [Real.add_one_le_exp ((q:ℝ)/50)]
    have hv : v ≤ Real.exp ((q:ℝ)/50) * g (embed c) :=
      le_trans (by linarith) (mul_le_mul_of_nonneg_right hratio pos.le)
    have hbound : g z ≤ g (embed c) * Real.exp (-(49/50:ℝ)*q) := calc
      _ ≤ Real.exp (-(q:ℝ))*v := hout
      _ ≤ Real.exp (-(q:ℝ))*(Real.exp ((q:ℝ)/50)*g (embed c)) :=
        mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le
      _ = _ := by rw [← mul_assoc, ← Real.exp_add, mul_comm]; congr 2; ring
    have hu := Real.log_le_log hpz hbound
    rw [Real.log_mul pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hu
    have hh := mul_le_mul_of_nonneg_right (hlog.trans hu) tp.le
    field_simp [tp.ne'] at hh
    have hl : 2*Real.log (g m) - Real.log (g (embed c)) ≤
        Real.log (g (embed c)) - 49/50*(t:ℝ)*q := by linarith
    refine (midpoint x hx).trans ?_
    change g m^2 / g (embed c) ≤ _
    calc
      _ = Real.exp (2*Real.log (g m) - Real.log (g (embed c))) := by
        rw [Real.exp_sub, two_mul, Real.exp_add, Real.exp_log hp, Real.exp_log pos, sq]
      _ ≤ _ := Real.exp_le_exp.mpr hl
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add, Real.exp_log pos]; congr 2; ring
  · have hm₀ : g m = 0 := le_antisymm (le_of_not_gt hp) (hg m hm)
    have h := midpoint x hx
    change φ x ≤ g m^2 / g (embed c) at h
    rw [hm₀, zero_pow (by decide : 2 ≠ 0), zero_div] at h
    exact h.trans (mul_nonneg pos.le (Real.exp_pos _).le)

/-- At the last scale the homothetic copy of the reference fiber occupies
enough volume to put every contracted point inside the envelope. -/
theorem terminal_cover {Y : Set (Vec n)} (cv : Convex ℝ Y) (c : Coeff n)
    (hc : embed c ∈ Y) (p : System n) (t : ℚ) (k s q : ℕ) (hq : 0 < q)
    (ht : 2*((s:ℚ)+1) ≤ 2^k*t) {g : Vec n → ℝ} {v : ℝ}
    (hv : 0 ≤ v) (h₀ : 0 ≤ g (embed c)) (near : 99*v ≤ 100*g (embed c))
    (inner : ∀ y ∈ Y, Real.exp (-(q:ℝ))*v ≤ g y → Inside p y)
    (fiberCopy : ∀ x ∈ Y, ∀ u : ℝ, 0 ≤ u → u ≤ 1 →
      (1-u)^s * g (embed c) ≤ g (mix (embed c) x u)) {x : Vec n} (hx : x ∈ Y) :
    ∃ S ∈ pieces c p t k, Inside S x := by
  let T : ℚ := 2^k*t
  have hT : 2*((s:ℝ)+1) ≤ (T:ℝ) := by
    exact_mod_cast (show 2*((s:ℚ)+1) ≤ T from ht)
  let u : ℝ := (2*(T:ℝ))⁻¹
  have hp : 0 < (2:ℝ)*T := by linarith [Nat.cast_nonneg (α := ℝ) s]
  have hu : 0 ≤ u := inv_nonneg.mpr hp.le
  have hu₁ : u ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have hsu : (s:ℝ)*u ≤ 1/4 := by
    rw [show (s:ℝ)*u = s/(2*(T:ℝ)) by simp [u,div_eq_mul_inv], div_le_iff₀ hp]
    linarith
  have hs : (3/4:ℝ) ≤ (1-u)^s := by
    have h := one_add_mul_le_pow (show -2 ≤ -u by linarith) s
    rw [← sub_eq_add_neg, mul_neg] at h
    linarith
  have he : Real.exp (-(q:ℝ)) ≤ 1/2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num : (0:ℝ) < 1/2)]
    norm_num
    linarith [Real.add_one_le_exp (q:ℝ), show (1:ℝ) ≤ q by exact_mod_cast hq]
  have hcopy := fiberCopy x hx u hu hu₁
  have hinside := inner (mix (embed c) x u)
    (cv hc hx (sub_nonneg.mpr hu₁) hu (by ring))
    ((mul_le_mul_of_nonneg_right he hv).trans ((show (1/2:ℝ)*v ≤ 3/4*g (embed c) by
      linarith).trans ((mul_le_mul_of_nonneg_right hs h₀).trans hcopy)))
  apply pieces_cover
  intro r hr
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
  have hrow := hinside a ha
  rw [mix,eval_mix,eval_embed] at hrow
  change eval a.a x ≤ ((dilate c (2*T) a).b : ℝ)
  simp only [dilate, Rat.cast_add, Rat.cast_mul, Rat.cast_sub, Rat.cast_ofNat]
  change (1-(2*(T:ℝ))⁻¹) * _ + (2*(T:ℝ))⁻¹ * _ ≤ _ at hrow
  have hpT : (0:ℝ) < T := by linarith
  field_simp [hp,hpT] at hrow
  linarith

/-- Section estimates that precede the cut construction in §§4.1–4.3. -/
structure FiberEnvelope (c : Coeff n) (p : System n) (q : ℕ) where
  domain : Set (Vec n)
  convex : Convex ℝ domain
  center_mem : embed c ∈ domain
  volume : Vec n → ℝ
  maximum : ℝ
  nonneg : ∀ y ∈ domain, 0 ≤ volume y
  concave : LogConcaveOn domain volume
  positive : 0 < volume (embed c)
  near_maximum : 99*maximum ≤ 100*volume (embed c)
  slack : ∀ y ∈ domain, Real.exp (-(q:ℝ))*maximum ≤ volume y →
    ∀ r ∈ p, eval r.a y < r.b

structure FiberData (c : Coeff n) (p : System n) (q : ℕ) extends FiberEnvelope c p q where
  sectionMass : Vec n → ℝ
  midpoint : ∀ x ∈ domain, sectionMass x ≤ volume (mix (embed c) x (1/2))^2 / volume (embed c)

/-- Take the supremum over all tested affine sections, including sections
contained in the boundary of the original body. -/
noncomputable def FiberEnvelope.ofSlices {c : Coeff n} {p : System n} {q : ℕ}
    (D : FiberEnvelope c p q) (tests : Vec n → Set ℝ)
    (slices : ∀ x ∈ D.domain, ∀ G ∈ tests x, Nonempty
      (TransverseSlices G (D.volume (embed c)) (D.volume (mix (embed c) x (1/2))))) :
    FiberData c p q where
  toFiberEnvelope := D
  sectionMass x := sSup (tests x)
  midpoint x hx := Real.sSup_le (fun G hG => (slices x hx G hG).elim fun s => s.bound D.positive)
    (div_nonneg (sq_nonneg _) D.positive.le)

/-- Supply the expansion estimate on the lower projection and monotonicity of
the unaffected levels. The residual part of the existing recurrence is then
proved from the actual outer rows and the section supremum. -/
theorem FiberData.outerPiece {c : Coeff n} {p : System n} {q : ℕ} (D : FiberData c p q)
    (hq : 0 < q) {t : ℚ} (ht : 2 ≤ t) {S : System n} (hS : S ∈ shell c p t)
    {levels : Finset ℕ} {U V : Nested.Sections} {j b : ℕ} {H T : ℝ}
    (scale : (t:ℝ) = 2^b * Nested.scale T j) (ref : D.volume (embed c) ≤ U.val j)
    (lower : V.val (j-1) ≤ (H * 2^j * t)^q * U.val (j-1))
    (residual : V.val j ≤ sSup (D.sectionMass '' {x | x ∈ D.domain ∧ Inside S x}))
    (other : ∀ i ∈ levels, i ≠ j → i ≠ j-1 → V.val i ≤ U.val i) :
    Nested.OuterPiece levels j q b H T (49/50) U V := by
  unfold Nested.OuterPiece
  rw [← scale]
  refine ⟨lower, residual.trans (Real.sSup_le ?_ (mul_nonneg (Real.exp_pos _).le (U.nn _))), other⟩
  rintro _ ⟨x,⟨hx,hi⟩,rfl⟩
  have h := residual_bound D.convex c D.center_mem p hq ht D.nonneg D.concave
    D.positive D.near_maximum D.slack D.midpoint hS hx hi
  rw [mul_comm (D.volume (embed c))] at h
  exact h.trans (mul_le_mul_of_nonneg_left ref (Real.exp_pos _).le)

end IPGeometry.NestedCuts
