import OMAReductions.R_opg_generalised_empty_hexagon_conjecture_R1
-- Credit: @longvvy

/-!
# Empty convex hexagons

The layer argument follows Pavel Valtr, "On the Empty Hexagon Theorem",
https://kam.mff.cuni.cz/~valtr/h.pdf, Section 3. We use a non-sharp Ramsey
bound and start with a minimal 200-gon. All auxiliary points belong to the
original finite set. A positive determinant means a counterclockwise turn.

* `Tip` expresses that the rays at a vertex have a transitive angular order.
  The lemmas on `fill` relate it to the real convex hull used in the statement.
* `Free` is the local absence of empty hexagons. It passes to the next layer.
  `Free.extend` chooses a closest point to add to an empty polygon.
* `Run.cost` bounds the number of outer points covered along a chain of
  occupied triangles. We count sector incidences and subtract incidences
  at common vertices. `tally` bounds the cost of replacing a chain and
  `Wheel.lower` proves the resulting count covers the outer layer.
* `Wheel.window` and `Wheel.agree` handle the cyclic equality case.
  `Tour.back` finds a centre behind the closing chord of a five-vertex
  block. `Wheel.finish` then replaces at most five outer vertices by five
  inner ones, contradicting minimality.
-/

open scoped Classical
open Finset OMA.S_opg_generalised_empty_hexagon_conjecture

namespace Hexagon

abbrev V := EuclideanSpace ℝ (Fin 2)

noncomputable def det (a b c : V) : ℝ :=
  (b 0 - a 0) * (c 1 - a 1) - (b 1 - a 1) * (c 0 - a 0)

theorem rot (a b c : V) : det a b c = det b c a := by unfold det; ring
theorem rev (a b c : V) : det a b c = -det a c b := by unfold det; ring

theorem strictHull {s : Set V} {a b x : V}
    (f : ∀ y ∈ s, 0 < det a b y) (hx : x ∈ convexHull ℝ s) : 0 < det a b x := by
  refine convexHull_min (t := {y | 0 < det a b y}) (fun y hy => f y hy) ?_ hx
  intro u hu v hv r t hr ht h
  change 0 < det a b u at hu
  change 0 < det a b v at hv
  change 0 < det a b (r • u + t • v)
  have e : det a b (r • u + t • v) = r * det a b u + t * det a b v := by
    have : r = 1 - t := by linarith
    subst r
    unfold det
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [e]
  rcases hr.eq_or_lt with he | hp
  · rw [← he, zero_mul, zero_add]
    exact mul_pos (by linarith) hv
  exact add_pos_of_pos_of_nonneg (mul_pos hp hu) (mul_nonneg ht hv.le)

def GP (P : Finset V) := ∀ a b c : P, a ≠ b → b ≠ c → a ≠ c → det a b c ≠ 0

theorem general {P : Finset V}
    (h : ¬ ∃ L ⊆ P, L.card = 3 ∧ Collinear ℝ (L : Set V)) : GP P := by
  rintro ⟨a,ha⟩ ⟨b,hb⟩ ⟨c,hc⟩ hab hbc hac e
  have ab : a ≠ b := fun eq => hab (Subtype.ext eq)
  have bc : b ≠ c := fun eq => hbc (Subtype.ext eq)
  have ac : a ≠ c := fun eq => hac (Subtype.ext eq)
  change det a b c = 0 at e
  unfold det at e
  have ext : ∀ x y : V, x 0 = y 0 → x 1 = y 1 → x = y := by
    intro x y h0 h1
    ext i
    fin_cases i
    · exact h0
    exact h1
  apply h
  refine ⟨{a,b,c}, by intro w hw; simp only [mem_insert, mem_singleton] at hw; rcases hw with rfl|rfl|rfl <;> assumption, by simp [ab,bc,ac], ?_⟩
  rw [collinear_iff_exists_forall_eq_smul_vadd]
  refine ⟨a, b - a, fun x hx => ?_⟩
  simp only [mem_coe, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨1, by simp⟩
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := fun h1 => ab (ext _ _ (by linarith) (by linarith))
    refine ⟨(x 1 - a 1) / (b 1 - a 1), ?_⟩
    apply ext <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
      smul_eq_mul] <;> field_simp <;> linarith
  refine ⟨(x 0 - a 0) / (b 0 - a 0), ?_⟩
  apply ext <;> simp only [vadd_eq_add, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
    smul_eq_mul] <;> field_simp <;> linarith

variable {P : Finset V} {a b c d x y z : P} {A B : Finset P}

def L (a b c : P) := 0 < det a b c

theorem L.r (h : L a b c) : L b c a := by unfold L at *; rwa [← rot]
theorem L.no (h : L a b c) : ¬ L a c b := by
  unfold L at *
  rw [rev] at h
  linarith
theorem L.ne (h : L a b c) : a ≠ b := by
  rintro rfl
  simp [L,det] at h
theorem L.sw (h : L a b c) : ¬ L b a c := h.r.no
theorem L.ac (h : L a b c) : a ≠ c := h.r.r.ne.symm

theorem side [g : Fact (GP P)] (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c) :
    L a b c ∨ L a c b := by
  unfold L
  rw [rev (a : V) c b]
  exact (lt_or_gt_of_ne (g.out a b c ab bc ac)).symm.imp_right neg_pos.mpr

theorem cone (h : L a b c) (i : L a c d) (j : L a b d)
    (u : L a x b) (v : L a x d) : L a x c := by
  unfold L at *
  have e : det a b d * det a x c =
      det a b c * det a x d + det a c d * det a x b := by unfold det; ring
  exact pos_of_mul_pos_right (e.symm ▸ add_pos (mul_pos h v) (mul_pos i u) :
    0 < det a b d * det a x c) j.le

/- Vertices, boundary edges and successive convex layers. -/
def Tip (a : P) (A : Finset P) := ∀ ⦃b⦄, b ∈ A → ∀ ⦃c⦄, c ∈ A →
  ∀ ⦃d⦄, d ∈ A → L a b c → L a c d → L a b d

def Pos (A : Finset P) := ∀ ⦃a⦄, a ∈ A → Tip a A
def Support (A : Finset P) (a b : P) := ∀ ⦃x⦄, x ∈ A → x ≠ a → x ≠ b → L a b x
def Edge (A : Finset P) (a b : P) := a ∈ A ∧ b ∈ A ∧ a ≠ b ∧ Support A a b
noncomputable def rim (A : Finset P) := A.filter (fun a => Tip a A)
noncomputable def core (A : Finset P) := A \ rim A

theorem Tip.sub (h : Tip a A) (s : B ⊆ A) : Tip a B :=
  fun _ hb _ hc _ hd => h (s hb) (s hc) (s hd)

theorem wedge (h : L a x b) (i : L a x c) (j : L a x d)
    (u : L a b c) (v : L a c d) : L a b d := by
  unfold L at *
  have e : det a x c * det a b d =
      det a b c * det a x d + det a c d * det a x b := by unfold det; ring
  exact pos_of_mul_pos_right (e.symm ▸ add_pos (mul_pos u j) (mul_pos v h) :
    0 < det a x c * det a b d) i.le

theorem Support.tip (h : Support A a x) : Tip a A := by
  intro b hb c hc d hd u v
  by_cases hbx : b = x
  · subst b
    exact h hd v.ac.symm (fun e => u.no (e ▸ v : L a c x))
  by_cases hcx : c = x
  · subst c
    exact (u.no (h hb u.ne.symm hbx)).elim
  by_cases hdx : d = x
  · subst d
    exact (v.no (h hc v.ne.symm hcx)).elim
  exact wedge (h hb u.ne.symm hbx) (h hc v.ne.symm hcx) (h hd v.ac.symm hdx) u v

theorem Support.tip' (h : Support A x a) : Tip a A := by
  intro b hb c hc d hd u v
  by_cases hdx : d = x
  · subst d
    exact (h hb (fun e => v.no (e ▸ u : L a x c)) u.ne.symm).r
  by_cases hcx : c = x
  · subst c
    exact (v.no (h hd hdx v.ac.symm).r).elim
  by_cases hbx : b = x
  · subst b
    exact (u.no (h hc hcx u.ac.symm).r).elim
  have i := (h hb hbx u.ne.symm).r
  have j := (h hc hcx v.ne.symm).r
  have k := (h hd hdx v.ac.symm).r
  unfold L at i j k u v ⊢
  have e : det a c x * det a b d =
      det a b c * det a d x + det a c d * det a b x := by unfold det; ring
  exact pos_of_mul_pos_right (e.symm ▸ add_pos (mul_pos u k) (mul_pos v i) :
    0 < det a c x * det a b d) j.le

def pts (A : Finset P) : Set V := Subtype.val '' (A : Set P)
noncomputable def fill (A : Finset P) := univ.filter fun x : P => (x : V) ∈ convexHull ℝ (pts A)

theorem mem_fill : a ∈ fill A ↔ (a : V) ∈ convexHull ℝ (pts A) := by simp [fill]
theorem base (A : Finset P) : A ⊆ fill A :=
  fun a ha => mem_fill.mpr (subset_convexHull ℝ _ ⟨a,ha,rfl⟩)
theorem spanSub (h : B ⊆ fill A) : fill B ⊆ fill A := by
  have hh : pts B ⊆ convexHull ℝ (pts A) := by
    rintro _ ⟨x,hx,rfl⟩
    exact mem_fill.mp (h hx)
  exact fun _ hp => mem_fill.mpr
    (convexHull_min hh (convex_convexHull ℝ _) (mem_fill.mp hp))

theorem hullSide (h : Support A a b) (ha : a ∉ A) {x : P} (hx : x ∈ fill A) :
    x = b ∨ L a b x := by
  let U : Set V := {y | y = b.val ∨ 0 < det a b y}
  have sub : pts A ⊆ U := by
    rintro _ ⟨w,hw,rfl⟩
    by_cases e : w = b
    · exact Or.inl (congrArg Subtype.val e)
    exact Or.inr (h hw (fun e => ha (e ▸ hw)) e)
  have cv : Convex ℝ U := by
    intro u hu v hv r t hr ht eq
    rcases hr.eq_or_lt with rfl | hr
    · simp_all only [zero_add, zero_smul, one_smul]
    rcases ht.eq_or_lt with rfl | ht
    · simp_all only [add_zero, zero_smul, one_smul]
    have e : det a b (r • u + t • v) = r * det a b u + t * det a b v := by
      have : r = 1 - t := by linarith
      subst r
      unfold det
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rcases hu with rfl | hu <;> rcases hv with rfl | hv
    · exact Or.inl (by rw [← add_smul, eq, one_smul])
    · right
      rw [e, show det a b b = 0 by unfold det; ring, mul_zero, zero_add]
      exact mul_pos ht hv
    · right
      rw [e, show det a b b = 0 by unfold det; ring, mul_zero, add_zero]
      exact mul_pos hr hu
    · right
      rw [e]
      exact add_pos (mul_pos hr hu) (mul_pos ht hv)
  exact (convexHull_min sub cv (mem_fill.mp hx) : x.val = b.val ∨ L a b x).imp_left
    Subtype.ext

variable [Fact (GP P)]

theorem Tip.start (h : Tip a A) (ne : (A.erase a).Nonempty) :
    ∃ b ∈ A, b ≠ a ∧ Support A a b := by
  have aux : ∀ B ⊆ A.erase a, B.Nonempty →
      ∃ b ∈ B, ∀ x ∈ B, x ≠ b → L a b x := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | @insert w B hw ih =>
      intro sub _
      have wa := mem_erase.mp (sub (mem_insert_self _ _))
      have s : B ⊆ A.erase a := (subset_insert _ _).trans sub
      rcases B.eq_empty_or_nonempty with rfl | neB
      · exact ⟨w, by simp, by simp⟩
      obtain ⟨b,hb,bx⟩ := ih s neB
      have ba := mem_erase.mp (s hb)
      rcases side wa.1.symm (show w ≠ b from fun e => hw (e ▸ hb)) ba.1.symm with i|i
      · refine ⟨w, mem_insert_self _ _, fun x hx nx => ?_⟩
        have xb := (mem_insert.mp hx).resolve_left nx
        by_cases e : x = b
        · exact e.symm ▸ i
        exact h wa.2 ba.2 (mem_erase.mp (s xb)).2 i (bx x xb e)
      refine ⟨b,mem_insert_of_mem hb, fun x hx nx => ?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact i
      exact bx x hx nx
  obtain ⟨b,hb,hb'⟩ := aux _ Subset.rfl ne
  exact ⟨b,(mem_erase.mp hb).2,(mem_erase.mp hb).1,
    fun x hx nx => hb' x (mem_erase.mpr ⟨nx,hx⟩)⟩

theorem Tip.out (h : Tip a A) (ha : a ∉ A) : a ∉ fill A := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨w,hw⟩
  · simp [fill,pts]
  obtain ⟨b,_,nb,hb⟩ := h.start ⟨w,mem_erase.mpr ⟨fun e => ha (e ▸ hw),hw⟩⟩
  intro hx
  exact ((hullSide hb ha hx).resolve_left nb.symm).ac rfl

theorem Support.extend (hb : Support A a b) (ab : a ≠ b) : Support (fill A) a b := by
  have s : pts A ⊆ {y | 0 ≤ det a b y} := by
    rintro _ ⟨w,hw,rfl⟩
    by_cases e : w = a
    · simp [e,det]
    by_cases f : w = b
    · simp [f,det, mul_comm]
    exact (hb hw e f : 0 < det a b w).le
  have cv : Convex ℝ {y | 0 ≤ det a b y} := by
    intro u hu v hv r t hr ht eq
    change 0 ≤ det a b u at hu
    change 0 ≤ det a b v at hv
    change 0 ≤ det a b (r • u + t • v)
    have e : det a b (r • u + t • v) = r * det a b u + t * det a b v := by
      have : r = 1 - t := by linarith
      subst r
      unfold det
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [e]
    exact add_nonneg (mul_nonneg hr hu) (mul_nonneg ht hv)

  intro w hw wa wb
  have e : 0 ≤ det a b w := convexHull_min s cv (mem_fill.mp hw)
  exact lt_of_le_of_ne e (fun he =>
    (show GP P from Fact.out) a b w ab wb.symm wa.symm he.symm)

theorem Tip.filled (h : Tip a A) : Tip a (fill A) := by
  rcases (A.erase a).eq_empty_or_nonempty with he | hn
  · have s : pts A ⊆ {(a : V)} := by
      rintro _ ⟨w,hw,rfl⟩
      have e : w = a := by
        by_contra n
        simpa [he] using (mem_erase.mpr ⟨n,hw⟩ : w ∈ A.erase a)
      simp [e]
    intro b hb _ _ _ _ u
    have t := convexHull_min s (convex_singleton (𝕜 := ℝ) _) (mem_fill.mp hb)
    exact (u.ne (Subtype.ext (Eq.symm t))).elim
  obtain ⟨b,_,nba,hb⟩ := h.start hn
  exact (hb.extend nba.symm).tip

/- Stabilize the colour of each ordered triple at its first entry.
A final two-colour pigeonhole argument gives a convex polygon. -/
section Ramsey

variable {α : Type} [LinearOrder α]

omit [LinearOrder α] in
private theorem splitColor (n : ℕ) (s : Finset α) (hs : 2 * n ≤ s.card)
    (f : α → Bool) : ∃ t ⊆ s, n ≤ t.card ∧ ∃ c, ∀ x ∈ t, f x = c := by
  have e := card_filter_add_card_filter_not (s := s) (fun x => f x = true)
  by_cases h : n ≤ (s.filter fun x => f x = true).card
  · exact ⟨_,filter_subset _ _,h,true,fun _ hx => (mem_filter.mp hx).2⟩
  exact ⟨s.filter (fun x => ¬ f x = true),filter_subset _ _,by omega,false,
    fun _ hx => Bool.eq_false_iff.mpr (mem_filter.mp hx).2⟩

private def probe : ℕ → ℕ
  | 0 => 0
  | n+1 => 2 * probe n + 1

private theorem pairs (n : ℕ) (s : Finset α) (hs : probe n ≤ s.card)
    (f : α → α → Bool) :
    ∃ t ⊆ s, n ≤ t.card ∧ ∃ g : α → Bool, ∀ x ∈ t, ∀ y ∈ t, x < y → f x y = g x := by
  induction n generalizing s with
  | zero => exact ⟨∅,empty_subset _,by simp,fun _ => true,by simp⟩
  | succ n ih =>
    rw [probe] at hs
    have ne : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' ne
    have ha : a ∈ s := min'_mem _ _
    obtain ⟨b,sb,hb,c,hc⟩ := splitColor (probe n) (s.erase a)
      (by rw [card_erase_of_mem ha]; omega) (f a)
    obtain ⟨t,st,ht,g,hg⟩ := ih b hb
    have lt : ∀ x ∈ t, a < x := fun x hx =>
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp (sb (st hx))).2)
        (mem_erase.mp (sb (st hx))).1.symm
    refine ⟨insert a t,insert_subset ha (st.trans (sb.trans (erase_subset _ _))),
      by rw [card_insert_of_notMem (fun h => (lt a h).false)]; omega,
      fun x => if x = a then c else g x, ?_⟩
    intro x hx y hy xy
    have yt := (mem_insert.mp hy).resolve_left (fun e => by
      rw [e] at xy
      exact (not_lt_of_ge (min'_le s x
        (insert_subset ha (st.trans (sb.trans (erase_subset _ _))) hx))) xy)
    dsimp only
    split
    · next e => subst x; exact hc y (st yt)
    · next e => exact hg _ ((mem_insert.mp hx).resolve_left e) _ yt xy

private def probe3 : ℕ → ℕ
  | 0 => 0
  | n+1 => probe (2 * probe3 n) + 1

private theorem triples (n : ℕ) (s : Finset α) (hs : probe3 n ≤ s.card)
    (f : α → α → α → Bool) :
    ∃ t ⊆ s, n ≤ t.card ∧ ∃ g : α → Bool,
      ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x < y → y < z → f x y z = g x := by
  induction n generalizing s with
  | zero => exact ⟨∅,empty_subset _,by simp,fun _ => true,by simp⟩
  | succ n ih =>
    rw [probe3] at hs
    have ne : s.Nonempty := card_pos.mp (by omega)
    let a := s.min' ne
    have ha : a ∈ s := min'_mem _ _
    obtain ⟨b,sb,hb,k,hk⟩ := pairs (2 * probe3 n) (s.erase a)
      (by rw [card_erase_of_mem ha]; omega) (f a)
    obtain ⟨u,su,hu,c,hc⟩ := splitColor (probe3 n) b hb k
    obtain ⟨t,st,ht,g,hg⟩ := ih u hu
    have st' := st.trans su
    have lt : ∀ x ∈ t, a < x := fun x hx =>
      lt_of_le_of_ne (min'_le _ _ (mem_erase.mp (sb (st' hx))).2)
        (mem_erase.mp (sb (st' hx))).1.symm
    have sub := insert_subset ha (st'.trans (sb.trans (erase_subset _ _)))
    refine ⟨insert a t,sub,by rw [card_insert_of_notMem (fun h => (lt a h).false)]; omega,
      fun x => if x = a then c else g x, ?_⟩
    intro x hx y hy z hz xy yz
    have ay : a < y := lt_of_le_of_lt (min'_le s x (sub hx)) xy
    have yt := (mem_insert.mp hy).resolve_left ay.ne.symm
    have zt := (mem_insert.mp hz).resolve_left (ay.trans yz).ne.symm
    dsimp only
    split
    · next e => subst x; exact (hk y (st' yt) z (st' zt) yz).trans (hc y (st yt))
    · next e => exact hg _ ((mem_insert.mp hx).resolve_left e) _ yt _ zt xy yz

end Ramsey

theorem polygon (k : ℕ) (hs : probe3 (2 * k) ≤ P.card) :
    ∃ A : Finset P, k ≤ A.card ∧ Pos A := by
  let _ : LinearOrder P := LinearOrder.lift' (Fintype.equivFin P) (Fintype.equivFin P).injective
  obtain ⟨s,_,hs',g,hg⟩ := triples (2 * k) (univ : Finset P) (by simpa using hs)
    (fun x y z => decide (L x y z))
  obtain ⟨t,st,ht,c,hc⟩ := splitColor k s hs' g
  have ori : ∀ x ∈ t, ∀ y ∈ t, ∀ z ∈ t, x < y → y < z →
      (if c then L x y z else L x z y) := by
    intro x hx y hy z hz xy yz
    have h := (hg x (st hx) y (st hy) z (st hz) xy yz).trans (hc x hx)
    cases c
    · exact (side xy.ne yz.ne (xy.trans yz).ne).resolve_left (of_decide_eq_false h)
    exact of_decide_eq_true h
  refine ⟨t,ht,fun x hx => ?_⟩
  rcases (t.erase x).eq_empty_or_nonempty with he | ne
  · intro b hb _ _ _ _ u
    have hh : b ∈ t.erase x := mem_erase.mpr ⟨u.ne.symm,hb⟩
    rw [he] at hh
    exact (notMem_empty _ hh).elim
  have aux : ∃ y : P, ∀ z ∈ t, z ≠ x → z ≠ y →
      (if c then L x y z else L x z y) := by
    rcases (t.filter (fun w => x < w)).eq_empty_or_nonempty with he | hn
    · let y := t.min' ⟨x,hx⟩
      have hyt : y ∈ t := min'_mem _ _
      refine ⟨y,fun z hz zx zy => ?_⟩
      have lt : z < x := lt_of_le_of_ne (le_of_not_gt (fun e => by
        have hh : z ∈ t.filter (fun w => x < w) := mem_filter.mpr ⟨hz,e⟩
        rw [he] at hh
        exact notMem_empty _ hh)) zx
      have h := ori y hyt z hz x hx (lt_of_le_of_ne (min'_le _ _ hz) zy.symm) lt
      cases c
      · exact L.r h
      exact L.r (L.r h)
    let y := (t.filter (fun w => x < w)).min' hn
    have my : y ∈ t.filter (fun w => x < w) := min'_mem _ _
    obtain ⟨hy,xy⟩ := mem_filter.mp my
    refine ⟨y,fun z hz zx zy => ?_⟩
    rcases lt_or_gt_of_ne zx with lt|lt
    · have h := ori z hz x hx y hy lt xy
      cases c
      · exact L.r (L.r h)
      exact L.r h
    exact ori x hx y hy z hz xy (lt_of_le_of_ne (min'_le _ _ (mem_filter.mpr ⟨hz,lt⟩)) zy.symm)
  obtain ⟨y,h⟩ := aux
  cases c
  · exact Support.tip' (x := y) (fun z hz zy zx => (L.r (L.r (h z hz zx zy))))
  exact Support.tip (x := y) (fun z hz zx zy => h z hz zx zy)

theorem Tip.miss (h : Tip x A) : x ∉ fill (A.erase x) :=
  (h.sub (erase_subset _ _)).out (notMem_erase _ _)

omit [Fact (GP P)] in
theorem strict (h : ∀ x ∈ A, L a b x) (hx : x ∈ fill A) : L a b x := by
  refine strictHull (s := pts A) ?_ (mem_fill.mp hx)
  rintro _ ⟨w,hw,rfl⟩
  exact h w hw

theorem extract (pos : Pos A) (empty : fill A ⊆ A) (n : 6 ≤ A.card) :
    ∃ S, IsEmptyHexagon P S := by
  obtain ⟨T,sT,ht⟩ := exists_subset_card_eq n
  let S : Finset V := T.image Subtype.val
  have ss : ∀ y ∈ S, y ∈ P := by
    intro y hy
    obtain ⟨w,_,rfl⟩ := mem_image.mp hy
    exact w.property
  refine ⟨S,fun y hy => ss y hy, (card_image_of_injective _ Subtype.val_injective).trans ht,
    ?_, ?_⟩
  · intro y hy h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hy
    apply (pos (sT hw)).miss
    apply mem_fill.mpr
    refine convexHull_mono ?_ h
    intro z hz
    obtain ⟨ne,hz'⟩ := mem_erase.mp hz
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hz'
    exact ⟨v,mem_erase.mpr ⟨fun e => ne (congrArg Subtype.val e),sT hv⟩,rfl⟩
  · intro y hy hn h
    let w : P := ⟨y,hy⟩
    have hm : w ∈ fill T := mem_fill.mpr (by simpa only [S,coe_image,pts] using h)
    have wa := empty (spanSub (sT.trans (base A)) hm)
    apply (pos wa).miss
    refine spanSub (B := T) (Subset.trans ?_ (base _)) hm
    exact fun v hv => mem_erase.mpr ⟨fun e => hn (mem_image.mpr
      ⟨v,hv,congrArg Subtype.val e⟩),sT hv⟩

structure MinimalPoly (A : Finset P) : Prop where
  pos : Pos A
  smaller : ∀ T ⊆ fill A, Pos T → A.card ≤ T.card → A ⊆ T

theorem minimalPoly (k : ℕ) (h : probe3 (2 * k) ≤ P.card) :
    ∃ A : Finset P, A.card = k ∧ MinimalPoly A := by
  obtain ⟨U,hu,pu⟩ := polygon k h
  obtain ⟨T,st,ht⟩ := exists_subset_card_eq hu
  let F := (univ : Finset (Finset P)).filter fun t => t.card = k ∧ Pos t
  have mt : T ∈ F := mem_filter.mpr ⟨mem_univ _,ht,fun _ hx => (pu (st hx)).sub st⟩
  obtain ⟨Q,hq,mq⟩ := exists_min_image F (fun t => (fill t).card) ⟨T,mt⟩
  obtain ⟨eq,pq⟩ := (mem_filter.mp hq).2
  refine ⟨Q,eq,pq,?_⟩
  intro R sr pr nr x hx
  obtain ⟨B,sB,hB⟩ := exists_subset_card_eq (eq ▸ nr : k ≤ R.card)
  have mb : B ∈ F := mem_filter.mpr ⟨mem_univ _,hB,fun _ hy => (pr (sB hy)).sub sB⟩
  have e := eq_of_subset_of_card_le (spanSub (sB.trans sr)) (mq B mb)
  by_contra hn
  have m : x ∈ fill B := e.symm ▸ base Q hx
  exact ((pq hx).filled.sub (sB.trans sr)).out (fun h => hn (sB h)) m

omit [Fact (GP P)] in
theorem rim_sub (A : Finset P) : rim A ⊆ A := filter_subset _ _
omit [Fact (GP P)] in
theorem core_sub (A : Finset P) : core A ⊆ A := sdiff_subset
omit [Fact (GP P)] in
theorem edge_tip (e : Edge A a b) : a ∈ rim A ∧ b ∈ rim A :=
  ⟨mem_filter.mpr ⟨e.1,e.2.2.2.tip⟩,mem_filter.mpr ⟨e.2.1,e.2.2.2.tip'⟩⟩

omit [Fact (GP P)] in
theorem rim_pos (A : Finset P) : Pos (rim A) :=
  fun _ hx => (mem_filter.mp hx).2.sub (rim_sub A)

/- Only points in the current layer and its interior are relevant. -/
def Free (A : Finset P) : Prop :=
  ∀ S ⊆ A, Pos S → (∀ x ∈ A, x ∈ fill S → x ∈ S) → S.card ≤ 5

theorem Free.peel (h : Free A) : Free (core A) := by
  intro S sub pos ex
  apply h S (sub.trans (core_sub _)) pos
  intro w hw he
  by_cases ht : w ∈ rim A
  · have tm := (mem_filter.mp ht).2.sub (sub.trans (core_sub _))
    exact (tm.out (fun hw' => (mem_sdiff.mp (sub hw')).2 ht) he).elim
  exact ex w (mem_sdiff.mpr ⟨hw,ht⟩) he

theorem outerFree (A : Finset P) (h : ¬ ∃ S, IsEmptyHexagon P S) : Free (fill A) := by
  intro S sub pos ex
  by_contra! n
  exact h (extract pos (fun x hx => ex x (spanSub sub hx) hx) n)

theorem Free.cap (h : Free A) (e : Edge (core A) a b)
    {T : Finset P} (s : T ⊆ rim A) (t : ∀ x ∈ T, L a x b) : T.card ≤ 3 := by
  have ar := (mem_sdiff.mp e.1).2
  have br := (mem_sdiff.mp e.2.1).2
  have ab := e.2.2.1
  let S := insert a (insert b T)
  have sub : S ⊆ A := insert_subset (core_sub _ e.1)
    (insert_subset (core_sub _ e.2.1) (s.trans (rim_sub _)))
  have sp : Support S b a := by
    intro x hx xb xa
    exact (t _ ((mem_insert.mp ((mem_insert.mp hx).resolve_left xa)).resolve_left xb)).r.r
  have pos : Pos S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact sp.tip'
    rcases mem_insert.mp hx with rfl | hx
    · exact sp.tip
    exact (mem_filter.mp (s hx)).2.sub sub
  have n := h _ sub pos (by
    intro x hx fx
    by_contra nx
    have nc : x ∈ core A := mem_sdiff.mpr ⟨hx, fun h' =>
      ((mem_filter.mp h').2.sub sub).out nx fx⟩
    have xa : x ≠ a := fun eq => nx (eq.symm ▸ mem_insert_self _ _)
    have xb : x ≠ b := fun eq => nx (by simp [S,eq])
    have rr := e.2.2.2 nc xa xb
    exact rr.sw (sp.extend ab.symm fx xb xa))
  have at' : a ∉ T := fun ha => ar (s ha)
  have bt' : b ∉ T := fun hb => br (s hb)
  simp only [S,card_insert_of_notMem (show a ∉ insert b T by simp [ab,at']),
    card_insert_of_notMem bt'] at n
  omega

omit [Fact (GP P)] in
theorem core_ne (hu : a ∈ core A) (hv : b ∈ rim A) : a ≠ b :=
  fun e => (mem_sdiff.mp hu).2 (e.symm ▸ hv)

omit [Fact (GP P)] in
theorem core_not (hu : a ∈ core A) : ¬Tip a A :=
  fun ht => (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨core_sub _ hu,ht⟩)

theorem nextEdge (hu : a ∈ rim A) (n : 2 ≤ A.card) : ∃ b, Edge A a b := by
  have ne : (A.erase a).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (rim_sub _ hu)]; omega)
  obtain ⟨b,hb,ba,e⟩ := (mem_filter.mp hu).2.start ne
  exact ⟨b,rim_sub _ hu,hb,ba.symm,e⟩

omit [Fact (GP P)] in
theorem Edge.right (e : Edge A a b) (f : Edge A a c) : b = c := by
  by_contra ne
  exact (e.2.2.2 f.2.1 f.2.2.1.symm (Ne.symm ne)).no (f.2.2.2 e.2.1 e.2.2.1.symm ne)

omit [Fact (GP P)] in
theorem Edge.left (e : Edge A b a) (f : Edge A c a) : b = c := by
  by_contra ne
  exact (e.2.2.2 f.1 (Ne.symm ne) f.2.2.1).r.no (f.2.2.2 e.1 ne e.2.2.1).r

omit [Fact (GP P)] in
theorem Edge.inner (e : Edge A a b) (h : c ∈ core A) : L a b c :=
  e.2.2.2 (core_sub _ h) (core_ne h (edge_tip e).1) (core_ne h (edge_tip e).2)

omit [Fact (GP P)] in
theorem large (h : d ∈ core A) : 2 ≤ A.card := by
  by_contra! n
  apply core_not h
  intro b hb c hc z _ hbc
  exact (hbc.r.ne (card_le_one.mp (by omega : A.card ≤ 1) _ hb _ hc)).elim

omit [Fact (GP P)] in
theorem wedge' (i : L a b x) (j : L a c x) (k : L a d x)
    (u : L a b c) (v : L a c d) : L a b d := by
  unfold L at *
  have e : det a c x * det a b d =
      det a b c * det a d x + det a c d * det a b x := by unfold det; ring
  exact pos_of_mul_pos_right (e.symm ▸ add_pos (mul_pos u k) (mul_pos v i) :
    0 < det a c x * det a b d) j.le

theorem Tip.last (h : Tip a A) (ha : a ∉ A) (ne : A.Nonempty) :
    ∃ b ∈ A, ∀ x ∈ A, x ≠ b → L a x b := by
  induction A using Finset.induction_on with
  | empty => simp at ne
  | @insert w A hw ih =>
    rcases A.eq_empty_or_nonempty with rfl | hn
    · exact ⟨w,by simp,by simp⟩
    have s : A ⊆ insert w A := subset_insert _ _
    obtain ⟨b,hb,bx⟩ := ih (h.sub s) (fun hh => ha (s hh)) hn
    have mw := mem_insert_self w A
    rcases side (show a ≠ w from fun e => ha (e.symm ▸ mw))
      (show w ≠ b from fun e => hw (e ▸ hb)) (show a ≠ b from fun e => ha (e.symm ▸ s hb))
      with i|i
    · refine ⟨b,mem_insert_of_mem hb, fun x hx nx => ?_⟩
      rcases mem_insert.mp hx with rfl | hx
      · exact i
      exact bx x hx nx
    refine ⟨w, mw, fun x hx nx => ?_⟩
    have xb := (mem_insert.mp hx).resolve_left nx
    by_cases e : x = b
    · exact e.symm ▸ i
    exact h hx (s hb) mw (bx x xb e) i

theorem bracket (hd : d ∈ core A) (hx : x ∉ A) (tx : Tip x A) :
    ∃ u v, Edge A u v ∧ L d u x ∧ L d x v := by
  obtain ⟨b,hb,hb'⟩ := tx.last hx ⟨d,core_sub _ hd⟩
  have sp : Support A b x := fun y hy yb _ => (hb' y hy yb).r.r
  have br : b ∈ rim A := mem_filter.mpr ⟨hb,sp.tip⟩
  let U := (rim A).filter fun u => L d u x
  have ne : U.Nonempty :=
    ⟨b,mem_filter.mpr ⟨br,(hb' d (core_sub _ hd) (core_ne hd br)).r⟩⟩
  have t : Tip d U := fun _ hy _ hz _ hw => wedge' (mem_filter.mp hy).2
    (mem_filter.mp hz).2 (mem_filter.mp hw).2
  obtain ⟨u,hu,mu⟩ := t.last (fun e => (mem_filter.mp e).2.ne rfl) ne
  obtain ⟨v,ev⟩ := nextEdge (mem_filter.mp hu).1 (large hd)
  refine ⟨u,v,ev,(mem_filter.mp hu).2,?_⟩
  rcases side (show d ≠ x from fun e => hx (e ▸ core_sub _ hd))
    (show x ≠ v from fun e => hx (e.symm ▸ ev.2.1)) (core_ne hd (edge_tip ev).2) with i|i
  · exact i
  exact ((ev.inner hd).r.r.no (mu v (mem_filter.mpr ⟨(edge_tip ev).2,i⟩) ev.2.2.1.symm)).elim

omit [Fact (GP P)] in
theorem Edge.sees (e : Edge A a b) (hd : d ∈ core A) (tx : Tip x A)
    (i : L d a x) (j : L d x b) : L a x b := by
  have h := tx e.2.1 (core_sub _ hd) e.1 j.r i.r.r
  exact h.r.r

theorem visible (hx : x ∉ A) (tx : Tip x A) (n : 2 ≤ A.card) :
    ∃ u v, Edge A u v ∧ L u x v := by
  have hn : A.Nonempty := card_pos.mp (by omega)
  obtain ⟨b,hb,hb'⟩ := tx.last hx hn
  have sp : Support A b x := fun y hy yb _ => (hb' y hy yb).r.r
  obtain ⟨v,e⟩ := nextEdge (mem_filter.mpr ⟨hb,sp.tip⟩) n
  exact ⟨_,_,e,sp e.2.1 e.2.2.1.symm (fun eq => hx (eq ▸ e.2.1))⟩

noncomputable def beyond (A : Finset P) (a b : P) :=
  (rim A).filter fun x => L a x b

theorem Free.count (h : Free A) (n : 2 ≤ (core A).card) :
    (rim A).card ≤ (rim (core A)).card * 3 := by
  have f : ∀ u ∈ rim (core A), ∃ v, Edge (core A) u v :=
    fun _ hu => nextEdge hu n
  have : Nonempty P := by
    obtain ⟨x,_⟩ := card_pos.mp (show 0 < (core A).card by omega)
    exact ⟨x⟩
  choose! v hv using f
  have s : rim A ⊆ (rim (core A)).biUnion (fun u => beyond A u (v u)) := by
    intro x hx
    obtain ⟨u,w,e,vis⟩ := visible (fun hm => core_ne hm hx rfl)
      ((mem_filter.mp hx).2.sub (core_sub _)) n
    have hu := (edge_tip e).1
    exact mem_biUnion.mpr ⟨u,hu,mem_filter.mpr ⟨hx,(e.right (hv u hu)) ▸ vis⟩⟩
  refine (card_le_card s).trans (card_biUnion_le.trans ?_)
  exact sum_le_card_nsmul _ _ 3 (fun u hu =>
    h.cap (hv u hu) (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2))

theorem Free.half (h : Free A) (ha : ∀ x ∈ core A, ¬ L a b x)
    {T : Finset P} (st : T ⊆ rim A) (ht : ∀ x ∈ T, L a b x) : T.card ≤ 5 := by
  have sub := st.trans (rim_sub _)
  apply h _ sub (fun _ hx => (mem_filter.mp (st hx)).2.sub sub)
  intro x hx fx
  by_contra hn
  exact ha x (mem_sdiff.mpr ⟨hx,fun hm =>
    ((mem_filter.mp hm).2.sub sub).out hn fx⟩) (strict ht fx)

theorem Free.deep (h : Free A) (n : 12 < (rim A).card) : 2 ≤ (core A).card := by
  by_contra! n'
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (rim A).card by omega)
  rcases (core A).eq_empty_or_nonempty with he | ⟨b,hb⟩
  · have eq : A ⊆ rim A := sdiff_eq_empty_iff_subset.mp he
    have small := h _ (rim_sub _) (rim_pos _) (fun _ hx _ => eq hx)
    omega
  have uniq : ∀ x ∈ core A, x = b := fun x hx =>
    card_le_one.mp (by omega : (core A).card ≤ 1) _ hx _ hb
  let U := (rim A).filter fun x => L a b x
  let W := (rim A).filter fun x => L b a x
  have nu : U.card ≤ 5 := h.half (a := a) (b := b)
    (fun x hx l => l.r.ne (uniq x hx).symm) (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2)
  have nw : W.card ≤ 5 := h.half (a := b) (b := a)
    (fun x hx l => l.ac (uniq x hx).symm) (filter_subset _ _) (fun _ ht => (mem_filter.mp ht).2)
  have sub : rim A ⊆ insert a (U ∪ W) := by
    intro x hx
    by_cases e : x = a
    · exact mem_insert.mpr (Or.inl e)
    apply mem_insert_of_mem
    rcases side (core_ne hb ha).symm (core_ne hb hx) (Ne.symm e) with i | i
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,i⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx,i.r.r⟩)
  have := card_le_card sub
  have := card_insert_le a (U ∪ W)
  have := card_union_le U W
  omega

theorem MinimalPoly.rim_eq (h : MinimalPoly A) : rim (fill A) = A := by
  apply Subset.antisymm
  · intro x hx
    by_contra hn
    exact ((mem_filter.mp hx).2.sub (base A)).out hn (rim_sub _ hx)
  exact fun _ hx => mem_filter.mpr ⟨base _ hx,(h.pos hx).filled⟩

theorem MinimalPoly.swap (h : MinimalPoly A) {T U : Finset P}
    (ht : T ⊆ core (fill A)) (ne : T.Nonempty) (hu : U ⊆ A)
    (p : Pos (T ∪ (A \ U))) : T.card < U.card := by
  by_contra! n
  have sub := union_subset (ht.trans (core_sub _)) ((show A \ U ⊆ A from sdiff_subset).trans (base A))
  have dis : Disjoint T A := disjoint_left.mpr fun _ hx hm =>
    (mem_sdiff.mp (ht hx)).2 (h.rim_eq.symm ▸ hm)
  have size : A.card ≤ (T ∪ (A \ U)).card := by
    rw [card_union_of_disjoint (dis.mono_right sdiff_subset), card_sdiff_of_subset hu]
    omega
  have inc := h.smaller _ sub p size
  obtain ⟨x,hx⟩ := ne
  exact ((p (mem_union_left _ hx)).sub inc).out (disjoint_left.mp dis hx) (core_sub _ (ht hx))

omit [Fact (GP P)] in
theorem detAvg (a b x u v w : V) :
    det x v w * (det a b u - det a b x) +
    det x w u * (det a b v - det a b x) +
    det x u v * (det a b w - det a b x) = 0 := by
  unfold det
  ring

theorem separate (a b : P) (h : ∀ y ∈ A, det a b x < det a b y) : Tip x A := by
  intro u hu v hv w hw i j
  have uw : u ≠ w := fun e => i.no (e.symm ▸ j)
  refine (side i.ne uw j.ac).resolve_right (fun k => ?_)
  have z := add_pos (add_pos (mul_pos j (sub_pos.mpr (h u hu)))
    (mul_pos k (sub_pos.mpr (h v hv)))) (mul_pos i (sub_pos.mpr (h w hw)))
  rw [detAvg] at z
  exact lt_irrefl _ z

theorem outside (h : Support A a b) (l : L a x b) : Tip x A := by
  apply separate a b
  intro y hy
  have neg : det a b x < 0 := by rw [rev]; exact neg_neg_of_pos l
  by_cases ya : y = a
  · simpa [ya,det] using neg
  by_cases yb : y = b
  · rw [yb,show det a b b = 0 by unfold det; ring]
    exact neg
  exact neg.trans (h hy ya yb)

def Hollow (A B : Finset P) := ∀ ⦃x⦄, x ∈ A → Tip x B

theorem Free.limit (f : Free A) (s : B ⊆ A) (h : Hollow A B) : B.card ≤ 5 :=
  f B s (fun _ hx => h (s hx)) (fun _ hx hf => by_contra fun hn => (h hx).out hn hf)

omit [Fact (GP P)] in
theorem cone' (h : L a b c) (i : L a c d) (j : L a b d)
    (u : L a b x) (v : L a d x) : L a c x := by
  unfold L at *
  have e : det a b d * det a c x =
      det a b c * det a d x + det a c d * det a b x := by unfold det; ring
  exact pos_of_mul_pos_right (e.symm ▸ add_pos (mul_pos h v) (mul_pos i u) :
    0 < det a b d * det a c x) j.le

structure Ear (A : Finset P) (a b z : P) : Prop where
  edge : Edge A a b
  turn : L a z b
  lo : Support A a z
  hi : Support A z b

omit [Fact (GP P)] in
theorem Ear.left (e : Ear A a b z) : Support (insert z A) a z := by
  intro x hx xa xz
  exact e.lo ((mem_insert.mp hx).resolve_left xz) xa xz

omit [Fact (GP P)] in
theorem Ear.right (e : Ear A a b z) : Support (insert z A) z b := by
  intro x hx xz xb
  exact e.hi ((mem_insert.mp hx).resolve_left xz) xz xb

omit [Fact (GP P)] in
theorem Ear.fresh (e : Ear A a b z) : z ∉ A :=
  fun h => e.turn.no (e.edge.2.2.2 h e.turn.ne.symm e.turn.r.ne)

theorem Ear.keep (e : Ear A a b z) (h : Tip x A) (l : L a b x) (xl : L a z x) :
    Tip x (insert z A) := by
  obtain ⟨w,hw,wx,s⟩ := h.start ⟨a,mem_erase.mpr ⟨l.ac,e.edge.1⟩⟩
  apply Support.tip (x := w)
  intro y hy yx yw
  rcases mem_insert.mp hy with rfl | hy
  · by_cases wa : w = a
    · subst w
      exact xl.r.r
    have wb : w ≠ b := by
      rintro rfl
      exact l.r.r.no (s e.edge.1 l.ac l.ne)
    have wz : w ≠ y := yw.symm
    exact (cone' (e.lo hw wa wz).r.r (e.hi hw wz wb).r.r
      (e.edge.2.2.2 hw wa wb).r.r (s e.edge.1 l.ac (Ne.symm wa)).r
        (s e.edge.2.1 l.r.ne wb.symm).r).r.r
  exact s hy yx yw

omit [Fact (GP P)] in
theorem Ear.shrink (e : Ear A a b z) (l : L a x b) (i : L a z x) (j : L z b x) :
    Ear A a b x := by
  have nx : x ∉ A := fun h => l.no (e.edge.2.2.2 h l.ne.symm l.r.ne)
  refine ⟨e.edge,l,?_,?_⟩
  · intro w hw wa _
    by_cases wb : w = b
    · exact wb.symm ▸ l
    exact cone' i l e.turn (e.lo hw wa (fun eq => e.fresh (eq ▸ hw)))
      (e.edge.2.2.2 hw wa wb)
  intro w hw _ wb
  by_cases wa : w = a
  · exact wa.symm ▸ l.r
  exact (cone l.r.r j.r e.turn.r.r (e.edge.2.2.2 hw wa wb).r
    (e.hi hw (fun eq => e.fresh (eq ▸ hw)) wb).r).r.r

theorem Free.extend (f : Free A) (s : B ⊆ A) (h : Hollow A B)
    (ez : Ear B a b z) (hz : z ∈ A) : B.card ≤ 4 := by
  let U := A.filter (Ear B a b)
  obtain ⟨q,hq,mi⟩ := exists_min_image U (fun q => det a q b)
    ⟨z,mem_filter.mpr ⟨hz,ez⟩⟩
  obtain ⟨qa,e⟩ := mem_filter.mp hq
  have hollow : Hollow A (insert q B) := by
    intro x hx
    by_cases xa : x = a
    · exact xa.symm ▸ e.left.tip
    by_cases xb : x = b
    · exact xb.symm ▸ e.right.tip'
    by_cases xq : x = q
    · exact xq.symm ▸ e.right.tip
    rcases side e.turn.ac (Ne.symm xb) (Ne.symm xa) with l|l
    · rcases side e.turn.ne (Ne.symm xq) (Ne.symm xa) with i|i
      · exact e.keep (h hx) l i
      exact outside e.left i
    rcases side e.turn.ne (Ne.symm xq) (Ne.symm xa) with i|i
    · rcases side e.turn.r.ne (Ne.symm xb) (Ne.symm xq) with j|j
      · have n := mi x (mem_filter.mpr ⟨hx,e.shrink l i j⟩)
        have m : det a q b = det a x b + det a q x + det q b x := by unfold det; ring
        change det a q b ≤ det a x b at n
        unfold L at i j
        linarith
      exact outside e.right j
    exact outside e.left i
  have lim := f.limit (insert_subset qa s) hollow
  rw [card_insert_of_notMem e.fresh] at lim
  omega

noncomputable def sector (A : Finset P) (a z b : P) :=
  (rim A).filter fun x => L a x z ∧ L z x b

theorem Free.baseCap (e : Edge (core A) a b) {T : Finset P} (s : T ⊆ rim A)
    (v : ∀ x ∈ T, L a x b) :
    let S := insert a (insert b T)
    S ⊆ A ∧ Hollow A S ∧ Edge S b a ∧ S.card = T.card + 2 := by
  let S := insert a (insert b T)
  have sub : S ⊆ A := insert_subset (core_sub _ e.1)
    (insert_subset (core_sub _ e.2.1) (s.trans (rim_sub _)))
  have sp : Support S b a := by
    intro x hx xb xa
    exact (v _ ((mem_insert.mp ((mem_insert.mp hx).resolve_left xa)).resolve_left xb)).r.r
  refine ⟨sub,?_,⟨by simp,by simp,e.2.2.1.symm,sp⟩,?_⟩
  · intro x hx
    by_cases hr : x ∈ rim A
    · exact (mem_filter.mp hr).2.sub sub
    by_cases xa : x = a
    · exact xa.symm ▸ sp.tip'
    by_cases xb : x = b
    · exact xb.symm ▸ sp.tip
    exact outside sp (e.2.2.2 (mem_sdiff.mpr ⟨hx,hr⟩) xa xb).r
  have at' : a ∉ T := fun ha => core_ne e.1 (s ha) rfl
  have bt' : b ∉ T := fun hb => core_ne e.2.1 (s hb) rfl
  rw [card_insert_of_notMem (show a ∉ insert b T by simp [e.2.2.1,at']),
    card_insert_of_notMem bt']

theorem Free.two (f : Free A) (e : Edge (core A) a b)
    (hz : z ∈ core A) (l : L a b z) : (sector A a z b).card ≤ 2 := by
  let T := sector A a z b
  have sub : T ⊆ rim A := filter_subset _ _
  have vis : ∀ x ∈ T, L a x b := by
    intro x hx
    obtain ⟨i,j⟩ := (mem_filter.mp hx).2
    exact ((mem_filter.mp (sub hx)).2 (core_sub _ e.2.1) (core_sub _ hz)
      (core_sub _ e.1) j.r i.r).r.r
  obtain ⟨s,h,ed,n⟩ := Free.baseCap e sub vis
  have lim := f.extend s h (a := b) (b := a) (z := z) (by
    refine ⟨ed,l.r,?_,?_⟩
    · intro x hx xb _
      rcases mem_insert.mp hx with rfl|hx
      · exact l.r
      exact (mem_filter.mp ((mem_insert.mp hx).resolve_left xb : x ∈ T)).2.2.r.r
    intro x hx _ xa
    rcases mem_insert.mp ((mem_insert.mp hx).resolve_left xa) with rfl|hx
    · exact l.r.r
    exact (mem_filter.mp (hx : x ∈ T)).2.1.r.r) (core_sub _ hz)
  rw [n] at lim
  change T.card ≤ 2
  omega

def Clear (A : Finset P) (a b c : P) :=
  ∀ x ∈ A, L a b x → L b c x → L c a x → False

theorem Ear.attach (_s : B ⊆ A) (h : Hollow A B) (e : Ear B a b z)
    (cl : Clear A a z b) : Hollow A (insert z B) := by
  intro x hx
  by_cases xa : x = a
  · exact xa.symm ▸ e.left.tip
  by_cases xb : x = b
  · exact xb.symm ▸ e.right.tip'
  by_cases xz : x = z
  · exact xz.symm ▸ e.right.tip
  rcases side e.turn.ne (Ne.symm xz) (Ne.symm xa) with i|i
  · rcases side e.turn.r.ne (Ne.symm xb) (Ne.symm xz) with j|j
    · rcases side e.turn.ac (Ne.symm xb) (Ne.symm xa) with k|k
      · exact e.keep (h hx) k i
      exact (cl x hx i j k.r.r).elim
    exact outside e.right j
  exact outside e.left i

theorem Free.pent (e : Edge (core A) a b)
    (hz : z ∈ core A) (l : L a b z) (cl : Clear A a b z)
    {T : Finset P} (sub : T ⊆ sector A a z b) :
    let S := insert z (insert a (insert b T))
    S ⊆ A ∧ Hollow A S ∧ Edge S b z ∧ Edge S z a ∧ S.card = T.card + 3 := by
  have st : T ⊆ rim A := sub.trans (filter_subset _ _)
  have vis : ∀ x ∈ T, L a x b := by
    intro x hx
    obtain ⟨i,j⟩ := (mem_filter.mp (sub hx)).2
    exact ((mem_filter.mp (st hx)).2 (core_sub _ e.2.1) (core_sub _ hz)
      (core_sub _ e.1) j.r i.r).r.r
  obtain ⟨s,h,ed,n⟩ := Free.baseCap e st vis
  have ear : Ear (insert a (insert b T)) b a z := by
    refine ⟨ed,l.r,?_,?_⟩
    · intro x hx xb _
      rcases mem_insert.mp hx with rfl|hx
      · exact l.r
      exact (mem_filter.mp (sub ((mem_insert.mp hx).resolve_left xb))).2.2.r.r
    intro x hx _ xa
    rcases mem_insert.mp ((mem_insert.mp hx).resolve_left xa) with rfl|hx
    · exact l.r.r
    exact (mem_filter.mp (sub hx)).2.1.r.r
  refine ⟨insert_subset (core_sub _ hz) s,
    ear.attach s h (fun x hx i j k => cl x hx k i j),
    ⟨by simp,by simp,l.r.ne,ear.left⟩,⟨by simp,by simp,l.ac.symm,ear.right⟩,?_⟩
  rw [card_insert_of_notMem ear.fresh,n]

theorem Free.stopR (f : Free A) (e : Edge (core A) a b)
    (hc : c ∈ core A) (l : L a b c) (cl : Clear A a b c)
    (hz : z ∈ core A) (m : L a b z) (i : L c b z) (j : L a z c)
    {T : Finset P} (sub : T ⊆ sector A a c b)
    (endR : ∀ x ∈ T, L b z x) : T.card ≤ 1 := by
  obtain ⟨s,h,ed,_,n⟩ := Free.pent e hc l cl sub
  have lim := f.extend s h (a := b) (b := c) (z := z) (by
    refine ⟨ed,i.r,?_,?_⟩
    · intro x hx xb _
      rcases mem_insert.mp hx with rfl|hx
      · exact i.r
      rcases mem_insert.mp hx with rfl|hx
      · exact m.r
      exact endR _ ((mem_insert.mp hx).resolve_left xb)
    intro x hx _ xc
    rcases mem_insert.mp ((mem_insert.mp hx).resolve_left xc) with rfl|hx
    · exact j.r
    rcases mem_insert.mp hx with rfl|hx
    · exact i.r.r
    obtain ⟨p,q⟩ := (mem_filter.mp (sub hx)).2
    exact (cone' p.r.r q l.r.r j.r.r i).r.r) (core_sub _ hz)
  omega

theorem Free.stopL (f : Free A) (e : Edge (core A) a b)
    (hc : c ∈ core A) (l : L a b c) (cl : Clear A a b c)
    (hz : z ∈ core A) (m : L a b z) (i : L z a c) (j : L c z b)
    {T : Finset P} (sub : T ⊆ sector A a c b)
    (endL : ∀ x ∈ T, L z a x) : T.card ≤ 1 := by
  obtain ⟨s,h,_,ed,n⟩ := Free.pent e hc l cl sub
  have lim := f.extend s h (a := c) (b := a) (z := z) (by
    refine ⟨ed,i.r.r,?_,?_⟩
    · intro x hx xc _
      rcases mem_insert.mp ((mem_insert.mp hx).resolve_left xc) with rfl|hx
      · exact i.r.r
      rcases mem_insert.mp hx with rfl|hx
      · exact j
      obtain ⟨p,q⟩ := (mem_filter.mp (sub hx)).2
      exact cone p.r.r q l.r.r i.r.r j
    intro x hx _ xa
    rcases mem_insert.mp hx with rfl|hx
    · exact i
    rcases mem_insert.mp ((mem_insert.mp hx).resolve_left xa) with rfl|hx
    · exact m.r.r
    exact endL _ hx) (core_sub _ hz)
  omega

/- Local accounting along a chain. The indices in [s,t) refer to triangles,
and those in [s,t] to edges of the replacement polygon. -/
noncomputable def bit (p : Prop) : ℕ := if p then 1 else 0

theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  unfold bit
  split_ifs <;> simp_all

theorem steps (s t : ℕ) (h : s ≤ t) (D : ℕ → Prop) :
    (∑ i ∈ Ico s t, bit (D i ∧ D (i+1))) +
    bit (∃ i, s ≤ i ∧ i ≤ t ∧ D i) ≤ ∑ i ∈ Icc s t, bit (D i) := by
  induction t, h using Nat.le_induction with
  | base =>
    simp
    apply bit_mono
    rintro ⟨i,l,r,d⟩
    exact le_antisymm r l ▸ d
  | succ t h ih =>
    have eq : Icc s (t+1) = insert (t+1) (Icc s t) := by
      ext; simp only [mem_insert,mem_Icc]; omega
    have eq' : Ico s (t+1) = insert t (Ico s t) := by
      ext; simp only [mem_insert,mem_Ico]; omega
    rw [eq,eq',sum_insert (by simp),sum_insert (by simp)]
    have ev : (∃ i, s ≤ i ∧ i ≤ t+1 ∧ D i) ↔
        (∃ i, s ≤ i ∧ i ≤ t ∧ D i) ∨ D (t+1) := by
      constructor
      · rintro ⟨i,l,r,di⟩
        rcases Nat.eq_or_lt_of_le r with rfl|lt
        · exact Or.inr di
        exact Or.inl ⟨i,l,by omega,di⟩
      rintro (⟨i,l,r,di⟩|d)
      · exact ⟨i,l,by omega,di⟩
      exact ⟨_,by omega,le_rfl,d⟩
    rw [ev]
    by_cases a : ∃ i, s ≤ i ∧ i ≤ t ∧ D i
    · have le := bit_mono (show D t ∧ D (t+1) → D (t+1) from And.right)
      rw [show bit ((∃ i, s ≤ i ∧ i ≤ t ∧ D i) ∨ D (t+1)) = 1 by simp [bit,a]]
      rw [show bit (∃ i, s ≤ i ∧ i ≤ t ∧ D i) = 1 by simp [bit,a]] at ih
      omega
    have nd : ¬ D t := fun d => a ⟨_,h,le_rfl,d⟩
    rw [or_iff_right a, show bit (D t ∧ D (t+1)) = 0 by simp [bit,nd]]
    omega

/- For a fixed outer point, p and q record visibility of the two sides
of each triangle. D records the visible edges of the proposed replacement.
Each maximal stretch of visible edges costs at least one sector incidence
after subtracting the overlaps. The inequality in steps counts the starts
of these stretches. -/
set_option maxHeartbeats 900000 in
theorem tally (s t : ℕ) (st : s < t) (p q D : ℕ → Prop)
    (l : D s → p s) (r : D t → q (t-1))
    (vertex : ∀ i, s ≤ i → i < t →
      (D i → p i → ¬ q i → D (i+1)) ∧ (D (i+1) → q i → ¬ p i → D i))
    (joint : ∀ i, s < i → i < t →
      (p i ∧ q (i-1) → D i) ∧ (D i → p i ∨ q (i-1))) :
    (∑ i ∈ Ioo s t, bit (p i ∧ q (i-1))) + bit (∃ i, s ≤ i ∧ i ≤ t ∧ D i)
      ≤ ∑ i ∈ Ico s t, bit (p i ∧ q i) := by
  let U i := bit (p i ∧ D i)
  let W i := bit (q (i-1) ∧ D i)
  have a : (∑ i ∈ Ico s t, U i) + (∑ i ∈ Ico s t, W (i+1)) ≤
      (∑ i ∈ Ico s t, bit (p i ∧ q i)) + ∑ i ∈ Ico s t, bit (D i ∧ D (i+1)) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨m,n⟩ := mem_Ico.mp hi
    obtain ⟨x,y⟩ := vertex i m n
    simp only [U,W,Nat.add_sub_cancel,bit]
    split_ifs <;> first | decide | tauto
  have b : (∑ i ∈ Ioo s t, bit (p i ∧ q (i-1))) + (∑ i ∈ Ioo s t, bit (D i))
      ≤ (∑ i ∈ Ioo s t, U i) + ∑ i ∈ Ioo s t, W i := by
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    obtain ⟨m,n⟩ := mem_Ioo.mp hi
    obtain ⟨x,y⟩ := joint i m n
    simp only [U,W,bit]
    split_ifs <;> first | decide | tauto
  have eq : Ico s t = insert s (Ioo s t) := by
    ext; simp only [mem_insert,mem_Ico,mem_Ioo]; omega
  have eq' : Icc s t = insert t (Ico s t) := by
    ext; simp only [mem_insert,mem_Ico,mem_Icc]; omega
  have u : ∑ i ∈ Ico s t, U i = U s + ∑ i ∈ Ioo s t, U i := by
    rw [eq,sum_insert (by simp)]
  have w : ∑ i ∈ Ico s t, W (i+1) = W t + ∑ i ∈ Ioo s t, W i := by
    have hh : Ico (s+1) (t+1) = insert t (Ioo s t) := by
      ext; simp only [mem_insert,mem_Ico,mem_Ioo]; omega
    rw [Finset.sum_Ico_add' W s t 1,hh,sum_insert (by simp)]
  have z := steps s t st.le D
  have val : ∑ i ∈ Icc s t, bit (D i) =
      bit (D t) + (bit (D s) + ∑ i ∈ Ioo s t, bit (D i)) := by
    rw [eq',sum_insert (by simp),eq,sum_insert (by simp)]
  have dl : bit (D s) ≤ U s := bit_mono fun h => ⟨l h,h⟩
  have dr : bit (D t) ≤ W t := bit_mono fun h => ⟨r h,h⟩
  omega

omit [Fact (GP P)] in
theorem surround (i : L x a b) (j : L x b c) (k : L x c d) (l : L x d a)
    (p : L x a y) (q : L x b y) (r : L x c y) (s : L x d y) : False :=
  (wedge' p q r i j).no (wedge' r s p k l)

omit [Fact (GP P)] in
theorem surroundWeak (i : a = b ∨ L x a b) (j : L x b c) (k : c = d ∨ L x c d)
    (l : L x d a) (p : L x a y) (q : L x b y) (r : L x c y) (s : L x d y) : False := by
  rcases i with rfl|i
  · rcases k with rfl|k
    · exact j.no l
    exact l.no (wedge' q r s j k)
  rcases k with rfl|k
  · exact l.no (wedge' p q r i j)
  exact surround i j k l p q r s

omit [Fact (GP P)] in
theorem surroundWeak' (i : a = b ∨ L x a b) (j : L x b c) (k : c = d ∨ L x c d)
    (l : L x d a) (p : L x y a) (q : L x y b) (r : L x y c) (s : L x y d) : False := by
  rcases i with rfl|i
  · rcases k with rfl|k
    · exact j.no l
    exact l.no (wedge q r s j k)
  rcases k with rfl|k
  · exact l.no (wedge p q r i j)
  exact (wedge p q r i j).no (wedge r s p k l)

theorem atCell (i : a = b ∨ L x a b) (j : L x b c) (k : c = d ∨ L x c d)
    (l : L x d a) (xy : x ≠ y) (by' : b = y → a = b) (cy : c = y → d = c) :
    (L x a y → L x b y → ¬L x y c → L x y d) ∧
    (L x y d → L x y c → ¬L x b y → L x a y) := by
  constructor
  · intro u v w
    have yc : y ≠ c := fun e => by
      have dc := cy e.symm
      rw [← dc] at e
      exact l.no (e ▸ u)
    have r := (side xy yc j.ac).resolve_left w
    have yd : y ≠ d := fun e => l.no (e ▸ u)
    exact (side xy yd l.ne).resolve_right (surroundWeak i j k l u v r)
  intro u v w
  have yb : y ≠ b := fun e => by
    have ab := by' e.symm
    rw [← ab] at e
    exact l.no (e ▸ u)
  have r := (side j.ne yb.symm xy).resolve_left w
  have ya : y ≠ a := fun e => l.no (e ▸ u)
  exact (side l.ac ya.symm xy).resolve_right (fun z => surroundWeak' i j k l z r v u)

def lp (u c : ℕ → P) (y : P) (i : ℕ) := L (c i) (u i) y
def rp (u c : ℕ → P) (y : P) (i : ℕ) := L (c i) y (u (i+1))

def predPt (u c : ℕ → P) (s i : ℕ) := if s = i then u i else c (i-1)
def succPt (u c : ℕ → P) (t i : ℕ) := if i+1 = t then u (i+1) else c (i+1)
def down (u c : ℕ → P) (s t : ℕ) (y : P) (i : ℕ) :=
  if i = t then L (c (i-1)) y (u i) else L (c i) (predPt u c s i) y

noncomputable def toll (A : Finset P) (u c : ℕ → P) (i : ℕ) :=
  (rim A).filter fun x => lp u c x i ∧ rp u c x (i-1)

noncomputable def zone (A : Finset P) (u c : ℕ → P) (i : ℕ) :=
  sector A (u i) (c i) (u (i+1))

/- A run uses the edges with indices s through t - 1.
The point c i is chosen to make the triangle on the i-th edge empty. -/
structure Run (A : Finset P) (u c : ℕ → P) (s t : ℕ) : Prop where
  edge : ∀ i, s ≤ i → i < t → Edge (core A) (u i) (u (i+1))
  inner : ∀ i, s ≤ i → i < t → c i ∈ core (core A)
  clear : ∀ i, s ≤ i → i < t → Clear A (u i) (u (i+1)) (c i)
  joint : ∀ i, s < i → i < t → L (c (i-1)) (u i) (c i)
  turn : ∀ i j k, s ≤ i → i < j → j < k → k < t → L (c i) (c j) (c k)
  uniq : ∀ i j, s ≤ i → i < j → j ≤ t → u i ≠ u j
  diff : ∀ i j, s ≤ i → i < j → j < t → c i ≠ c j

variable {u c' : ℕ → P} {s t : ℕ}

omit [Fact (GP P)] in
theorem Run.sub (r : Run A u c' s t) {a b : ℕ} (l : s ≤ a) (h : b ≤ t) :
    Run A u c' a b where
  edge i x y := r.edge i (l.trans x) (y.trans_le h)
  inner i x y := r.inner i (l.trans x) (y.trans_le h)
  clear i x y := r.clear i (l.trans x) (y.trans_le h)
  joint i x y := r.joint i (l.trans_lt x) (y.trans_le h)
  turn i j k x y z w := r.turn i j k (l.trans x) y z (w.trans_le h)
  uniq i j x y z := r.uniq i j (l.trans x) y (z.trans h)
  diff i j x y z := r.diff i j (l.trans x) y (z.trans_le h)

omit [Fact (GP P)] in
theorem downNext (i : ℕ) (l : s ≤ i) (_r : i < t) :
    down u c' s t y (i+1) ↔ L (c' i) y (succPt u c' t i) := by
  unfold down succPt predPt
  by_cases h : i+1 = t
  · simp [h, show t-1 = i by omega]
  simp only [if_neg h, if_neg (show s ≠ i+1 by omega),Nat.add_sub_cancel]
  exact ⟨fun h => h.r,fun h => h.r.r⟩

theorem Run.charge (r : Run A u c' s t) (st : s+1 < t)
    (first : L (u s) (c' s) (c' (s+1))) (last : L (c' (t-2)) (c' (t-1)) (u t))
    (ty : Tip y (core A)) (ny : ∀ i, s ≤ i → i < t → c' i ≠ y)
    (vy : ∀ i, s < i → i < t → u i ≠ y) :
    (∑ i ∈ Ioo s t, bit (lp u c' y i ∧ rp u c' y (i-1))) +
      bit (∃ i, s ≤ i ∧ i ≤ t ∧ down u c' s t y i)
      ≤ ∑ i ∈ Ico s t, bit (lp u c' y i ∧ rp u c' y i) := by
  apply tally _ _ (by omega)
  · simp [down,predPt,lp,show s ≠ t by omega]
  · simp [down,rp,show 1 ≤ t by omega]
  · intro i l h
    have e := r.edge i l h
    have m := (e.inner (r.inner _ l h)).r.r
    have left : predPt u c' s i = u i ∨ L (c' i) (predPt u c' s i) (u i) := by
      unfold predPt
      split
      · exact Or.inl rfl
      exact Or.inr (r.joint i (by omega) h).r.r
    have right : u (i+1) = succPt u c' t i ∨ L (c' i) (u (i+1)) (succPt u c' t i) := by
      unfold succPt
      split
      · exact Or.inl rfl
      simpa using Or.inr (a := u (i+1) = c' (i+1)) (r.joint (i+1) (by omega) (by omega))
    have mid : L (c' i) (succPt u c' t i) (predPt u c' s i) := by
      unfold predPt succPt
      split_ifs with a b
      · omega
      · rw [a,show i = t-1 by omega,show t-1-1=t-2 by omega]
        exact last.r
      · subst i; exact first.r
      exact (r.turn (i-1) i (i+1) (by omega) (by omega) (by omega) (by omega)).r
    rw [downNext i l h]
    have eq : down u c' s t y i ↔ L (c' i) (predPt u c' s i) y :=
      by simp [down,h.ne]
    rw [eq]
    exact atCell left m right mid (ny _ l h)
      (fun eq => by rw [predPt,if_pos (show s = i by
        by_contra he; exact vy _ (by omega) h eq)])
      (fun eq => by rw [succPt,if_pos (show i+1 = t by
        by_contra he; exact vy _ (by omega) (by omega) eq)])
  intro i l h
  have w := r.joint i l h
  have im : c' (i-1) ∈ core A := core_sub _ (r.inner _ (by omega) (by omega))
  have ip : c' i ∈ core A := core_sub _ (r.inner _ l.le h)
  have ui := (r.edge i l.le h).1
  simp only [lp,rp,down,predPt,if_neg h.ne,if_neg l.ne,Nat.sub_add_cancel
    (show 1 ≤ i by omega)]
  constructor
  · rintro ⟨p,q⟩
    exact (ty ip ui im p.r.r q.r).r
  intro d
  rcases side w.r.ne.symm (vy i l h) (ny i l.le h) with p|p
  · exact Or.inl p
  right
  exact (side (ny (i-1) (by omega) (by omega)) (vy i l h).symm w.ne).resolve_right
    (fun q => d.r.r.no (ty im ui ip q.r.r p.r))

noncomputable def loss (A : Finset P) (u c : ℕ → P) (s t : ℕ) :=
  (rim A).filter fun y => ∃ i, s ≤ i ∧ i ≤ t ∧ down u c s t y i

omit [Fact (GP P)] in
theorem card_bit {α : Type} (T : Finset α) (p : α → Prop) [DecidablePred p] :
    (T.filter p).card = ∑ x ∈ T, bit (p x) := by
  have eq := Finset.natCast_card_filter (R := ℕ) p T
  rw [Nat.cast_id] at eq
  refine eq.trans (sum_congr rfl (fun x _ => ?_))
  by_cases h : p x <;> simp [bit,h]

omit [Fact (GP P)] in
theorem zone_eq (A : Finset P) (u c : ℕ → P) (i : ℕ) :
    zone A u c i = (rim A).filter fun x => lp u c x i ∧ rp u c x i := by
  ext x
  rw [zone,sector,mem_filter,mem_filter]
  unfold lp rp
  exact and_congr_right fun _ => and_congr_left fun _ =>
    ⟨fun h => h.r.r,fun h => h.r⟩

theorem Run.total (r : Run A u c' s t) (st : s+1 < t)
    (first : L (u s) (c' s) (c' (s+1))) (last : L (c' (t-2)) (c' (t-1)) (u t)) :
    (∑ i ∈ Ioo s t, (toll A u c' i).card) + (loss A u c' s t).card ≤
    ∑ i ∈ Ico s t, (zone A u c' i).card := by
  simp only [zone_eq,loss,toll,card_bit]
  rw [sum_comm (s := Ioo s t),sum_comm (s := Ico s t),← sum_add_distrib]
  exact sum_le_sum fun y hy => r.charge st first last
    ((mem_filter.mp hy).2.sub (core_sub _))
    (fun i l h => core_ne (core_sub _ (r.inner i l h)) hy)
    (fun i l h => core_ne (r.edge i l.le h).1 hy)

theorem Run.endpoint (r : Run A u c' s t) (st : s+1 < t)
    (first : L (u s) (c' s) (c' (s+1))) (last : L (c' (t-2)) (c' (t-1)) (u t))
    (hy : y ∈ rim (core A)) (vy : ∀ i, s < i → i < t → u i ≠ y) :
    ∀ i, s ≤ i → i ≤ t → ¬down u c' s t y i := by
  have h := r.charge st first last (mem_filter.mp hy).2
    (fun i l h => core_ne (r.inner i l h) hy) vy
  have zero : ∑ i ∈ Ico s t, bit (lp u c' y i ∧ rp u c' y i) = 0 := by
    apply sum_eq_zero
    intro i hi
    obtain ⟨l,v⟩ := mem_Ico.mp hi
    have e := r.edge i l v
    have hc := core_sub _ (r.inner i l v)
    apply if_neg
    rintro ⟨p,q⟩
    have m := ((mem_filter.mp hy).2 e.2.1 hc e.1 (L.r q) (L.r (L.r p))).r.r
    exact m.no (e.2.2.2 (rim_sub _ hy) m.ne.symm m.r.ne)
  intro i l v d
  have one : bit (∃ j, s ≤ j ∧ j ≤ t ∧ down u c' s t y j) = 1 := if_pos ⟨i,l,v,d⟩
  omega

omit [Fact (GP P)] in
theorem Tip.chain (h : Tip x A) (g : ℕ → P) {a b : ℕ}
    (m : ∀ i, a ≤ i → i ≤ b → g i ∈ A)
    (e : ∀ i, a ≤ i → i < b → L x (g i) (g (i+1))) (l : a < b) :
    L x (g a) (g b) := by
  induction b, l using Nat.le_induction with
  | base => exact e _ le_rfl (by omega)
  | succ b _ ih =>
    exact h (m _ le_rfl (by omega)) (m b (by omega) (by omega))
      (m _ (by omega) le_rfl) (ih (fun i _ _ => m i (by omega) (by omega))
        (fun i _ _ => e i (by omega) (by omega))) (e _ (by omega) (by omega))

set_option maxHeartbeats 700000 in
theorem Run.retained (r : Run A u c' s t) (st : s+1 < t)
    (first : L (u s) (c' s) (c' (s+1))) (last : L (c' (t-2)) (c' (t-1)) (u t)) :
    let X := insert (u s) (insert (u t) ((Ico s t).image c'))
    let Y := rim A \ loss A u c' s t
    Pos (X ∪ Y) := by
  let C := (Ico s t).image c'
  let Y := rim A \ loss A u c' s t
  let W := insert (u s) (insert (u t) Y)
  let X := insert (u s) (insert (u t) C)
  have hs := (edge_tip (r.edge s le_rfl (by omega))).1
  have ht : u t ∈ rim (core A) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ t by omega)] using
      (edge_tip (r.edge (t-1) (by omega) (by omega))).2
  have cm : ∀ i, s ≤ i → i < t → c' i ∈ core A :=
    fun i l h => core_sub _ (r.inner i l h)
  have ws : ∀ x ∈ W, Tip x (core A) ∧ (∀ i, s ≤ i → i < t → c' i ≠ x) ∧
      ∀ i, s ≤ i → i ≤ t → ¬down u c' s t x i := by
    intro x hx
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_filter.mp hs).2,fun i l h => core_ne (r.inner i l h) hs,
        r.endpoint st first last hs (fun i l h => (r.uniq _ _ le_rfl l h.le).symm)⟩
    rcases mem_insert.mp hx with rfl|hx
    · exact ⟨(mem_filter.mp ht).2,fun i l h => core_ne (r.inner i l h) ht,
        r.endpoint st first last ht (fun i l h => r.uniq _ _ l.le h le_rfl)⟩
    obtain ⟨hr,hn⟩ := mem_sdiff.mp hx
    exact ⟨(mem_filter.mp hr).2.sub (core_sub _),fun i l h => core_ne (cm i l h) hr,
      fun i l h d => hn (mem_filter.mpr ⟨hr,i,l,h,d⟩)⟩
  have line : ∀ i, s ≤ i → i+1 < t → ∀ x ∈ W, L x (c' i) (c' (i+1)) := by
    intro i l h x hx
    obtain ⟨_,nx,nd⟩ := ws x hx
    exact (side (nx i l (by omega)).symm (r.diff i (i+1) l (by omega) h)
      (nx _ (by omega) h).symm).resolve_right
      (fun z => nd _ (by omega) h.le ((downNext i l (by omega)).mpr
        (by rw [succPt,if_neg h.ne]; exact z.r.r)))
  have allx : ∀ x ∈ W, ∀ i j, s ≤ i → i < j → j < t → L x (c' i) (c' j) := by
    intro x hx i j l lt h
    exact (ws x hx).1.chain c' (fun k _ _ => cm k (by omega) (by omega))
      (fun k _ _ => line k (by omega) (by omega) x hx) lt
  have lsup : Support (X ∪ Y) (u s) (c' s) := by
    intro x hx nx nz
    have h : x ∈ W ∨ x ∈ C := by
      simp only [W,X,mem_insert,mem_union] at hx ⊢
      tauto
    rcases h with hw | hC
    · exact (side (core_ne (r.inner s le_rfl (by omega)) hs).symm
        nz.symm nx.symm).resolve_right (fun z => (ws x hw).2.2 s le_rfl (by omega)
          (by simp [down,show s ≠ t by omega,predPt,z.r.r]))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    obtain ⟨l,h⟩ := mem_Ico.mp hi
    exact allx _ (mem_insert_self _ _) _ _ le_rfl (lt_of_le_of_ne l
      (fun e => nz (congrArg c' e.symm))) h
  have rsup : Support (X ∪ Y) (c' (t-1)) (u t) := by
    intro x hx nz nx
    have h : x ∈ W ∨ x ∈ C := by
      simp only [W,X,mem_insert,mem_union] at hx ⊢
      tauto
    rcases h with hw | hC
    · exact (side (core_ne (r.inner (t-1) (by omega) (by omega)) ht)
        nx.symm nz.symm).resolve_right (fun z => (ws x hw).2.2 t (by omega) le_rfl
          (by simp [down,z]))
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hC
    obtain ⟨l,h⟩ := mem_Ico.mp hi
    have n : i ≠ t-1 := fun e => nz (congrArg c' e)
    exact (allx _ (mem_insert_of_mem (mem_insert_self _ _)) i (t-1) l
      (by omega) (by omega)).r.r
  change Pos (X ∪ Y)
  intro x hx
  rcases mem_union.mp hx with hx|hx
  · rcases mem_insert.mp hx with rfl|hx
    · exact lsup.tip
    rcases mem_insert.mp hx with rfl|hx
    · exact rsup.tip'
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨l,h⟩ := mem_Ico.mp hi
    by_cases hi : i = t-1
    · subst i; exact rsup.tip
    apply Support.tip (x := c' (i+1))
    intro y hy yn ym
    change y ∈ X ∪ Y at hy
    have yy : y ∈ W ∨ y ∈ C := by
      simp only [W,X,mem_insert,mem_union] at hy ⊢
      tauto
    rcases yy with hw|hc
    · exact (line i l (by omega) _ hw).r
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
    obtain ⟨jl,jh⟩ := mem_Ico.mp hj
    have a : j ≠ i := fun e => yn (congrArg c' e)
    have b : j ≠ i+1 := fun e => ym (congrArg c' e)
    rcases lt_or_gt_of_ne a with m | m
    · exact (r.turn _ _ _ jl m (by omega) (by omega)).r
    exact r.turn _ _ _ l (by omega) (by omega) jh
  have sub : X ⊆ core A := insert_subset (rim_sub _ hs) (insert_subset (rim_sub _ ht)
    (image_subset_iff.mpr fun i hi => cm i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2))
  exact (mem_filter.mp (mem_sdiff.mp hx).1).2.sub (union_subset
    (sub.trans (core_sub _)) (sdiff_subset.trans (rim_sub _)))

omit [Fact (GP P)] in
theorem Run.pack (r : Run A u c' s t) (st : s < t) :
    let X := insert (u s) (insert (u t) ((Ico s t).image c'))
    X ⊆ core A ∧ X.card = t - s + 2 := by
  have hs := (edge_tip (r.edge s le_rfl st)).1
  have ht : u t ∈ rim (core A) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ t by omega)] using
      (edge_tip (r.edge (t-1) (by omega) (by omega))).2
  have sub : (Ico s t).image c' ⊆ core (core A) :=
    image_subset_iff.mpr fun i hi => r.inner i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  have ne := r.uniq s t le_rfl st le_rfl
  have a : u s ∉ (Ico s t).image c' := fun h => core_ne (sub h) hs rfl
  have b : u t ∉ (Ico s t).image c' := fun h => core_ne (sub h) ht rfl
  have inj : Set.InjOn c' (Ico s t : Finset ℕ) := by
    intro i hi j hj eq
    obtain ⟨li,hi'⟩ := mem_Ico.mp hi
    obtain ⟨lj,hj'⟩ := mem_Ico.mp hj
    exact le_antisymm (le_of_not_gt fun m => r.diff j i lj m hi' eq.symm)
      (le_of_not_gt fun m => r.diff i j li m hj' eq)
  refine ⟨insert_subset (rim_sub _ hs) (insert_subset (rim_sub _ ht)
    (sub.trans (core_sub _))),?_⟩
  rw [card_insert_of_notMem (by simp [ne,a]),card_insert_of_notMem b,
    card_image_of_injOn inj,Nat.card_Ico]

omit [Fact (GP P)] in
theorem sumL (s t : ℕ) (st : s < t) (f : ℕ → ℕ) :
    ∑ i ∈ Ico s t, f i = f s + ∑ i ∈ Ico (s+1) t, f i := by
  rw [show Ico s t = insert s (Ico (s+1) t) by ext; simp; omega,sum_insert (by simp)]

omit [Fact (GP P)] in
theorem sumR (s t : ℕ) (st : s < t) (f : ℕ → ℕ) :
    ∑ i ∈ Ico s t, f i = f (t-1) + ∑ i ∈ Ico s (t-1), f i := by
  rw [show Ico s t = insert (t-1) (Ico s (t-1)) by ext; simp; omega,sum_insert (by simp)]

/- Remove one end of the run. If either end contributes at most one
new incidence, induction suffices. Otherwise Free.stopL and Free.stopR
force both turns required to insert the entire inner chain. Its length
then contradicts minimality by Run.total and Run.retained. -/
set_option maxHeartbeats 520000 in
theorem Run.cost (r : Run (fill A) u c' s t) (st : s < t) (h : MinimalPoly A)
    (f : Free (fill A)) :
    ∑ i ∈ Ico s t, (zone (fill A) u c' i).card ≤
      (∑ i ∈ Ioo s t, (toll (fill A) u c' i).card) + (t-s) + 1 := by
  let Z := zone (fill A) u c'
  let Vt := toll (fill A) u c'
  let F i := (Z i).card
  let G i := (Vt i).card
  change ∑ i ∈ Ico s t, F i ≤ (∑ i ∈ Ioo s t, G i) + (t-s) + 1
  suffices aux : ∀ n i j, s ≤ i → j ≤ t → i < j → j-i = n →
      ∑ k ∈ Ico i j, F k ≤ (∑ k ∈ Ioo i j, G k) + (j-i) + 1 from
    aux _ s t le_rfl le_rfl st rfl
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro i j li hj ij len
    have ri := r.sub li hj
    have two : F i ≤ 2 := f.two (ri.edge i le_rfl ij) (core_sub _ (ri.inner i le_rfl ij))
      ((ri.edge i le_rfl ij).inner (ri.inner i le_rfl ij))
    by_cases a : i+1 = j
    · subst j
      simp [show Ioo i (i+1) = ∅ by ext; simp]
      exact two
    have m : i+1 < j := by omega
    have hi := ih (i+1) j (by omega) hj m (by omega)
    have hj' := ih i (j-1) li (by omega) (by omega) (by omega)
    have ge : ∑ k ∈ Ioo i j, G k = G (i+1) + ∑ k ∈ Ioo (i+1) j, G k := by
      rw [show Ioo i j = insert (i+1) (Ioo (i+1) j) by ext; simp; omega,sum_insert (by simp)]
    have ge' : ∑ k ∈ Ioo i j, G k = G (j-1) + ∑ k ∈ Ioo i (j-1), G k := by
      rw [show Ioo i j = insert (j-1) (Ioo i (j-1)) by ext; simp; omega,sum_insert (by simp)]
    have fe := sumL i j ij F
    have fe' := sumR i j ij F
    by_contra! big
    have lft : G (i+1) + 1 < F i := by omega
    have rgt : G (j-1) + 1 < F (j-1) := by omega
    have first : L (u i) (c' i) (c' (i+1)) := by
      have e := ri.edge i le_rfl ij
      have b := ri.inner i le_rfl ij
      have c := ri.inner (i+1) (by omega) m
      refine (side (e.inner b).ac (ri.diff i (i+1) le_rfl (by omega) m)
        (e.inner c).ac).resolve_right fun z => ?_
      have g : (Z i \ Vt (i+1)).card ≤ 1 := by
        apply f.stopR e (core_sub _ b) (e.inner b) (ri.clear _ le_rfl ij)
          (core_sub _ c) (e.inner c) (by simpa using ri.joint (i+1) (by omega) m)
          z sdiff_subset
        intro x hx
        obtain ⟨hx,hv⟩ := mem_sdiff.mp hx
        obtain ⟨hr,_,q⟩ := mem_filter.mp (show x ∈ sector _ _ _ _ from hx)
        exact (side (e.inner c).r.ne (core_ne (core_sub _ c) hr)
          (core_ne e.2.1 hr)).resolve_right (fun p => hv (mem_filter.mpr
            ⟨hr,p.r.r,by simpa [rp] using q⟩))
      have w := le_card_sdiff (Vt (i+1)) (Z i)
      change (Vt (i+1)).card + 1 < (Z i).card at lft
      omega
    have last : L (c' (j-2)) (c' (j-1)) (u j) := by
      have e : Edge (core (fill A)) (u (j-1)) (u j) := by
        simpa [Nat.sub_add_cancel (show 1 ≤ j by omega)] using
          ri.edge (j-1) (by omega) (by omega)
      have b := ri.inner (j-1) (by omega) (by omega)
      have c := ri.inner (j-2) (by omega) (by omega)
      have eq : u (j-1+1) = u j := by rw [Nat.sub_add_cancel (by omega)]
      have cl := ri.clear (j-1) (by omega) (by omega)
      rw [eq] at cl
      refine L.r (L.r ((side (e.inner b).r.ne.symm (e.inner c).r.ne
        (ri.diff (j-2) (j-1) (by omega) (by omega) (by omega)).symm).resolve_right ?_))
      intro z
      have g : (Z (j-1) \ Vt (j-1)).card ≤ 1 := by
        refine f.stopL e (core_sub _ b) (e.inner b) cl (core_sub _ c) (e.inner c)
          (ri.joint (j-1) (by omega) (by omega)) z ?_ ?_
        · have sub : Z (j-1) \ Vt (j-1) ⊆ Z (j-1) := sdiff_subset
          simpa only [Z,zone,eq] using sub
        intro x hx
        obtain ⟨hx,hv⟩ := mem_sdiff.mp hx
        obtain ⟨hr,p,_⟩ := mem_filter.mp (show x ∈ sector _ _ _ _ from hx)
        exact (side (e.inner c).ac.symm (core_ne e.1 hr)
          (core_ne (core_sub _ c) hr)).resolve_right
            (fun q => hv (mem_filter.mpr ⟨hr,p.r.r,by
              simpa only [rp,show j-1-1=j-2 by omega,show j-2+1=j-1 by omega] using q⟩))
      have w := le_card_sdiff (Vt (j-1)) (Z (j-1))
      change (Vt (j-1)).card + 1 < (Z (j-1)).card at rgt
      omega
    obtain ⟨sub,sz⟩ := ri.pack ij
    have pos := ri.retained m first last
    dsimp only at pos
    rw [h.rim_eq] at pos
    have lim := h.swap sub ⟨u i,by simp⟩
      ((filter_subset _ _).trans h.rim_eq.subset) pos
    change _ < (loss (fill A) u c' i j).card at lim
    have tot := ri.total m first last
    change (∑ k ∈ Ioo i j, G k) + (loss (fill A) u c' i j).card ≤ ∑ k ∈ Ico i j, F k at tot
    omega

/- Radial order about a point strictly inside a layer. -/
def Cyc (d a b c : P) :=
  (L d a b ∧ L d b c) ∨ (L d b c ∧ L d c a) ∨ (L d c a ∧ L d a b)

section Order
omit [Fact (GP P)]

theorem Cyc.r (h : Cyc d a b c) : Cyc d b c a := by unfold Cyc at *; tauto

theorem Cyc.ne (h : Cyc d a b c) : a ≠ b := by
  rintro rfl
  rcases h with ⟨i,_⟩ | ⟨i,j⟩ | ⟨_,i⟩
  · exact i.r.ne rfl
  · exact i.no j
  exact i.r.ne rfl

theorem Cyc.base (h : Cyc d a b c) : d ≠ a := by
  rcases h with ⟨i,_⟩ | ⟨_,i⟩ | ⟨_,i⟩
  · exact i.ne
  · exact i.ac
  exact i.ne

theorem Cyc.no (h : Cyc d a b c) : ¬Cyc d a c b := by
  have i : L d a b → ¬L d b a := L.no
  have j : L d b c → ¬L d c b := L.no
  have k : L d c a → ¬L d a c := L.no
  unfold Cyc at *
  tauto

theorem Cyc.short (h : Cyc d a b c) (i : L d a c) : L d a b ∧ L d b c :=
  h.resolve_right (fun j => i.no (j.elim And.right And.left))

theorem Cyc.left (h : Cyc d a b c) (ha : Tip a A) (hb : Tip b A) (hc : Tip c A)
    (ma : a ∈ A) (mb : b ∈ A) (mc : c ∈ A) (md : d ∈ A) : L a b c := by
  rcases h with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · exact (hb mc md ma j.r i.r.r).r.r
  · exact (hc ma md mb j.r i.r.r).r
  exact ha mb md mc j.r i.r.r
end Order

theorem Cyc.total (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (da : d ≠ a) (db : d ≠ b) (dc : d ≠ c) : Cyc d a b c ∨ Cyc d a c b := by
  have i := side da ab db
  have j := side db bc dc
  have k := side da ac dc
  unfold Cyc
  tauto

theorem Cyc.trans (h : Cyc d a b c) (i : Cyc d a c x) : Cyc d a b x := by
  rcases side i.base i.ne i.r.base with m|m
  · obtain ⟨ab,bc⟩ := h.short m
    rcases side i.base i.r.r.ne.symm i.r.r.base with n|n
    · exact Or.inl ⟨ab,wedge ab m n bc (i.short n).2⟩
    exact Or.inr (Or.inr ⟨n,ab⟩)
  obtain ⟨cx,xa⟩ := i.r.short m
  rcases side h.base h.ne h.r.base with n|n
  · exact Or.inr (Or.inr ⟨xa,n⟩)
  exact Or.inr (Or.inl ⟨wedge' n m xa (h.r.short n).1 cx,xa⟩)

theorem cyclic (h : L a b c) (ha : a ∈ rim A) (hb : b ∈ rim A)
    (hc : c ∈ rim A) (hd : d ∈ core A) : Cyc d a b c := by
  refine (Cyc.total h.ne h.r.ne h.ac (core_ne hd ha)
    (core_ne hd hb) (core_ne hd hc)).resolve_right fun e => ?_
  exact h.no (e.left (mem_filter.mp ha).2 (mem_filter.mp hc).2 (mem_filter.mp hb).2
    (rim_sub _ ha) (rim_sub _ hc) (rim_sub _ hb) (core_sub _ hd))

omit [Fact (GP P)] in
theorem betweenTip (h : Tip b A) (ha : a ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (l : L d a b) (r : L d b c) : L a b c :=
  (h hc hd ha r.r l.r.r).r.r

def Fan (d a b x : P) := L d a x ∧ L d x b

omit [Fact (GP P)] in
theorem Fan.cyc (h : Fan d a b x) : Cyc d a x b := Or.inl h

omit [Fact (GP P)] in
theorem Fan.sub (h : Fan d a b x) (l : L d a b) (i : L a b y)
    (j : L b x y) (k : L x a y) (m : L a b x) : Fan d a b y := by
  have h1 : L a x d := h.1.r
  have h2 : L b d x := h.2.r.r
  exact ⟨(cone' i k.r m l.r h1).r.r, (cone j i.r m.r h2 l.r.r).r⟩

theorem prevEdge (hu : a ∈ rim A) (n : 2 ≤ A.card) : ∃ b, Edge A b a := by
  have ne : (A.erase a).Nonempty := card_pos.mp (by
    rw [card_erase_of_mem (rim_sub _ hu)]; omega)
  obtain ⟨b,hb,e⟩ := ((mem_filter.mp hu).2.sub (erase_subset _ _)).last (notMem_erase _ _) ne
  exact ⟨b,(mem_erase.mp hb).2,rim_sub _ hu,(mem_erase.mp hb).1,
    fun x hx xb xa => (e x (mem_erase.mpr ⟨xa,hx⟩) xb).r.r⟩

omit [Fact (GP P)] in
theorem inside (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hx : x ∈ A)
    (i : L a b x) (j : L b c x) (k : L c a x) : x ∈ core A :=
  mem_sdiff.mpr ⟨hx,fun h => k.r.r.no ((mem_filter.mp h).2 ha hb hc i.r.r j.r.r)⟩

theorem clearChoice (e : Edge (core A) a b) (hd : d ∈ core (core (core A)))
    (non : ∃ x ∈ rim (core (core A)), Fan d a b x) :
    ∃ c ∈ rim (core (core A)), Fan d a b c ∧ Clear A a b c := by
  let C := core (core A)
  have hd' := core_sub _ hd
  have hd'' := core_sub _ hd'
  have ld := (e.inner hd').r.r
  let T := (rim C).filter (Fan d a b)
  obtain ⟨y,hy,h⟩ := non
  obtain ⟨c,hc,mc⟩ := exists_min_image T (fun z => det a b z) ⟨y,mem_filter.mpr ⟨hy,h⟩⟩
  obtain ⟨rc,fc⟩ := mem_filter.mp hc
  have cc := rim_sub _ rc
  have lc := e.inner cc
  refine ⟨c,rc,fc,?_⟩
  have no : ∀ p ∈ rim C, L c a p → L c p b → False := by
    intro p hp u v
    have lp := e.inner (rim_sub _ hp)
    have mn : det a b c ≤ det a b p :=
      mc p (mem_filter.mpr ⟨hp,fc.sub ld lp v.r.r u lc⟩)
    have eq : det a b c = det a b p + det c a p + det c p b := by unfold det; ring
    unfold L at u v
    linarith
  intro x hx i j k
  have xx := inside e.1 e.2.1 (core_sub _ cc)
    (inside (core_sub _ e.1) (core_sub _ e.2.1) (core_sub _ (core_sub _ cc)) hx i j k) i j k
  have xd : x ≠ d := fun eq => fc.1.r.r.no (eq ▸ k)
  rcases side k.ac xd (core_ne hd rc).symm with z|z
  · obtain ⟨p,f⟩ := nextEdge rc (large hd)
    have hp := (edge_tip f).2
    by_cases xp : x = p
    · subst p; exact no x hp k j.r
    have px := f.2.2.2 xx k.ac.symm xp
    have pd := f.inner hd
    have ap := (side lc.ac.symm (core_ne (rim_sub _ hp) (edge_tip e).1).symm
      f.2.2.1).resolve_right (fun pa => fc.1.r.r.no (wedge pa px pd k z))
    exact no p hp ap (cone' ap px k lc.r.r j.r)
  obtain ⟨p,f⟩ := prevEdge rc (large hd)
  have hp := (edge_tip f).1
  by_cases xp : x = p
  · subst p; exact no x hp k j.r
  have xp' := (f.2.2.2 xx xp k.ac.symm).r
  have dp := (f.inner hd).r
  have pb := (side f.2.2.1.symm (core_ne (rim_sub _ hp) (edge_tip e).2)
    lc.r.ne.symm).resolve_right (fun bp => fc.2.r.no (wedge' dp xp' bp z j.r))
  exact no p hp (cone xp' pb j.r k lc.r.r) pb

omit [Fact (GP P)] in
theorem Fan.sector (h : Fan d a b y) (fc : Fan d a b c) (ld : L a b d)
    (lc : L a b c) (ly : L a y b) : L a y c ∧ L c y b :=
  ⟨cone lc fc.1.r ld ly h.1.r, (cone' fc.2.r.r lc.r ld.r h.2.r.r ly.r.r).r⟩

theorem Fan.clearL (e : Edge (core A) a b) (f : Fan d a b c) (mc : c ∈ core (core A))
    (cl : Clear A a b c) (mx : x ∈ core (core A)) (s : L d x c) :
    ¬ L c a x := by
  intro k
  have p := s.r.r
  have j := e.inner mc
  have v : L c x b := by
    by_contra hn
    have nx := (side j.r.ne.symm (core_ne mx (edge_tip e).2).symm s.r.ne.symm).resolve_right hn
    exact f.1.r.r.no (wedge' k nx p j.r.r f.2.r)
  exact cl x (core_sub _ (core_sub _ mx)) (e.inner mx) v.r.r k

theorem Fan.clearR (e : Edge (core A) a b) (f : Fan d a b c) (mc : c ∈ core (core A))
    (cl : Clear A a b c) (mx : x ∈ core (core A)) (s : L d c x) :
    ¬ L c x b := by
  intro k
  have p := s.r
  have j := e.inner mc
  have v : L c a x := by
    refine (side j.ac.symm (core_ne mx (edge_tip e).1).symm p.ne).resolve_right fun nx => ?_
    exact f.1.r.r.no (wedge nx k p j.r.r f.2.r)
  exact cl x (core_sub _ (core_sub _ mx)) (e.inner mx) k.r.r v

omit [Fact (GP P)] in
theorem Clear.bridge (e : Edge (core A) a b) (_l : L a y b) (my : y ∈ rim A) :
    Clear A a y b := by
  intro x hx i j k
  have xx := inside (core_sub _ e.1) (rim_sub _ my) (core_sub _ e.2.1) hx i j k
  exact k.sw (e.2.2.2 xx i.ac.symm j.r.ne.symm)

theorem Free.gap (fr : Free A) (e : Edge (core A) a b) (hd : d ∈ core (core (core A)))
    (g : Edge (core (core A)) x z)
    (pa : Fan d x z a) (pb : Fan d x z b)
    (hy : y ∈ rim A) (_fy : Fan d a b y) (ly : L a y b)
    (py : Fan d x z y) (p : L a y x) (q : L y b z) : False := by
  have ld := g.inner hd
  have xa := g.sees hd (edge_tip e |>.1 |> mem_filter.mp |>.2 |>.sub (core_sub _)) pa.1 pa.2
  have xb := g.sees hd (edge_tip e |>.2 |> mem_filter.mp |>.2 |>.sub (core_sub _)) pb.1 pb.2
  have xy := g.sees hd (((mem_filter.mp hy).2.sub (core_sub _)).sub (core_sub _)) py.1 py.2
  let T : Finset P := {a,b}
  have sub : T ⊆ rim (core A) := by
    intro w hw
    simp only [T,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact (edge_tip e).1
    exact (edge_tip e).2
  obtain ⟨s,h,ed,n⟩ := Free.baseCap g sub (by
    intro w hw
    simp only [T,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact xa
    exact xb)
  let S := insert x (insert z T)
  have s' := s.trans (core_sub A)
  have hh : Hollow A S := by
    intro w hw
    by_cases t : w ∈ rim A
    · exact (mem_filter.mp t).2.sub s'
    exact h (mem_sdiff.mpr ⟨hw,t⟩)
  have ear : Ear S a b y := by
    refine ⟨⟨by simp [S,T],by simp [S,T],e.2.2.1,
      fun _ hw => e.2.2.2 (s hw)⟩,ly,?_,?_⟩
    · intro w hw wa _
      simp only [S,T,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl
      · exact p
      · exact cone (e.inner g.2.1) xa.r (e.inner g.1) ly p
      · contradiction
      exact ly
    intro w hw _ wb
    simp only [S,T,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact (cone' xb.r (e.inner g.1).r (e.inner g.2.1).r q.r ly.r.r).r.r
    · exact q
    · exact ly.r
    contradiction
  have hall := ear.attach s' hh (Clear.bridge e ly hy)
  have zxy : Edge (insert y S) z x :=
    ⟨mem_insert_of_mem ed.1,mem_insert_of_mem ed.2.1,ed.2.2.1,by
      intro w hw wz wx
      rcases mem_insert.mp hw with rfl | hw
      · exact xy.r.r
      exact ed.2.2.2 hw wz wx⟩
  have md := core_sub _ (core_sub _ (core_sub _ hd))
  have k := fr.extend (insert_subset (rim_sub _ hy) s') hall (z := d) (by
    refine ⟨zxy,ld.r,?_,?_⟩
    · intro w hw wz _
      simp only [T,mem_insert,mem_singleton] at hw
      rcases hw with rfl|rfl|rfl|rfl|rfl
      · exact py.2.r.r
      · exact ld.r
      · contradiction
      · exact pa.2.r.r
      exact pb.2.r.r
    intro w hw _ wx
    simp only [T,mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl|rfl|rfl
    · exact py.1
    · contradiction
    · exact ld.r.r
    · exact pa.1
    exact pb.1) md
  rw [card_insert_of_notMem ear.fresh,n] at k
  simp [T,e.2.2.1] at k

noncomputable def ringB (A : Finset P) := rim (core A)
noncomputable def ringC (A : Finset P) := rim (core (core A))

structure Tour (X : Finset P) (u : ℕ → P) (n : ℕ) : Prop where
  edge : ∀ i, Edge X (u i) (u (i+1))
  count : (rim X).card = n

section Tours
variable {X : Finset P} {n : ℕ}

theorem tour (nX : 2 ≤ X.card) (hn : 0 < (rim X).card) :
    ∃ u, Tour X u (rim X).card := by
  obtain ⟨x,hx⟩ := card_pos.mp hn
  have : Nonempty P := ⟨x⟩
  choose! f hf using (fun a ha => nextEdge (A := X) (a := a) ha nX)
  let u (i : ℕ) := f^[i] x
  have su : ∀ i, u (i+1) = f (u i) := fun i => Function.iterate_succ_apply' _ _ _
  have mm : ∀ i, u i ∈ rim X := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih => rw [su]; exact (edge_tip (hf _ ih)).2
  exact ⟨u,fun i => by rw [su]; exact hf _ (mm i),rfl⟩

omit [Fact (GP P)]
theorem Tour.mem (h : Tour X u n) (i : ℕ) : u i ∈ rim X := (edge_tip (h.edge i)).1

theorem Tour.cover (h : Tour X u n) (s : ℕ) : (Ico s (s+n)).image u = rim X := by
  have sub : (Ico s (s+n)).image u ⊆ rim X := image_subset_iff.mpr fun i _ => h.mem i
  apply Subset.antisymm sub
  intro a ha
  by_contra hn
  have diff : ∀ i, s ≤ i → i < s+n → a ≠ u i :=
    fun i l r e => hn (mem_image.mpr ⟨i,mem_Ico.mpr ⟨l,r⟩,e.symm⟩)
  have inj : Set.InjOn u (Ico s (s+n) : Finset ℕ) := by
    have ne : ∀ i j, s ≤ i → i < j → j < s+n → u i ≠ u j := by
      intro i j l m r
      refine L.ne (L.r ((mem_filter.mp ha).2.chain u (fun k _ _ => (h.edge k).1)
        (fun k _ _ => ((h.edge k).2.2.2 (rim_sub _ ha)
          (diff k (by omega) (by omega)) (diff (k+1) (by omega) (by omega))).r.r) m))
    intro i hi j hj eq
    obtain ⟨il,ir⟩ := mem_Ico.mp hi
    obtain ⟨jl,jr⟩ := mem_Ico.mp hj
    exact le_antisymm (le_of_not_gt fun m => ne j i jl m ir eq.symm)
      (le_of_not_gt fun m => ne i j il m jr eq)
  exact hn ((eq_of_subset_of_card_le sub (by
    rw [card_image_of_injOn inj,Nat.card_Ico,h.count]; omega)).symm ▸ ha)

theorem Tour.uniq (h : Tour X u n) (i j : ℕ) (ij : i < j) (l : j < i+n) :
    u i ≠ u j := by
  have eq := h.cover i
  have inj : Set.InjOn u (Ico i (i+n) : Finset ℕ) :=
    card_image_iff.mp (by rw [eq,h.count,Nat.card_Ico]; omega)
  exact fun e => ij.ne (inj (mem_Ico.mpr ⟨le_rfl,by omega⟩)
    (mem_Ico.mpr ⟨ij.le,l⟩) e)

theorem Tour.period (h : Tour X u n) (s : ℕ) : u (s+n) = u s := by
  have m := h.mem (s+n)
  rw [← h.cover s] at m
  obtain ⟨i,hi,eq⟩ := mem_image.mp m
  obtain ⟨l,r⟩ := mem_Ico.mp hi
  rcases l.eq_or_lt with rfl|lt
  · exact eq.symm
  exact (h.uniq _ _ r (by omega) eq).elim

theorem Tour.turn (h : Tour X u n) (i j k : ℕ) (ij : i < j) (jk : j < k)
    (ki : k < i+n) : L (u i) (u j) (u k) :=
  (mem_filter.mp (h.mem i)).2.chain u (fun v _ _ => (h.edge v).1)
    (fun v _ _ => ((h.edge v).2.2.2 (h.edge i).1 (h.uniq i v (by omega) (by omega))
      (h.uniq i (v+1) (by omega) (by omega))).r.r) jk

end Tours

section Radial
variable {X : Finset P} {n : ℕ} {i j k : ℕ}

theorem Tour.arc (h : Tour X u n) (hd : d ∈ core X)
    (f : Fan d (u i) (u (i+1)) x) (ij : i < j) (ji : j < i+n) :
    Cyc d (u i) x (u j) := by
  rcases (show i+1 ≤ j from ij).eq_or_lt with rfl | lt
  · exact f.cyc
  exact f.cyc.trans (cyclic (h.turn i (i+1) j (by omega) lt ji) (h.mem _) (h.mem _)
    (h.mem _) hd)

theorem Tour.pair (h : Tour X u n) (hd : d ∈ core X)
    (f : Fan d (u i) (u (i+1)) x) (g : Fan d (u j) (u (j+1)) y)
    (ij : i < j) (ji : j < i+n) : Cyc d x (u j) y ∧ Cyc d (u i) x y := by
  have l := h.arc hd f ij ji
  have m := h.arc hd g ji (show i+n < j+n by omega)
  rw [h.period] at m
  exact ⟨(m.trans l.r.r).r.r,l.trans m.r.r⟩

theorem Tour.triple (h : Tour X u n) (hd : d ∈ core X)
    (f : Fan d (u i) (u (i+1)) x) (g : Fan d (u j) (u (j+1)) y)
    (p : Fan d (u k) (u (k+1)) z) (ij : i < j) (jk : j < k) (ki : k < i+n) :
    Cyc d x y z := by
  have l := (h.pair hd f g ij (by omega)).2
  have m := h.arc hd g jk (by omega)
  have b := h.arc hd p ki (show i+n < k+n by omega)
  rw [h.period] at b
  have w := cyclic (h.turn i j k ij jk ki) (h.mem _) (h.mem _) (h.mem _) hd
  have yku : Cyc d (u i) y (u k) := (w.r.r.trans m.r.r).r
  have uz : Cyc d (u i) y z := yku.trans b.r.r
  exact (uz.r.trans l.r.r).r.r

end Radial

def active (A : Finset P) (c : ℕ → P) (i : ℕ) := c i ∈ ringC A
noncomputable def boxes (A : Finset P) (u c : ℕ → P) (i : ℕ) :=
  if active A c i then zone A u c i else ∅
noncomputable def links (A : Finset P) (u c : ℕ → P) (i : ℕ) :=
  if active A c (i-1) ∧ active A c i then toll A u c i else ∅

/- The second layer is traversed periodically by u. A triangle with
apex d on its i-th edge is active when it contains a third-layer vertex. -/
structure Wheel (A : Finset P) (d : P) (u c : ℕ → P) (n : ℕ) : Prop where
  h : Tour (core A) u n
  deep : d ∈ core (core (core A))
  size : 10 ≤ n
  period : ∀ i, c (i+n) = c i
  hit : ∀ i x, x ∈ ringC A → Fan d (u i) (u (i+1)) x → active A c i
  fan : ∀ i, active A c i → Fan d (u i) (u (i+1)) (c i)
  clear : ∀ i, active A c i → Clear A (u i) (u (i+1)) (c i)

variable {n : ℕ}

theorem wheel (h : Tour (core A) u n) (hd : d ∈ core (core (core A))) (sz : 10 ≤ n) :
    ∃ c, Wheel A d u c n := by
  have pick : ∀ i : ℕ, ∃ x,
      (∀ y ∈ ringC A, Fan d (u i) (u (i+1)) y → x ∈ ringC A) ∧
      (x ∈ ringC A → Fan d (u i) (u (i+1)) x ∧ Clear A (u i) (u (i+1)) x) := by
    intro i
    by_cases e : ∃ y ∈ ringC A, Fan d (u i) (u (i+1)) y
    · obtain ⟨x,hx,f,c⟩ := clearChoice (h.edge i) hd e
      exact ⟨x,fun _ _ _ => hx, fun _ => ⟨f,c⟩⟩
    exact ⟨d,fun y hy m => (e ⟨y,hy,m⟩).elim, fun hx => (core_ne hd hx rfl).elim⟩
  choose v hv using pick
  have eq : ∀ i, u (i % n) = u i := by
    intro i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases l : i < n
      · rw [Nat.mod_eq_of_lt l]
      rw [Nat.mod_eq_sub_mod (by omega),ih _ (by omega)]
      exact (h.period (i-n)).symm.trans (by rw [Nat.sub_add_cancel (by omega)])
  have get : ∀ i, (∀ y ∈ ringC A, Fan d (u i) (u (i+1)) y → v (i%n) ∈ ringC A) ∧
      (v (i%n) ∈ ringC A → Fan d (u i) (u (i+1)) (v (i%n)) ∧
        Clear A (u i) (u (i+1)) (v (i%n))) := by
    intro i
    have f := hv (i%n)
    have nd := (h.edge (i%n))
    rw [eq] at f nd
    rwa [nd.right (h.edge i)] at f
  exact ⟨fun i => v (i%n),h,hd,sz,fun i => by simp,fun i => (get i).1,
    fun i hi => ((get i).2 hi).1,fun i hi => ((get i).2 hi).2⟩

theorem Wheel.run (w : Wheel A d u c' n) (lt : t < s+n)
    (m : ∀ i, s ≤ i → i < t → active A c' i) : Run A u c' s t := by
  have hd := core_sub _ w.deep
  refine ⟨fun i _ _ => w.h.edge i,fun i l r => rim_sub _ (m i l r),
    fun i l r => w.clear i (m i l r),?_,?_,
    fun i j _ ij _ => w.h.uniq i j ij (by omega),?_⟩
  · intro i l r
    have p := m (i-1) (by omega) (by omega)
    have q := m i l.le r
    have f := w.fan _ p
    rw [Nat.sub_add_cancel (by omega)] at f
    exact betweenTip (mem_filter.mp (w.h.mem i)).2 (core_sub _ (rim_sub _ p))
      (core_sub _ (rim_sub _ q)) (core_sub _ hd) f.2 (w.fan _ q).1
  · intro i j k l a b r
    have p := m i l (by omega)
    have q := m j (by omega) (by omega)
    have z := m k (by omega) r
    exact (w.h.triple hd (w.fan _ p) (w.fan _ q) (w.fan _ z) a b (by omega)).left
      (mem_filter.mp p).2 (mem_filter.mp q).2 (mem_filter.mp z).2
      (rim_sub _ p) (rim_sub _ q) (rim_sub _ z) hd
  intro i j l a b
  exact (w.h.pair hd (w.fan i (m _ l (by omega))) (w.fan j (m _ (by omega) b))
    a (by omega)).2.r.ne

section Pay
variable {i : ℕ}
omit [Fact (GP P)] in
theorem Wheel.apart (w : Wheel A d u c' n) (hy : y ∈ rim A) : d ≠ y :=
  core_ne (core_sub _ (core_sub _ w.deep)) hy

theorem Wheel.toLeft (w : Wheel A d u c' n) (a : active A c' i) (hy : y ∈ rim A)
    (l : L d (u (i+1)) y) (r : rp u c' y i) : y ∈ boxes A u c' i := by
  rw [boxes,if_pos a,zone_eq]
  refine mem_filter.mpr ⟨hy,?_,r⟩
  have e := w.h.edge i
  have h := e.inner (rim_sub _ a)
  have f := w.fan _ a
  have m := (mem_filter.mp hy).2 (core_sub _ (core_sub _ (core_sub _ w.deep)))
    (core_sub _ e.2.1) (core_sub _ (core_sub _ (rim_sub _ a))) l.r.r (L.r r)
  exact (side h.ac.symm (core_ne e.1 hy) (L.ne r)).resolve_right
    (fun k => f.1.r.r.no (wedge k r m.r.r h.r.r f.2.r))

theorem Wheel.toRight (w : Wheel A d u c' n) (a : active A c' i) (hy : y ∈ rim A)
    (l : L d y (u i)) (r : lp u c' y i) : y ∈ boxes A u c' i := by
  rw [boxes,if_pos a,zone_eq]
  refine mem_filter.mpr ⟨hy,r,?_⟩
  have e := w.h.edge i
  have h := e.inner (rim_sub _ a)
  have f := w.fan _ a
  have m := (mem_filter.mp hy).2 (core_sub _ (core_sub _ (rim_sub _ a)))
    (core_sub _ e.1) (core_sub _ (core_sub _ (core_sub _ w.deep))) (L.r (L.r r)) l.r
  exact (side (L.ac r) (core_ne e.2.1 hy).symm h.r.ne.symm).resolve_right
    (fun k => f.1.r.r.no (wedge' r k m.r h.r.r f.2.r))

/- Charge a shared incidence to one of its two triangles according to
the side of the ray from d. Paid identifies the incidences that remain. -/
def Paid (A : Finset P) (d : P) (u c : ℕ → P) (i : ℕ) (y : P) :=
  y ∈ boxes A u c i ∧
    ¬(y ∈ links A u c i ∧ L d y (u i)) ∧
    ¬(y ∈ links A u c (i+1) ∧ L d (u (i+1)) y)

omit [Fact (GP P)] in
theorem getLink (h : y ∈ links A u c' i) :
    active A c' (i-1) ∧ active A c' i ∧ y ∈ rim A ∧ lp u c' y i ∧ rp u c' y (i-1) := by
  unfold links at h
  split at h
  · next z => exact ⟨z.1,z.2,mem_filter.mp h⟩
  simp at h

omit [Fact (GP P)] in
theorem Wheel.exclusive (w : Wheel A d u c' n) (hy : y ∈ rim A) : y ∈ boxes A u c' i → L d y (u i) → ¬L d (u (i+1)) y := by
    intro hz l k
    have e := w.h.edge i
    rw [boxes] at hz
    split at hz
    · next a =>
      rw [zone_eq] at hz
      obtain ⟨_,p,q⟩ := mem_filter.mp hz
      have t := (mem_filter.mp hy).2
      have m := t (core_sub _ e.2.1) (core_sub _ (core_sub _ (rim_sub _ a)))
        (core_sub _ e.1) (L.r q) (L.r (L.r p))
      exact m.no (t (core_sub _ e.1) (core_sub _ (core_sub _ (core_sub _ w.deep)))
        (core_sub _ e.2.1) l.r k.r.r)
    simp at hz

theorem Wheel.unit (w : Wheel A d u c' n) (hy : y ∈ rim A) (_pi : 0 < i) :
    bit (y ∈ links A u c' i ∧ L d y (u i)) +
    bit (y ∈ links A u c' (i+1) ∧ L d (u (i+1)) y) +
    bit (Paid A d u c' i y) ≤ bit (y ∈ boxes A u c' i) := by
  have left : y ∈ links A u c' i ∧ L d y (u i) → y ∈ boxes A u c' i := by
    rintro ⟨h,k⟩
    obtain ⟨_,a,_,p,_⟩ := getLink h
    exact w.toRight a hy k p
  have right : y ∈ links A u c' (i+1) ∧ L d (u (i+1)) y → y ∈ boxes A u c' i := by
    rintro ⟨h,k⟩
    obtain ⟨a,_,_,_,p⟩ := getLink h
    simp only [Nat.add_sub_cancel] at a p
    exact w.toLeft a hy k p
  have both := w.exclusive (i := i) hy
  by_cases h : y ∈ links A u c' i ∧ L d y (u i)
  · have ne : ¬ (y ∈ links A u c' (i+1) ∧ L d (u (i+1)) y) := fun z =>
      both (left h) h.2 z.2
    have np : ¬ Paid A d u c' i y := fun z => z.2.1 h
    simp only [bit,if_pos h,if_neg ne,if_pos (left h),if_neg np,add_zero,le_refl]
  by_cases k : y ∈ links A u c' (i+1) ∧ L d (u (i+1)) y
  · simp [bit,Paid,h,k,right k]
  by_cases b : y ∈ boxes A u c' i <;> simp [bit,Paid,h,k,b]
end Pay

section Gaps

theorem Free.atMostTwo (g : Free A) (e : Edge (core (core A)) x z)
    (hd : d ∈ core (core (core A))) (ha : a ∈ ringB A) (hb : b ∈ ringB A)
    (hc : c ∈ ringB A) (ab : a ≠ b) (bc : b ≠ c) (ac : a ≠ c)
    (p : Fan d x z a) (q : Fan d x z b) (r : Fan d x z c) : False := by
  let T := sector (core A) x d z
  have inT : ∀ w ∈ ringB A, Fan d x z w → w ∈ T :=
    fun w h f => mem_filter.mpr ⟨h,f.1.r,f.2⟩
  have sub : ({a,b,c} : Finset P) ⊆ T := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl|rfl
    · exact inT _ ha p
    · exact inT _ hb q
    exact inT _ hc r
  have s := (card_le_card sub).trans (g.peel.two e (core_sub _ hd) (e.inner hd))
  simp [ab,bc,ac] at s

omit [Fact (GP P)] in
theorem noFan (e : Edge A x z) (hd : d ∈ core A) (ha : a ∈ rim A)
    (f : Fan d x z a) : False :=
  (e.sees hd (mem_filter.mp ha).2 f.1 f.2).no
    (e.2.2.2 (rim_sub _ ha) f.1.r.ne.symm f.2.r.ne)

set_option maxHeartbeats 640000 in
theorem Wheel.gap (w : Wheel A d u c' n) (fr : Free A) (hy : y ∈ rim A)
    (i : ℕ) (fy : Fan d (u (i+1)) (u (i+2)) y)
    (off : ¬active A c' (i+1)) :
    Paid A d u c' i y ∨ Paid A d u c' (i+2) y := by
  let a := u (i+1)
  let b := u (i+2)
  have hd := core_sub _ w.deep
  have tx := (mem_filter.mp hy).2
  obtain ⟨x,z,e,l,r⟩ := bracket w.deep
    (show y ∉ core (core A) from fun h => core_ne (core_sub _ h) hy rfl)
    ((tx.sub (core_sub _)).sub (core_sub _))
  have xC := (edge_tip e).1
  have zC := (edge_tip e).2
  have ma : a ∈ ringB A := w.h.mem _
  have mb : b ∈ ringB A := w.h.mem _
  have ab : Edge (core A) a b := w.h.edge _
  have ly := ab.sees hd (tx.sub (core_sub _)) fy.1 fy.2
  have xz := (e.inner w.deep).r.r
  have la : L d x a := (side xz.ne (core_ne e.1 ma) fy.1.ne).resolve_right
    (fun ax => off (w.hit _ _ xC ⟨ax,cone' ax l fy.1 (ab.inner hd).r.r fy.2⟩))
  have rb : L d b z := (side fy.2.ac (core_ne e.2.1 mb).symm xz.ac).resolve_right
    (fun zb => off (w.hit _ _ zC ⟨cone r zb fy.2 fy.1 (ab.inner hd).r.r,zb⟩))
  have pa : Fan d x z a := ⟨la,cone' la fy.1 l xz r⟩
  have pb : Fan d x z b := ⟨cone fy.2 rb r l xz,rb⟩
  have xa := core_ne e.1 ma
  have zb := core_ne e.2.1 mb
  have ym := core_ne (core_sub _ e.1) hy
  have yn := core_ne (core_sub _ e.2.1) hy
  have sz := w.size
  rcases side ly.ne ym.symm xa.symm with p|p
  · rcases side ly.r.ne zb.symm yn.symm with q|q
    · exact (fr.gap ab w.deep e pa pb hy fy ly ⟨l,r⟩ p q).elim
    right
    have nxt := w.h.edge (i+2)
    have nd := (nxt.inner hd).r.r
    have nz : L d z (u (i+3)) := by
      refine (side xz.ac (core_ne e.2.1 (w.h.mem _)) nd.ac).resolve_right fun j => ?_
      exact fr.atMostTwo e w.deep ma mb (w.h.mem (i+3)) ab.2.2.1 nxt.2.2.1
        (w.h.uniq _ _ (by omega) (by omega)) pa pb ⟨cone nd j rb pb.1 xz,j⟩
    have act := w.hit (i+2) _ zC ⟨rb,nz⟩
    have f := w.fan _ act
    have mc := rim_sub _ act
    have hq : L b y z := q.r.r
    have ok : L b y (c' (i+2)) := by
      by_cases eq : z = c' (i+2)
      · rw [← eq]; exact hq
      have cz : L d z (c' (i+2)) := (side xz.ac eq f.1.ac).resolve_right
        (fun m => noFan e w.deep act ⟨cone f.1 m rb pb.1 xz,m⟩)
      have pos : L b (c' (i+2)) z :=
        (side (core_ne mc mb).symm (Ne.symm eq) zb.symm).resolve_right
          (fun k => Fan.clearL nxt f mc (w.clear _ act) e.2.1 cz k.r.r)
      exact (side ly.r.ne.symm (core_ne (core_sub _ mc) hy).symm
        (core_ne mc mb).symm).resolve_right
          (fun k => fy.2.r.r.no (wedge k pos f.1.r hq rb.r))
    refine ⟨w.toRight act hy fy.2 ok.r.r,?_,fun z' => w.exclusive hy (w.toRight act hy fy.2 ok.r.r) fy.2 z'.2⟩
    rintro ⟨k,_⟩
    exact off (getLink k).1
  left
  have prv := w.h.edge i
  have nd := (prv.inner hd).r.r
  have nx : L d (u i) x := by
    refine (side nd.ne (core_ne e.1 (w.h.mem _)).symm xz.ne).resolve_right fun j => ?_
    exact fr.atMostTwo e w.deep (w.h.mem i) ma mb prv.2.2.1 ab.2.2.1
      (w.h.uniq _ _ (by omega) (by omega)) ⟨j,cone' j nd la xz pa.2⟩ pa pb
  have act := w.hit i _ xC ⟨nx,la⟩
  have f := w.fan _ act
  have mc := rim_sub _ act
  have ok : L a (c' i) y := by
    by_cases eq : c' i = x
    · rw [eq]; exact p
    have cx : L d (c' i) x := (side f.2.ne eq xz.ne).resolve_right
      (fun m => noFan e w.deep act ⟨m,cone' m f.2 la xz pa.2⟩)
    have pos : L a x (c' i) :=
      (side xa.symm (Ne.symm eq) (core_ne mc ma).symm).resolve_right
        (fun k => Fan.clearR prv f mc (w.clear _ act) e.1 cx k.r)
    exact (side (core_ne mc ma).symm (core_ne (core_sub _ mc) hy) ly.ne).resolve_right
      (fun k => fy.1.r.no (wedge' f.2.r.r pos k la.r.r p))
  refine ⟨w.toLeft act hy fy.1 ok.r,?_,fun k => off (getLink k.1).2.1⟩
  rintro ⟨k,m⟩
  exact w.exclusive hy (w.toLeft act hy fy.1 ok.r) m fy.1
end Gaps

section Sums
omit [Fact (GP P)] in
theorem shiftSum (f : ℕ → ℕ) (n a b : ℕ) (h : 0 < n)
    (per : ∀ i, 0 < i → f (i+n) = f i) (na : 0 < a) (nb : 0 < b) :
    ∑ i ∈ Ico a (a+n), f i = ∑ i ∈ Ico b (b+n), f i := by
  have fixed : ∀ k, 1 ≤ k → ∑ i ∈ Ico k (k+n), f i = ∑ i ∈ Ico 1 (1+n), f i := by
    intro k hk
    induction k,hk using Nat.le_induction with
    | base => rfl
    | succ k l ih =>
      have m := sumL k (k+1+n) (by omega) f
      have v := sumR k (k+1+n) (by omega) f
      rw [show k+1+n-1=k+n by omega,per k l] at v
      exact (Nat.add_left_cancel (m.symm.trans v)).trans ih
  exact (fixed a na).trans (fixed b nb).symm

omit [Fact (GP P)] in
theorem Wheel.repeatBox (w : Wheel A d u c' n) (i : ℕ) :
    boxes A u c' (i+n) = boxes A u c' i := by
  unfold boxes active zone
  rw [show i+n+1=i+1+n by omega,w.period,w.h.period,w.h.period]

omit [Fact (GP P)] in
theorem Wheel.repeatLink (w : Wheel A d u c' n) (i : ℕ) (pi : 0 < i) :
    links A u c' (i+n) = links A u c' i := by
  simp only [links,active,toll,lp,rp,show i+n-1=i-1+n by omega,show i-1+n+1=i+n by omega,
    Nat.sub_add_cancel pi,w.period,w.h.period]

theorem Wheel.pay (w : Wheel A d u c' n) (fr : Free A) (hy : y ∈ rim A) :
    ∃ i, 0 < i ∧ Paid A d u c' i y := by
  obtain ⟨a,b,e,l,r⟩ := bracket (core_sub _ w.deep)
    (fun h => core_ne h hy rfl) ((mem_filter.mp hy).2.sub (core_sub _))
  have m := (edge_tip e).1
  rw [← w.h.cover 2] at m
  obtain ⟨i,hi,rfl⟩ := mem_image.mp m
  obtain ⟨lo,_⟩ := mem_Ico.mp hi
  have eq := e.right (w.h.edge i)
  subst b
  by_cases act : active A c' i
  · have v := e.sees (core_sub _ w.deep) ((mem_filter.mp hy).2.sub (core_sub _)) l r
    refine ⟨i,by omega,?_,fun h => l.no h.2,fun h => r.no h.2⟩
    rw [boxes,if_pos act]
    exact mem_filter.mpr ⟨hy,Fan.sector ⟨l,r⟩ (w.fan i act)
      (e.inner (core_sub _ w.deep)) (e.inner (rim_sub _ act)) v⟩
  cases i with
  | zero => omega
  | succ i =>
    rcases w.gap fr hy i ⟨l,r⟩ act with m|m
    · exact ⟨i,by omega,m⟩
    exact ⟨i+2,by omega,m⟩

theorem Wheel.money (w : Wheel A d u c' n) (fr : Free A) (hy : y ∈ rim A)
    (a : ℕ) (pa : 0 < a) :
    (∑ i ∈ Ico a (a+n), bit (y ∈ links A u c' i)) + 1 ≤
      ∑ i ∈ Ico a (a+n), bit (y ∈ boxes A u c' i) := by
  obtain ⟨b,pb,pay⟩ := w.pay fr hy
  have pn : 0 < n := lt_of_lt_of_le (by decide) w.size
  rw [shiftSum _ n a b pn (fun i h => by rw [w.repeatLink i h]) pa pb,
      shiftSum (fun i => bit (y ∈ boxes A u c' i)) n a b pn
        (fun i _ => by rw [w.repeatBox i]) pa pb]
  let T := Ico b (b+n)
  let U i := bit (y ∈ links A u c' i ∧ L d y (u i))
  let W i := bit (y ∈ links A u c' i ∧ L d (u i) y)
  have one : 1 ≤ ∑ i ∈ T, bit (Paid A d u c' i y) := by
    have h := single_le_sum (f := fun i => bit (Paid A d u c' i y))
      (fun i _ => Nat.zero_le _) (show b ∈ T from mem_Ico.mpr ⟨le_rfl,by omega⟩)
    exact le_trans (by simp [bit,pay]) h
  have eq : ∑ i ∈ T, bit (y ∈ links A u c' i) =
      (∑ i ∈ T, U i) + ∑ i ∈ T, W (i+1) := by
    have e : ∑ i ∈ T, W (i+1) = ∑ i ∈ T, W i := by
      unfold T
      rw [Finset.sum_Ico_add' W b (b+n) 1,show b+n+1=b+1+n by omega]
      exact shiftSum W n _ _ pn (fun i h => by unfold W; rw [w.repeatLink i h,w.h.period])
        (by omega) pb
    rw [e,← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rcases side (w.apart hy) (core_ne (w.h.edge i).1 hy).symm
      (core_ne (core_sub _ w.deep) (w.h.mem i)) with l|l
    · simp [U,W,bit,l,l.no]
    simp [U,W,bit,l,l.no]
  refine le_trans (Nat.add_le_add_left one _) ?_
  rw [eq,← sum_add_distrib,← sum_add_distrib]
  exact sum_le_sum fun i hi => w.unit hy (pb.trans_le (mem_Ico.mp hi).1)

theorem Wheel.lower (w : Wheel A d u c' n) (fr : Free A) (a : ℕ) (pa : 0 < a) :
    (∑ i ∈ Ico a (a+n), (links A u c' i).card) + (rim A).card ≤
      ∑ i ∈ Ico a (a+n), (boxes A u c' i).card := by
  have sub : ∀ i, boxes A u c' i ⊆ rim A := by
    intro i
    unfold boxes
    split
    · exact filter_subset _ _
    exact empty_subset _
  have eq : ∀ T : Finset P, T ⊆ rim A → T.card = ∑ y ∈ rim A, bit (y ∈ T) := by
    intro T s
    rw [← card_bit,show (rim A).filter (· ∈ T) = T by
      ext y; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => s h]
  have m := sum_le_sum (s := rim A) (fun y hy => w.money fr hy a pa)
  rw [sum_add_distrib,sum_comm,sum_comm (s := rim A),sum_const,smul_eq_mul,mul_one] at m
  simp_rw [← fun i => eq _ (sub i), ← fun i => eq (links A u c' i)
    (fun _ h => (getLink h).2.2.1)] at m
  exact m
end Sums

section Counts

omit [Fact (GP P)] in
theorem spread (F G : ℕ → ℕ) (p : ℕ → Prop) (n : ℕ)
    (zero : ∀ i, ¬p i → F i = 0)
    (run : ∀ i j, i < j → j < i+n → (∀ k, i ≤ k → k < j → p k) →
      ∑ k ∈ Ico i j, F k ≤ (∑ k ∈ Ico (i+1) j, G k) + (j-i) + 1)
    (i j : ℕ) (ij : i ≤ j) (lt : j < i+n) :
    ∑ k ∈ Ico i j, F k ≤ (∑ k ∈ Ico (i+1) j, G k) + (j-i) + 1 := by
  by_cases e : i = j
  · subst j; simp
  by_cases ok : ∀ k, i ≤ k → k < j → p k
  · exact run i j (by omega) lt ok
  push Not at ok
  obtain ⟨k,l,r,m⟩ := ok
  have left := spread F G p n zero run i k l (by omega)
  have right := spread F G p n zero run (k+1) j r (by omega)
  have h := sum_Ico_consecutive F l r.le
  rw [sumL k j r F,zero k m] at h
  have b : (∑ a ∈ Ico (i+1) k, G a) + (∑ a ∈ Ico (k+1+1) j, G a) ≤
      ∑ a ∈ Ico (i+1) j, G a := by
    rw [← sum_union (disjoint_left.mpr (by
      intro a h1 h2
      simp only [mem_Ico] at h1 h2; omega))]
    exact sum_le_sum_of_subset (by
      intro a ha
      simp only [mem_Ico,mem_union] at ha ⊢; omega)
  omega
termination_by j-i

theorem Wheel.bound (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (f : Free (fill A)) (i j : ℕ) (l : i ≤ j) (lt : j < i+n) :
    ∑ k ∈ Ico i j, (boxes (fill A) u c' k).card ≤
      (∑ k ∈ Ico (i+1) j, (links (fill A) u c' k).card) + (j-i) + 1 := by
  apply spread _ _ (active (fill A) c') n _ _ i j l lt
  · intro k h; simp [boxes,h]
  intro a b ab ba ok
  have q := (w.run ba ok).cost ab m f
  have z : ∑ k ∈ Ico a b, (boxes (fill A) u c' k).card =
      ∑ k ∈ Ico a b, (zone (fill A) u c' k).card := by
    refine sum_congr rfl fun k hk => ?_
    rw [boxes,if_pos (ok _ (mem_Ico.mp hk).1 (mem_Ico.mp hk).2)]
  rw [z,show Ico (a+1) b = Ioo a b by ext; simp]
  refine q.trans (Nat.add_le_add_right (Nat.add_le_add_right ?_ _) _)
  apply sum_le_sum
  intro k hk
  obtain ⟨l',r'⟩ := mem_Ioo.mp hk
  rw [links,if_pos ⟨ok _ (by omega) (by omega),ok _ l'.le r'⟩]

theorem Wheel.drop (w : Wheel (fill A) d u c' n) (m : MinimalPoly A) (f : Free (fill A))
    (i : ℕ) (pi : 0 < i) :
    (links (fill A) u c' i).card + (links (fill A) u c' (i+1)).card + A.card ≤
      (boxes (fill A) u c' i).card + n := by
  have pn := w.size
  have h := w.lower f i pi
  rw [m.rim_eq,sumL i (i+n) (by omega) (fun j => (boxes (fill A) u c' j).card),
    sumL i (i+n) (by omega),sumL (i+1) (i+n) (by omega)] at h
  have v := w.bound m f (i+1) (i+n) (by omega) (by omega)
  omega

theorem MinimalPoly.smallerLayer (m : MinimalPoly A) (B : Finset P)
    (s : B ⊆ core (fill A)) (p : Pos B) (h : 0 < A.card) : B.card < A.card := by
  by_contra! big
  have r := m.smaller B (s.trans (core_sub _)) p big
  obtain ⟨x,hx⟩ := card_pos.mp h
  exact core_ne (s (r hx)) (m.rim_eq.symm ▸ hx) rfl

theorem Wheel.less (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (na : 0 < A.card) : n < A.card := by
  rw [← w.h.count]
  exact m.smallerLayer _ (rim_sub _) (rim_pos _) na

theorem Wheel.all (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (f : Free (fill A)) (na : 0 < A.card) (i : ℕ) : active (fill A) c' i := by
  by_contra no
  have pn := w.size
  have h := w.drop m f (i+n) (by omega)
  rw [w.repeatBox,boxes,if_neg no,card_empty] at h
  have l := w.less m na
  omega
end Counts

/- F counts sectors and G counts overlaps. Deleting each sector in turn
bounds the total number of incidences by n + 4. Since every sector has
at least one incidence, among five disjoint blocks of five one is tight. -/
omit [Fact (GP P)] in
theorem fiveWindow (F G : ℕ → ℕ) (n N : ℕ) (pn : 26 ≤ n) (pn' : n < N)
    (drop : ∀ i, 0 < i → G i + G (i+1) + N ≤ F i + n)
    (cap : F 1 ≤ 2)
    (bound : ∑ k ∈ Ico 2 (1+n), F k ≤ (∑ k ∈ Ico 3 (1+n), G k) + (1+n-2) + 1) :
    N = n+1 ∧ ∃ i, 0 < i ∧ ∑ k ∈ Ico i (i+5), F k ≤ 5 := by
  let T := Ico 1 (1+n)
  have sz : T.card = n := by simp [T]
  have low (i : ℕ) (h : 0 < i) : G i + G (i+1) + 1 ≤ F i := by
    have := drop i h
    omega
  have le := sum_le_sum (s := T) (fun i hi => low i (mem_Ico.mp hi).1)
  rw [sum_add_distrib,sum_add_distrib,sum_const,sz,smul_eq_mul,mul_one] at le
  have g : (∑ k ∈ Ico 3 (1+n), G k) ≤ ∑ i ∈ T, G i :=
    sum_le_sum_of_subset (by intro i hi; simp only [T,mem_Ico] at *; omega)
  have g' : (∑ k ∈ Ico 3 (1+n), G k) ≤ ∑ i ∈ T, G (i+1) := by
    unfold T
    rw [Finset.sum_Ico_add' G 1 (1+n) 1]
    exact sum_le_sum_of_subset (by intro i hi; simp only [mem_Ico] at *; omega)
  have m : ∑ i ∈ T, F i = F 1 + ∑ k ∈ Ico 2 (1+n), F k := sumL 1 _ (by omega) F
  have small : ∑ i ∈ T, F i ≤ n + 4 := by omega
  have min : ∀ i ∈ T, 1 ≤ F i := fun i hi =>
    (Nat.le_add_left _ _).trans (low i (mem_Ico.mp hi).1)
  constructor
  · by_contra hh
    have large : ∑ _i ∈ T, (2 : ℕ) ≤ ∑ i ∈ T, F i := by
      apply sum_le_sum
      intro i hi
      have := drop i (mem_Ico.mp hi).1
      omega
    rw [sum_const,sz,smul_eq_mul] at large
    omega
  by_contra! no
  have many : ∀ k, 6*k ≤ ∑ i ∈ Ico 1 (1 + 5*k), F i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have q := sum_Ico_consecutive F (show 1 ≤ 1+5*k by omega)
        (show 1+5*k ≤ 1+5*(k+1) by omega)
      have u := no (1+5*k) (by omega)
      rw [show 1+5*k+5=1+5*(k+1) by omega] at u
      omega
  have rest : ∑ _i ∈ Ico 26 (1+n), (1 : ℕ) ≤ ∑ i ∈ Ico 26 (1+n), F i := by
    apply sum_le_sum
    intro i hi
    exact min i (by simp only [mem_Ico] at hi; simp only [T,mem_Ico]; omega)
  rw [sum_const,Nat.card_Ico,smul_eq_mul,mul_one] at rest
  have q := sum_Ico_consecutive F (show 1 ≤ 26 by decide) (show 26 ≤ 1+n by omega)
  have l : 30 ≤ ∑ i ∈ Ico 1 26, F i := many 5
  unfold T at small
  omega

theorem Wheel.window (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (f : Free (fill A)) (na : 0 < A.card) (pn : 26 ≤ n) :
    A.card = n+1 ∧ ∃ i, 0 < i ∧
      ∑ k ∈ Ico i (i+5), (zone (fill A) u c' k).card ≤ 5 := by
  have ac := w.all m f na
  have b : (boxes (fill A) u c' 1).card ≤ 2 := by
    rw [boxes,if_pos (ac 1)]
    exact f.two (w.h.edge 1) (core_sub _ (rim_sub _ (ac 1)))
      ((w.h.edge 1).inner (rim_sub _ (ac 1)))
  have e := fiveWindow _ _ _ _ pn (w.less m na) (w.drop m f) b
    (w.bound m f 2 (1+n) (by omega) (by omega))
  simpa only [boxes,ac,if_true] using e

/- Equality forces the same correspondence between the middle two layers
for every choice of the innermost point. -/
theorem Wheel.middle (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (f : Free (fill A)) (na : 0 < A.card) (pn : 26 ≤ n) :
    Tour (core (core (fill A))) c' n := by
  let X := core (core (fill A))
  have ac := w.all m f na
  have hd := core_sub _ w.deep
  have lt := m.smallerLayer (rim X) ((rim_sub X).trans (core_sub _)) (rim_pos X) na
  have count := (w.window m f na pn).1
  have eq : ∀ s, (Ico s (s+n)).image c' = rim X ∧ (rim X).card = n := by
    intro s
    have sub : (Ico s (s+n)).image c' ⊆ rim X := image_subset_iff.mpr fun i _ => ac i
    have inj : Set.InjOn c' (Ico s (s+n) : Finset ℕ) := by
      have aux : ∀ i j, s ≤ i → i < j → j < s+n → c' i ≠ c' j :=
        fun i j _ l _ => (w.h.pair hd (w.fan i (ac i)) (w.fan j (ac j))
          l (by omega)).2.r.ne
      intro i hi j hj e
      obtain ⟨li,ri⟩ := mem_Ico.mp hi
      obtain ⟨lj,rj⟩ := mem_Ico.mp hj
      exact le_antisymm (le_of_not_gt fun h => aux _ _ lj h ri e.symm)
        (le_of_not_gt fun h => aux _ _ li h rj e)
    have v : ((Ico s (s+n)).image c').card = n := by
      rw [card_image_of_injOn inj,Nat.card_Ico]; omega
    have nn := card_le_card sub
    exact ⟨eq_of_subset_of_card_le sub (by omega),by omega⟩
  refine ⟨fun i => ?_,(eq 0).2⟩
  obtain ⟨b,e⟩ := nextEdge (ac i) (large w.deep)
  have hb : b ∈ rim X := (edge_tip e).2
  rw [← (eq i).1] at hb
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hb
  obtain ⟨l,r⟩ := mem_Ico.mp hk
  have ik : i < k := lt_of_le_of_ne l (fun h => e.2.2.1 (congrArg c' h))
  rcases (show i+1 ≤ k from ik).eq_or_lt with rfl|h
  · exact e
  have tri := w.h.triple hd (w.fan i (ac i)) (w.fan (i+1) (ac _))
    (w.fan k (ac k)) (by omega) h r
  have v := tri.left (mem_filter.mp (ac i)).2 (mem_filter.mp (ac _)).2
    (mem_filter.mp (ac k)).2 (rim_sub _ (ac _)) (rim_sub _ (ac _)) (rim_sub _ (ac _)) hd
  exact (v.no (e.2.2.2 (rim_sub _ (ac _)) v.ne.symm v.r.ne)).elim

theorem Tour.ray {X : Finset P} (h : Tour X u n) (hd : d ∈ core X)
    (hx : x ∈ core X) (dx : d ≠ x) (pn : 0 < n) :
    ∃ i, Fan d (u i) (u (i+1)) x := by
  have tr : ∀ i, L d (u i) x ∨ L d x (u i) :=
    fun i => side (core_ne hd (h.mem _)) (core_ne hx (h.mem _)).symm dx
  have ne : ∃ i, L d (u i) x := by
    by_contra! no
    have all : ∀ i, L d x (u i) := fun i => (tr i).resolve_left (no i)
    have chain : ∀ i, 0 < i → L d (u 0) (u i) := by
      intro i hi
      induction i,hi using Nat.le_induction with
      | base => exact ((h.edge 0).inner hd).r.r
      | succ i _ ih => exact wedge (all _) (all _) (all _) ih ((h.edge i).inner hd).r.r
    exact (chain (0+n) (by omega)).r.ne (h.period _).symm
  obtain ⟨s,l⟩ := ne
  by_contra! no
  have all : ∀ i, s ≤ i → L d (u i) x := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact l
    | succ i _ ih => exact (tr _).resolve_right fun k => no i ⟨ih,k⟩
  have chain : ∀ i, s < i → L d (u s) (u i) := by
    intro i hi
    induction i,hi using Nat.le_induction with
    | base => exact ((h.edge s).inner hd).r.r
    | succ i _ ih =>
      exact wedge' l (all i (by omega)) (all (i+1) (by omega)) ih ((h.edge i).inner hd).r.r
  exact (chain (s+n) (by omega)).r.ne (h.period _).symm

theorem Wheel.agree {v : ℕ → P} (w : Wheel (fill A) d u c' n)
    (w' : Wheel (fill A) x u v n) (m : MinimalPoly A)
    (f : Free (fill A)) (na : 0 < A.card) (pn : 26 ≤ n) :
    c' = v := by
  have h := w.middle m f na pn
  have j := w'.middle m f na pn
  have hd := core_sub _ w.deep
  have hx := core_sub _ w'.deep
  have eq : ∃ i, c' i = v i := by
    have z : ∃ i, Fan x (u i) (u (i+1)) (c' i) := by
      by_cases e : x = d
      · exact ⟨0,e.symm ▸ w.fan _ (w.all m f na _)⟩
      obtain ⟨i,r⟩ := w.h.ray hx hd e (by omega)
      have ed := w.h.edge i
      have p := w.fan _ (w.all m f na i)
      exact ⟨i,r.sub (ed.inner hx).r.r (ed.inner (h.edge i).1) p.2.r.r p.1
        (ed.inner hd)⟩
    obtain ⟨i,ff⟩ := z
    have mem := h.mem i
    rw [← j.cover i] at mem
    obtain ⟨k,hk,ek⟩ := mem_image.mp mem
    obtain ⟨l,r⟩ := mem_Ico.mp hk
    rcases l.eq_or_lt with rfl|lt
    · exact ⟨i,ek.symm⟩
    exact ((w.h.pair hx ff (w'.fan _ (w'.all m f na k)) lt r).2.r.ne ek.symm).elim
  obtain ⟨i,e⟩ := eq
  have e0 : c' 0 = v 0 := by
    induction i with
    | zero => exact e
    | succ i ih =>
      have hi := h.edge i
      rw [e] at hi
      exact ih (hi.left (j.edge i))
  funext k
  induction k with
  | zero => exact e0
  | succ k ih =>
    have hk := h.edge k
    rw [ih] at hk
    exact hk.right (j.edge k)

theorem Wheel.every (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (f : Free (fill A)) (na : 0 < A.card) (pn : 26 ≤ n)
    (hx : x ∈ core (core (core (fill A)))) : Wheel (fill A) x u c' n := by
  obtain ⟨v,w'⟩ := wheel w.h hx w.size
  rw [w.agree w' m f na pn]
  exact w'

theorem Tour.back {X : Finset P} (h : Tour X u n) (f : Free X)
    (hd : d ∈ core X) (pn : 26 ≤ n) (i : ℕ) :
    ∃ x ∈ core X, L x (u (i+4)) (u i) := by
  by_contra! no
  let G := (Ico i (i+5)).image u
  have sub : G ⊆ rim X := image_subset_iff.mpr fun j _ => h.mem j
  have s := sub.trans (rim_sub X)
  have ne := h.uniq i (i+4) (by omega) (by omega)
  have left : u i ∈ G := mem_image.mpr ⟨i,mem_Ico.mpr ⟨le_rfl,by omega⟩,rfl⟩
  have right : u (i+4) ∈ G :=
    mem_image.mpr ⟨i+4,mem_Ico.mpr ⟨by omega,by omega⟩,rfl⟩
  have edge : Edge G (u (i+4)) (u i) := by
    refine ⟨right,left,ne.symm,?_⟩
    intro x hx xr xl
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    have ij : i < j := lt_of_le_of_ne l (fun eq => xl (congrArg u eq.symm))
    have jn : j ≠ i+4 := fun eq => xr (congrArg u eq)
    exact (h.turn i j (i+4) ij (by omega) (by omega)).r.r
  have ray : ∀ x ∈ core X, L x (u i) (u (i+4)) := fun x hx =>
    (side (core_ne hx (h.mem _)) ne (core_ne hx (h.mem _))).resolve_right (no x hx)
  have hh : Hollow X G := by
    intro x hx
    by_cases t : x ∈ rim X
    · exact (mem_filter.mp t).2.sub s
    exact outside edge.2.2.2 (ray _ (mem_sdiff.mpr ⟨hx,t⟩)).r.r
  have faces : ∀ x ∈ G, x ≠ u i → x ≠ u (i+4) → Fan d (u i) (u (i+4)) x := by
    intro x hx xl xr
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    have ij : i < j := lt_of_le_of_ne l (fun eq => xl (congrArg u eq.symm))
    have jn : j ≠ i+4 := fun eq => xr (congrArg u eq)
    exact (cyclic (h.turn i j (i+4) ij (by omega) (by omega)) (h.mem _) (h.mem _)
      (h.mem _) hd).short (ray _ hd)
  have lim := f.extend s hh (z := d) (by
    refine ⟨edge,(ray _ hd).r.r,?_,?_⟩
    · intro x hx xr _
      by_cases xl : x = u i
      · subst x; exact (ray _ hd).r.r
      exact (faces _ hx xl xr).2.r.r
    intro x hx _ xl
    by_cases xr : x = u (i+4)
    · subst x; exact ray _ hd
    exact (faces _ hx xl xr).1) (core_sub _ hd)
  have inj : Set.InjOn u (Ico i (i+5) : Finset ℕ) := by
    intro j hj k hk eq
    obtain ⟨l,r⟩ := mem_Ico.mp hj
    obtain ⟨l',r'⟩ := mem_Ico.mp hk
    exact le_antisymm (le_of_not_gt fun m => h.uniq k j m (by omega) eq.symm)
      (le_of_not_gt fun m => h.uniq j k m (by omega) eq)
  unfold G at lim
  rw [card_image_of_injOn inj,Nat.card_Ico] at lim
  omega

omit [Fact (GP P)] in
theorem radialChain (u : ℕ → P) (s t : ℕ) (lt : s < t)
    (edge : ∀ i, L d (u i) (u (i+1))) (back : L d (u t) (u s))
    (split : ∀ i, L d (u i) y ∨ L d y (u i))
    (off : ∀ i, s ≤ i → i < t → ¬Fan d (u i) (u (i+1)) y) :
    Fan d (u t) (u s) y := by
  have prop : ∀ a b, s ≤ a → a ≤ b → b ≤ t → L d (u a) y → L d (u b) y := by
    intro a b l m r k
    induction b,m using Nat.le_induction with
    | base => exact k
    | succ b h ih =>
      exact (split _).resolve_right fun z => off b (l.trans h) r ⟨ih (by omega),z⟩
  constructor
  · refine (split t).resolve_right fun v => ?_
    have all : ∀ i, s ≤ i → i ≤ t → L d y (u i) :=
      fun i l r => (split i).resolve_left fun k => v.no (prop i t l r le_rfl k)
    apply back.no
    suffices aux : ∀ j, s < j → j ≤ t → L d (u s) (u j) from aux _ lt le_rfl
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => edge _
    | succ j _ ih =>
      intro h
      exact wedge (all s le_rfl (by omega)) (all j (by omega) (by omega))
        (all (j+1) (by omega) h) (ih (by omega)) (edge _)
  refine (split s).resolve_left fun v => ?_
  have all : ∀ i, s ≤ i → i ≤ t → L d (u i) y :=
    fun i l r => prop s i le_rfl l r v
  apply back.no
  suffices aux : ∀ j, s < j → j ≤ t → L d (u s) (u j) from aux _ lt le_rfl
  intro j hj
  induction j,hj using Nat.le_induction with
  | base => exact fun _ => edge _
  | succ j _ ih =>
    intro h
    exact wedge' v (all j (by omega) (by omega)) (all (j+1) (by omega) h)
      (ih (by omega)) (edge _)

/- If the centre is behind the closing chord of the five middle vertices,
the two extreme triangles and the centre supply five new vertices. -/
omit [Fact (GP P)] in
theorem replaceFive {p q : P} (ma : a ∈ ringB A) (mb : b ∈ ringB A)
    (mp : p ∈ ringC A) (mq : q ∈ ringC A) (md : d ∈ core (core (core A)))
    (ap : L d a p) (qb : L d q b) (qp : L d q p)
    (ba : L d b a) (bp : L d b p) (qa : L d q a)
    {Y : Finset P} (sub : Y ⊆ rim A)
    (arms : ∀ y ∈ Y, L a p y ∧ L q b y ∧ L d b y ∧ L d y a) :
    let X : Finset P := {a,p,d,q,b}
    X ⊆ core A ∧ X.card = 5 ∧ Pos (X ∪ Y) := by
  let X : Finset P := {a,p,d,q,b}
  have aa := rim_sub _ ma
  have bb := rim_sub _ mb
  have pp := core_sub _ (rim_sub _ mp)
  have qq := core_sub _ (rim_sub _ mq)
  have dd := core_sub _ (core_sub _ md)
  have ta := (mem_filter.mp ma).2
  have tb := (mem_filter.mp mb).2
  have apq := ta pp dd qq ap.r qa.r.r
  have apb := ta pp dd bb ap.r ba.r.r
  have qbp := (tb pp dd qq bp.r qb.r.r).r.r
  have qba := (tb aa dd qq ba.r qb.r.r).r.r
  have s : X ⊆ core A := by
    intro x hx
    simp only [X,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl <;> assumption
  have card : X.card = 5 := by
    simp [X,ap.r.ne,ap.ne.symm,qa.r.ne.symm,ba.r.ne.symm,ap.ac.symm,qp.r.ne.symm,
      bp.r.ne.symm,qb.ne,qb.ac,qb.r.ne]
  refine ⟨s,card,?_⟩
  change Pos (X ∪ Y)
  have h1 : Support (X ∪ Y) a p := by
    intro x hx xa xp
    rcases mem_union.mp hx with hx | hx
    · simp only [X,mem_insert,mem_singleton,xa,xp,false_or] at hx
      rcases hx with rfl|rfl|rfl
      · exact ap.r
      · exact apq
      exact apb
    exact (arms _ hx).1
  have h2 : Support (X ∪ Y) q b := by
    intro x hx xq xb
    rcases mem_union.mp hx with hx | hx
    · simp only [X,mem_insert,mem_singleton,xq,xb,or_false] at hx
      rcases hx with rfl|rfl|rfl
      · exact qba
      · exact qbp
      exact qb.r
    exact (arms _ hx).2.1
  have h3 : Support (X ∪ Y) p d := by
    intro x hx xp xd
    rcases mem_union.mp hx with hx | hx
    · simp only [X,mem_insert,mem_singleton,xp,xd,false_or] at hx
      rcases hx with rfl|rfl|rfl
      · exact ap.r.r
      · exact qp.r.r
      exact bp.r.r
    obtain ⟨_,_,by',ya⟩ := arms _ hx
    exact (cone' by' ya ba bp ap).r.r
  intro x hx
  rcases mem_union.mp hx with hx | hx
  · simp only [X,mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact h1.tip
    · exact h1.tip'
    · exact h3.tip'
    · exact h2.tip
    exact h2.tip'
  exact (mem_filter.mp (sub hx)).2.sub (union_subset (s.trans (core_sub _))
    (sub.trans (rim_sub _)))

set_option maxHeartbeats 650000 in
theorem Wheel.finish (w : Wheel (fill A) d u c' n) (m : MinimalPoly A)
    (f : Free (fill A)) (na : 0 < A.card) (pn : 26 ≤ n) : False := by
  obtain ⟨i,_,small⟩ := (w.window m f na pn).2
  obtain ⟨x,hx,back⟩ := (w.middle m f na pn).back f.peel.peel w.deep pn i
  have v := w.every m f na pn hx
  have ac := v.all m f na
  have hd := core_sub _ hx
  have h := v.h
  have a := v.fan i (ac i)
  have b := v.fan (i+4) (ac _)
  have qa := ((h.pair hd a b (by omega) (by omega)).2.r.r.short back).1
  have a' := v.fan (i+n) (ac _)
  rw [v.period] at a'
  have mid := cyclic (h.turn (i+4) (i+5) (i+n) (by omega) (by omega) (by omega))
    (h.mem _) (h.mem _) (h.mem _) hd
  have arc := (mid.r.trans b.cyc.r.r).r.r
  have bp := ((arc.trans (h.pair hd b a' (by omega) (by omega)).1).short back).2
  have ba := ((h.arc hd a (show i < i+5 by omega) (by omega)).r.r.short bp).1
  let U := (Ico i (i+5)).biUnion (zone (fill A) u c')
  have bound : U.card ≤ 5 := card_biUnion_le.trans small
  have sub : U ⊆ rim (fill A) := by
    intro y hy
    obtain ⟨j,_,hj⟩ := mem_biUnion.mp hy
    exact (mem_filter.mp hj).1
  let Y := rim (fill A) \ U
  have arms : ∀ y ∈ Y, L (u i) (c' i) y ∧ L (c' (i+4)) (u (i+5)) y ∧
      L x (u (i+5)) y ∧ L x y (u i) := by
    intro y hy
    obtain ⟨hr,nu⟩ := mem_sdiff.mp hy
    have nz : ∀ j, i ≤ j → j < i+5 → y ∉ boxes (fill A) u c' j := by
      intro j l r hz
      rw [boxes,if_pos (ac j)] at hz
      exact nu (mem_biUnion.mpr ⟨j,mem_Ico.mpr ⟨l,r⟩,hz⟩)
    have no : ∀ j, i ≤ j → j < i+5 → ¬Fan x (u j) (u (j+1)) y := by
      intro j l r fan
      have e := h.edge j
      have vis := e.sees hd ((mem_filter.mp hr).2.sub (core_sub _)) fan.1 fan.2
      apply nz j l r
      rw [boxes,if_pos (ac j)]
      exact mem_filter.mpr ⟨hr,fan.sector (v.fan j (ac j)) (e.inner hd)
        (e.inner (rim_sub _ (ac j))) vis⟩
    obtain ⟨by',ya⟩ := radialChain u i (i+5) (by omega) (fun j => ((h.edge j).inner hd).r.r)
      ba (fun j => side (core_ne hd (h.mem _)) (core_ne (h.edge j).1 hr) (v.apart hr)) no
    refine ⟨?_,?_,by',ya⟩
    · exact (side a.1.r.ne (core_ne (core_sub _ (rim_sub _ (ac i))) hr)
        (core_ne (h.edge i).1 hr)).resolve_right (fun k =>
          nz i le_rfl (by omega) (v.toRight (ac i) hr ya k.r.r))
    exact (side b.2.r.ne (core_ne (h.edge (i+5)).1 hr)
      (core_ne (core_sub _ (rim_sub _ (ac (i+4)))) hr)).resolve_right
        (fun k => nz (i+4) (by omega) (by omega) (v.toLeft (ac (i+4)) hr by' k))
  obtain ⟨s,sz,pos⟩ := replaceFive (h.mem i) (h.mem (i+5)) (ac i) (ac (i+4)) hx
    a.1 b.2 back ba bp qa (Y := Y) sdiff_subset arms
  unfold Y at pos
  rw [m.rim_eq] at pos sub
  have le := m.swap s ⟨u i,by simp⟩ sub pos
  omega

theorem impossible (m : MinimalPoly A) (f : Free (fill A)) (size : A.card = 200) :
    False := by
  have top : (rim (fill A)).card = 200 := by rw [m.rim_eq,size]
  have big := f.deep (by omega)
  have count := f.count big
  have next := f.peel.deep (by omega)
  have count' := f.peel.count next
  have inner := f.peel.peel.deep (by omega)
  obtain ⟨d,hd⟩ := card_pos.mp (lt_of_lt_of_le (show 0 < 2 by decide) inner)
  obtain ⟨u,h⟩ := tour big (by omega)
  obtain ⟨c,w⟩ := wheel h hd (by omega)
  exact w.finish m f (by omega) (by omega)

theorem result : OMA.R_opg_generalised_empty_hexagon_conjecture_R1.H1 := by
  refine ⟨probe3 (2 * 200), fun P hP => ?_⟩
  by_cases col : ∃ L ⊆ P, L.card = 3 ∧ Collinear ℝ (L : Set V)
  · exact Or.inl col
  right
  let _ : Fact (GP P) := ⟨general col⟩
  obtain ⟨A,n,m⟩ := minimalPoly 200 hP
  by_contra no
  exact impossible m (outerFree A no) n

end Hexagon

theorem OMA.solution : OMA.R_opg_generalised_empty_hexagon_conjecture_R1.H1 :=
  Hexagon.result
