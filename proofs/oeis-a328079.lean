/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @billylubanski (upstream commit 066ab2bec43c4c984641a470ddcae7b9c5240a8e).
Proof from @bufoproover (PR #198341, commit 21d149fdf350e51c0fbdea25abb9bc3c73dba3bc).
Source: https://github.com/bufoproover/open-math-agents/blob/21d149fdf350e51c0fbdea25abb9bc3c73dba3bc/proofs/oeis-a328079.lean
Changes: added source attribution, normalized line endings, and addressed Lean warnings.
-/

import OMAStatements.S_oeis_a328079

section
open OMA.S_oeis_a328079 Relation Finset Nat Classical
open scoped PowerSeries
namespace Gasket
abbrev Cell (n : ℕ) := Fin (side n) × Fin (side n)
abbrev Drawing := (ℕ → ℕ → Prop) × (ℕ → ℕ → Prop)
def drawing (m k : ℕ) : Drawing :=
  (λ x y => x ≠ 0 ∧ (passes (2^m) k).vertical x y = true,
   λ x y => y ≠ 0 ∧ (passes (2^m) k).horizontal x y = true)
abbrev board (n : ℕ) := drawing ((n+1)/2) n
def evenP (p : ℕ → Prop) (j : ℕ) : Prop := (@filter _ p (decPred _) (range (j+1))).card % 2 = 0
lemma pen (w : ℕ → Bool) (j : ℕ) : penDown w j = true ↔ evenP (λ t => t ≠ 0 ∧ w t = true) j := by
  unfold evenP
  have h : (Icc 1 j).filter (λ t => w t = true) = @filter _ (λ t => t ≠ 0 ∧ w t = true) (decPred _) (range (j+1)) := by
    ext t
    simp only [mem_filter, mem_Icc, mem_range]
    by_cases hw : w t = true <;> simp [hw] ; omega
  simp [penDown, h]
lemma drawing_zero (m x y : ℕ) (hx : x < 2^m) (hy : y < 2^m) : ¬(drawing m 0).1 x y ∧ ¬(drawing m 0).2 x y := by
  simp [drawing,passes,boundary,hx,hy,show x ≠ 2^m by omega,show y ≠ 2^m by omega]
lemma drawing_step (m k x y : ℕ) (hx : x < 2^m) (hy : y < 2^m) (hk : k/2+1 ≤ m) :
    let d := drawing m k
    let e := drawing m (k+1)
    let u := 2^(m-(k/2+1))
    (if k%2=0 then
      (e.2 x y ↔ d.2 x y) ∧ (e.1 x y ↔ d.1 x y ∨ x%(2*u)=u ∧ evenP (d.2 x) y)
    else
      (e.1 x y ↔ d.1 x y) ∧ (e.2 x y ↔ d.2 x y ∨ y%(2*u)=u ∧ evenP (λ i => d.1 i y) x)) := by
  let u : ℕ := 2^(m-(k/2+1))
  have hu : 0 ≠ (2:ℕ)^(m-(k/2+1)) := Nat.ne_of_lt (by positivity)
  have he : (2:ℕ)^m / 2^(k/2+1) = u := by
    rw [show (2:ℕ)^m=2^(m-(k/2+1))*2^(k/2+1) by rw [←pow_add]; congr 1; omega, Nat.mul_div_cancel _ (by positivity)]
  by_cases h : k%2=0
  · simp only [h,if_true,drawing,passes,weave,he,decide_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hx,hy,true_and,and_true,pen]
    by_cases h0 : x=0
    · simp [h0,u,hu]
    · simp [h0,pos_of_ne_zero h0,u]
  · simp only [h,if_false,drawing,passes,weave,he,decide_false,Bool.false_eq_true,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,hx,hy,true_and,and_true,pen]
    by_cases h0 : y=0
    · simp [h0,u,hu]
    · simp [h0,pos_of_ne_zero h0,u]
lemma openSq (m k : ℕ) (hk : (k+1)/2 ≤ m) (x y : ℕ) (hx : x+1<2^m) (hy : y+1<2^m) :
    ¬(drawing m k).1 (x+1) (y+1) → ¬(drawing m k).2 (x+1) (y+1) → ¬(drawing m k).1 (x+1) y ∧ ¬(drawing m k).2 x (y+1) := by
  induction k with
  | zero => exact λ _ _ => ⟨(drawing_zero _ _ _ hx (by omega)).1,(drawing_zero _ _ _ (by omega) hy).2⟩
  | succ k ih =>
    classical
    have hxy := drawing_step m k (x+1) (y+1) hx hy (by omega)
    have hx' := drawing_step m k (x+1) y hx (by omega) (by omega)
    have hy' := drawing_step m k x (y+1) (by omega) hy (by omega)
    by_cases h : k%2=0
    · simp only [h, if_true] at hxy hx' hy'
      simp only [hxy.1,hxy.2,hx'.2,hy'.1,not_or]
      rintro ⟨hv,hw⟩ hh
      obtain ⟨hv',hh'⟩ := ih (by omega) hv hh
      refine ⟨⟨hv',λ ⟨hm,hp⟩ => hw ⟨hm,?_⟩⟩,hh'⟩
      unfold evenP at hp ⊢
      rwa [range_add_one, filter_insert, if_neg hh]
    · simp only [h, if_false] at hxy hx' hy'
      simp only [hxy.1,hxy.2,hx'.1,hy'.2,not_or]
      rintro hv ⟨hh,hw⟩
      obtain ⟨hv',hh'⟩ := ih (by omega) hv hh
      refine ⟨hv',hh',λ ⟨hm,hp⟩ => hw ⟨hm,?_⟩⟩
      unfold evenP at hp ⊢
      rwa [range_add_one, filter_insert, if_neg hv]

variable {n : ℕ}
abbrev CornerP (d : Drawing) (x y : ℕ) := (x=0 ∨ d.1 x y) ∧ (y=0 ∨ d.2 x y)
def Corner (a : Cell n) := CornerP (board n) a.1 a.2
def Down (a b : Cell n) :=
    (b.1.val+1=a.1.val ∧ b.2=a.2 ∧ ¬(board n).1 a.1.val b.2.val) ∨
    (b.2.val+1=a.2.val ∧ b.1=a.1 ∧ ¬(board n).2 b.1.val a.2.val)
lemma down_dec {a b : Cell n} (h : Down a b) : b.1.val+b.2.val < a.1.val+a.2.val := by
  rcases h with ⟨h,eq,_⟩|⟨h,eq,_⟩ <;> rw [eq] <;> omega
lemma adj (a b : Cell n) : (cells n).Adj a b ↔ a ≠ b ∧ (Down b a ∨ Down a b) := by
  have A (p q : ℕ) (S : Prop) (z : Bool) : (p=q+1 ∧ S ∧ z=false) ↔ (q+1=p ∧ S ∧ ¬(p≠0 ∧ z=true)) := by
    cases z <;> by_cases h : S <;> simp [h] <;> omega
  have eg : passes (2 ^ ((n+1)/2)) n = grid n := rfl
  dsimp only [cells,SimpleGraph.fromRel,Down,board,drawing]
  simp only [eg,A]
  constructor <;> rintro ⟨hne,h⟩ <;> refine ⟨hne,?_⟩ <;>
    rcases h with (⟨h,e,w⟩|⟨h,e,w⟩)|(⟨h,e,w⟩|⟨h,e,w⟩) <;>
    first | exact .inl (.inl ⟨h,e.symm,by rwa [←e]⟩) | exact .inl (.inr ⟨h,e.symm,by rwa [←e]⟩) | exact .inr (.inl ⟨h,e.symm,by rwa [←e]⟩) | exact .inr (.inr ⟨h,e.symm,by rwa [←e]⟩)
lemma down_adj {a b : Cell n} (h : Down a b) : (cells n).Adj a b :=
  (adj a b).2 ⟨by rintro rfl; exact (down_dec h).false, .inr h⟩
lemma down_normal (a : Cell n) : Corner a ↔ ∀ b, ¬Down a b := by
  refine ⟨λ ⟨u,v⟩ b => ?_, λ h => ⟨?_,?_⟩⟩
  · rintro (⟨h,e,h'⟩|⟨h,e,h'⟩) <;> rw [e] at h' <;> rcases u with u|u <;> rcases v with v|v <;> first | omega | contradiction
  · by_contra! hc
    exact h (⟨_,(sub_le _ 1).trans_lt a.1.2⟩,a.2) (.inl ⟨succ_pred_eq_of_ne_zero hc.1,rfl,hc.2⟩)
  · by_contra! hc
    exact h (a.1,⟨_,(sub_le _ 1).trans_lt a.2.2⟩) (.inr ⟨succ_pred_eq_of_ne_zero hc.1,rfl,hc.2⟩)
lemma diamond (a b c : Cell n) (hb : Down a b) (hc : Down a c) : ∃ e, ReflGen Down b e ∧ ReflTransGen Down c e := by
  have mixed (b c : Cell n) (bx : b.1.val+1=a.1.val) (byy : b.2=a.2) (bw : ¬(board n).1 a.1.val b.2.val)
      (cy : c.2.val+1=a.2.val) (cx : c.1=a.1) (cw : ¬(board n).2 c.1.val a.2.val) : Down b (b.1,c.2) ∧ Down c (b.1,c.2) := by
    rw [byy] at bw; rw [cx] at cw
    have h := openSq ((n+1)/2) n (le_refl _) b.1.val c.2.val
    rw [bx,cy] at h
    have g := h a.1.isLt a.2.isLt bw cw
    exact ⟨.inr ⟨cy.trans (congrArg Fin.val byy.symm),rfl,by simpa [byy] using g.2⟩,.inl ⟨bx.trans (congrArg Fin.val cx.symm),rfl,by simpa [cx] using g.1⟩⟩
  rcases hb with ⟨hx,hy,hw⟩|⟨hy,hx,hw⟩ <;> rcases hc with ⟨hx',hy',hw'⟩|⟨hy',hx',hw'⟩
  · obtain rfl : b = c := Prod.ext (Fin.ext (by omega)) (hy.trans hy'.symm)
    exact ⟨b,.refl,.refl⟩
  · let ⟨g,h⟩ := mixed b c hx hy hw hy' hx' hw'
    exact ⟨_,.single g,.single h⟩
  · let ⟨g,h⟩ := mixed c b hx' hy' hw' hy hx hw
    exact ⟨_,.single h,.single g⟩
  · obtain rfl : b = c := Prod.ext (hx.trans hx'.symm) (Fin.ext (by omega))
    exact ⟨b,.refl,.refl⟩
lemma corner_exists (a : Cell n) : ∃ b, Corner b ∧ (cells n).Reachable a b := by
  by_cases ha : Corner a
  · exact ⟨a,ha,.rfl⟩
  obtain ⟨b,hb⟩ := _root_.not_forall_not.1 (mt (down_normal a).2 ha)
  obtain ⟨c,hc,hr⟩ := corner_exists b
  exact ⟨c,hc,(down_adj hb).reachable.trans hr⟩
termination_by a.1.val+a.2.val
decreasing_by exact down_dec hb
lemma joins (a b : Cell n) (hr : ReflTransGen (cells n).Adj a b) : Join (ReflTransGen Down) a b := by
  have he := equivalence_join_reflTransGen (@diamond n)
  induction hr with
  | refl => exact he.refl _
  | tail _ h ih =>
    apply he.trans ih
    exact ((adj _ _).1 h).2.elim (λ h => ⟨_,.refl,.single h⟩) λ h => ⟨_,.single h,.refl⟩
lemma corner_count (n : ℕ) : a n = Nat.card {c : Cell n // Corner c} := by
  refine card_congr (Equiv.ofBijective (λ (c : {c : Cell n // Corner c}) => (cells n).connectedComponentMk c.val) ⟨λ a b e => ?_,?_⟩).symm
  · obtain ⟨t,at',bt⟩ := joins _ _ ((SimpleGraph.reachable_iff_reflTransGen _ _).1 (SimpleGraph.ConnectedComponent.exact e))
    have norm {u v : Cell n} (hu : Corner u) (hv : ReflTransGen Down u v) : u=v :=
      hv.cases_head.resolve_right λ ⟨w,hw,_⟩ => (down_normal u).1 hu w hw
    exact Subtype.ext ((norm a.2 at').trans (norm b.2 bt).symm)
  · rintro ⟨a⟩
    obtain ⟨b,hb,hr⟩ := corner_exists a
    exact ⟨⟨b,hb⟩, SimpleGraph.ConnectedComponent.sound hr.symm⟩

abbrev wd (k : ℕ) := 2^(k/2)
abbrev ht (k : ℕ) := 2^((k+1)/2)
abbrev ux (m k : ℕ) := 2^(m-k/2)
abbrev uy (m k : ℕ) := 2^(m-(k+1)/2)
def rot (k : ℕ) (d : Drawing) : Drawing := if k%2=0 then d else (λ x y => d.2 y x,λ x y => d.1 y x)
lemma rot_step (m k x y : ℕ) (hk : k/2+1 ≤ m) (hx : x<2^m) (hy : y<2^m) :
    let d := rot k (drawing m k)
    let e := rot (k+1) (drawing m (k+1))
    let u := 2^(m-(k/2+1))
    (e.1 y x ↔ d.2 x y) ∧ (e.2 y x ↔ d.1 x y ∨ x%(2*u)=u ∧ evenP (d.2 x) y) := by
  by_cases h : k%2=0
  · simpa only [rot,h,show ¬(k+1)%2=0 by omega,if_true,if_false] using drawing_step m k x y hx hy hk
  · simpa only [rot,h,show (k+1)%2=0 by omega,if_true,if_false] using drawing_step m k y x hy hx hk
lemma penCount (p : ℕ → Prop) (a b : ℕ → Bool) (v Y : ℕ)
    (hp : ∀ j≤Y, p j ↔ j≠0 ∧ v∣j ∧ a (j/v)) (hz : b 0=true) (hs : ∀ j, b (j+1)=xor (b j) (a (j+1))) : evenP p Y ↔ b (Y/v) := by
  induction Y with
  | zero => simp [evenP, filter_singleton, hp 0 le_rfl,hz]
  | succ Y ih =>
    have h := ih λ j hj => hp j (by omega)
    have hy := hp _ le_rfl
    unfold evenP at h ⊢
    rw [range_add_one (n := Y+1),filter_insert]
    by_cases hd : v ∣ Y+1
    · rw [succ_div_of_dvd hd] at hy ⊢; rw [hs]
      cases e : a (Y/v+1) <;> simp [hd,e] at hy
      · simpa [hy] using h
      · rw [if_pos hy, card_insert_of_notMem (by simp)]
        cases h' : b (Y/v) <;> simp [h'] at h ⊢ <;> omega
    · simpa [hy,hd,succ_div_of_not_dvd hd] using h
abbrev Wall (F : ℕ → ℕ → ℕ → Bool) (k u v x y : ℕ) := x≠0 ∧ u∣x ∧ F k (x/u) (y/v)
abbrev FloorW (F : ℕ → ℕ → ℕ → Bool) (k u v x y : ℕ) := y≠0 ∧ v∣y ∧ F k (x/u) (y/v)
lemma normWalls (V H B : ℕ → ℕ → ℕ → Bool)
    (sv : ∀ k x y d, d<2 → V (k+1) y (2*x+d)=H k x y)
    (sh : ∀ k x y, H (k+1) y (2*x)=V k x y ∧ H (k+1) y (2*x+1)=B k x y)
    (sb : ∀ k x y, B k x (y+1)=xor (B k x y) (H k x (y+1))) (hb : ∀ k x, x<wd k → B k x 0=true)
    (m k : ℕ) (hk : (k+1)/2 ≤ m) (x y : ℕ) (hx : x<2^m) (hy : y<2^m) :
    let d := rot k (drawing m k)
    (d.1 x y ↔ Wall V k (ux m k) (uy m k) x y) ∧ (d.2 x y ↔ FloorW H k (ux m k) (uy m k) x y) := by
  induction k generalizing x y with
  | zero =>
    have hz := drawing_zero m x y hx hy
    exact ⟨iff_of_false hz.1 λ h => h.1 (Nat.eq_zero_of_dvd_of_lt h.2.1 hx),iff_of_false hz.2 λ h => h.1 (Nat.eq_zero_of_dvd_of_lt h.2.1 hy)⟩
  | succ k ih =>
    let u := 2^(m-(k/2+1))
    have hu : 0<u := Nat.two_pow_pos _
    have u0 : ux m k=u*2 := by rw [ux,show m-k/2=m-(k/2+1)+1 by omega,pow_succ]
    have v0 : uy m (k+1)=u := by simp only [uy,u,show (k+1+1)/2=k/2+1 by omega]
    have hcut := rot_step m k y x (by omega) hy hx
    dsimp only at hcut ⊢
    have hold := ih (by omega) y x hy hx
    let p := y/(ux m k)
    let q := x/(uy m k)
    have hp : p<wd k := Nat.div_lt_of_lt_mul (by rwa [ux,wd,←pow_add,show m-k/2+k/2=m by omega])
    have hpc := penCount ((rot k (drawing m k)).2 y) (H k p) (B k p) (uy m k) x (λ j hj => (ih (by omega) y j hy (by omega)).2) (hb k p hp) (sb k p)
    have hdiv : (y/u)/2=p := by simp only [p,u0,Nat.div_div_eq_div_mul]
    have vnew := sv k p q (y/u%2) (by omega)
    rw [show 2*p+y/u%2=y/u by omega] at vnew
    constructor
    · rw [hcut.1,hold.2]; simp only [Wall,FloorW,v0]
      change (x≠0 ∧ uy m k∣x ∧ H k p q) ↔ (x≠0 ∧ uy m k∣x ∧ V (k+1) q (y/u)); rw [vnew]
    · rw [hcut.2,hold.1,hpc]; simp only [FloorW,Wall,v0]
      change (y≠0 ∧ ux m k∣y ∧ V k p q) ∨ y%(2*u)=u ∧ B k p q ↔ y≠0 ∧ u∣y ∧ H (k+1) q (y/u)
      by_cases hdy : u∣y
      · obtain ⟨t,rfl⟩ := hdy
        rw [Nat.mul_div_cancel_left t hu] at hdiv ⊢
        have hm : u*t%(2*u)=u*(t%2) := by rw [mul_comm 2, mul_mod_mul_left]
        have he : ux m k∣u*t ↔ 2∣t := by rw [u0,Nat.mul_dvd_mul_iff_left hu]
        have hh := sh k p q
        rw [hm,he]
        rcases (show t=2*p ∨ t=2*p+1 by omega) with e|e <;> simp [e,hh,hu.ne',hu.ne'.symm,Nat.add_mod]
      · have hn : ¬ux m k∣y := λ g => hdy (dvd_of_mul_right_dvd (u0 ▸ g) : u ∣ y)
        have hm : y%(2*u)≠u := λ h => hdy ((Nat.dvd_mod_iff (dvd_mul_left u 2)).1 (by simp [h]))
        simp [hn,hm,hdy]

abbrev P := Bool × Bool
def child (d : Bool) (t p : P) : P := (xor t.2 p.2, if d then t.2 else xor t.1 p.1)
def ab : ℕ → ℤ → ℤ → P
  | 0, x, y => (decide (x=0 ∧ y=0), decide (x=0 ∧ y=0))
  | k+1, x, y => child (decide (y%2≠0)) (ab k (y/2) x) (ab k (y/2) (x-1))
def par (a b c d : Bool) := xor (xor a b) (xor c d)
def mask (f : ℤ → ℤ → Bool) (x y j : ℤ) := par (f x y) (f (x-1) y) (f x (y-j)) (f (x-1) (y-j))
variable (k : ℕ) (x y : ℤ)
abbrev V := mask (λ u v => (ab k u v).1) x y 2
abbrev H := mask (λ u v => (ab k u v).2) x y 2
abbrev penM := mask (λ u v => (ab k u v).2) x y 1
lemma ab_neg (h : x<0 ∨ y<0) : ab k x y = (false,false) := by
  induction k generalizing x y with
  | zero => simp [ab]; omega
  | succ k ih => simp [ab, ih _ _ (show y/2<0 ∨ x<0 by omega), ih _ _ (show y/2<0 ∨ x-1<0 by omega), child]
lemma ab_even : ab (k+1) x (2*y) = child false (ab k y x) (ab k y (x-1)) := by simp [ab]
lemma ab_odd : ab (k+1) x (2*y+1) = child true (ab k y x) (ab k y (x-1)) := by simp [ab, Int.add_ediv_of_dvd_left]
lemma E : 2*x-2=2*(x-1) ∧ 2*x-1=2*(x-1)+1 ∧ x+1-2=x-1 ∧ x-1-1=x-2 ∧ x+1-1=x := by omega
lemma pen_zero : penM k x 0 = H k x 0 := by simp [penM,H,mask,ab_neg]
abbrev field (s u : ℕ) : ℕ := s >>> (6*u) &&& 63
def pairBits (s i : ℕ) := ((s >>> i) &&& 1) + 2 * ((s >>> (i+2)) &&& 1)
def step (s d : ℕ) :=
  let v := field s 0
  let h := field s 1
  let a := v ^^^ (v >>> 2)
  let b := h ^^^ (h >>> 2)
  if d = 0 then
    pairBits b 0 + 20 * pairBits b 1 + 64 * (pairBits a 0 + 4 * pairBits h 1 + 16 * pairBits a 1)
  else
    5 * pairBits b 0 + 16 * pairBits b 1 + 64 * (pairBits h 0 + 4 * pairBits a 0 + 16 * pairBits h 1)
def edgeBit (m : ℕ) := (m ^^^ (m >>> 1) ^^^ (m >>> 4) ^^^ (m >>> 5)) &&& 1
def pack (a b c d e f : P) :=
  let m := λ (g : P → Bool) => (g a).toNat+2*(g b).toNat+4*(g c).toNat+8*(g d).toNat+16*(g e).toNat+32*(g f).toNat
  m Prod.fst + 64*m Prod.snd
def window (k : ℕ) (x y : ℤ) := pack (ab k x y) (ab k (x-1) y) (ab k x (y-1)) (ab k (x-1) (y-1)) (ab k x (y-2)) (ab k (x-1) (y-2))
lemma packEven (a b c d e f : P) : pack (child false a c) (child false c e) (child true b d) (child true d f) (child false b d) (child false d f) = step (pack a b c d e f) 0 := by decide +revert +kernel
lemma packOdd (a b c d e f : P) : pack (child true a c) (child true c e) (child false a c) (child false c e) (child true b d) (child true d f) = step (pack a b c d e f) 1 := by decide +revert +kernel
lemma vstep : ((V (k+1) y (2*x) = H k x y ∧ V (k+1) y (2*x+1) = H k x y) ∧ H (k+1) y (2*x) = V k x y ∧ H (k+1) y (2*x+1) = penM k x y) ∧ penM k x y = xor (penM k x (y-1)) (H k x y) ∧ window (k+1) y (2*x) = step (window k x y) 0 ∧ window (k+1) y (2*x+1) = step (window k x y) 1 := by
  simp only [V,H,penM,mask,window,E,ab_even,ab_odd,packEven,packOdd]
  generalize ab k x y = a, ab k (x-1) y = b, ab k x (y-1) = c, ab k (x-1) (y-1) = d, ab k x (y-2) = e, ab k (x-1) (y-2) = f; decide +revert
lemma boundaryM : (∀ y : ℕ, y < ht k → V k 0 y) ∧ ∀ x : ℕ, x < wd k → H k x 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    refine ⟨λ y hy => ?_, λ x hx => by simpa using (vstep k 0 x).1.2.1.trans (ih.1 _ hx)⟩
    have := ih.2 (y/2) (by rw [ht, show (k+1+1)/2=k/2+1 by omega, pow_succ] at hy; rw [wd]; omega)
    rcases (show (y:ℤ)=2*↑(y/2:ℕ) ∨ (y:ℤ)=2*↑(y/2:ℕ)+1 by omega) with e|e <;> rw [e]
    exacts [(vstep k _ 0).1.1.1.trans this, (vstep k _ 0).1.1.2.trans this]
lemma packEdge (a b c d e f : P) : edgeBit (pack a b c d e f) * edgeBit (pack a b c d e f >>> 6) = (if xor (xor a.1 b.1) (xor e.1 f.1) ∧ xor (xor a.2 b.2) (xor e.2 f.2) then 1 else 0) := by decide +revert +kernel

def states : ℕ → List ℕ
  | 0 => [65]
  | n+1 => let l := states n; (l ++ l.map (step · 0) ++ l.map (step · 1)).eraseDups
def count : ℕ → ℕ → ℤ
  | 0, s => (edgeBit s * edgeBit (s >>> 6) : ℕ)
  | n+1, s => count n (step s 0) + count n (step s 1)
def recVal (a : ℕ → ℤ) := 8*a 0-16*a 1+12*a 2-12*a 4+20*a 5-12*a 6-4*a 7+7*a 8-6*a 9+2*a 10+2*a 11-a 12
abbrev reachable := eval% states 12
abbrev table := eval% (reachable.map λ s => ((List.range 14).map (count · s)).toArray).toArray
def guess (s n : ℕ) : ℤ := (table[reachable.idxOf s]!)[n]!
set_option maxRecDepth 10000 in
lemma closed : ∀ s ∈ reachable, step s 0 ∈ reachable ∧ step s 1 ∈ reachable := by decide
set_option maxRecDepth 10000 in
lemma certificate : ∀ s ∈ reachable, guess s 0 = count 0 s ∧
    (∀ j : Fin 13, guess s (j+1) = guess (step s 0) j + guess (step s 1) j) ∧
    recVal (λ j => guess s (1+j)) = 0 := by decide +kernel
lemma guess_eq (j : ℕ) (hj : j < 14) (s : ℕ) (hs : s ∈ reachable) : guess s j = count j s := by
  induction j generalizing s with
  | zero => exact (certificate s hs).1
  | succ j ih =>
    exact ((certificate s hs).2.1 ⟨j,by omega⟩).trans (congrArg₂ (·+·) (ih (by omega) _ (closed s hs).1) (ih (by omega) _ (closed s hs).2))
lemma recurrence (n s : ℕ) (hs : s ∈ reachable) : recVal (λ j => count (n+1+j) s) = 0 := by
  induction n generalizing s with
  | zero =>
    simpa (disch := decide) only [recVal,guess_eq _ _ _ hs] using (certificate s hs).2.2
  | succ n ih =>
    have h₁ := ih _ (closed s hs).1
    have h₂ := ih _ (closed s hs).2
    have f (i : ℕ) : count (n.succ+1+i) s = count (n+1+i) (step s 0) + count (n+1+i) (step s 1) := by rw [show n.succ+1+i=(n+1+i)+1 by omega]; rfl
    simp only [recVal, f] at *; linear_combination h₁ + h₂

lemma sumStride (u w : ℕ) (hu : 0<u) (f : ℕ → ℤ) :
    ∑ x ∈ range (w*u), (if u∣x then f (x/u) else 0) = ∑ j ∈ range w, f j := by
  rw [←sum_filter]
  have he : (range (w*u)).filter (u∣·) = (range w).image (·*u) := by
    ext x; simp only [mem_filter,mem_range,mem_image]; constructor
    · rintro ⟨h,h'⟩; exact ⟨x/u,(div_lt_iff_lt_mul hu).mpr h, Nat.div_mul_cancel h'⟩
    · rintro ⟨j,h,rfl⟩; exact ⟨mul_lt_mul_of_pos_right h hu,dvd_mul_left _ _⟩
  rw [he, sum_image (by intro a _ b _ h; exact eq_of_mul_eq_mul_right hu h)]; simp [hu]
lemma sumPair (N : ℕ) (f : ℕ → ℕ → ℤ) : (∑ i : Fin N, ∑ j : Fin N, f i j) = ∑ i ∈ range N, ∑ j ∈ range N, f i j := by
  simp_rw [Fin.sum_univ_eq_sum_range (f _) N]; exact Fin.sum_univ_eq_sum_range (λ i => ∑ j ∈ range N, f i j) N
lemma cornerSum (n : ℕ) : (a n : ℤ) = ∑ x ∈ range (side n), ∑ y ∈ range (side n), (if CornerP (rot n (board n)) x y then (1:ℤ) else 0) := by
  have hc : a n = Nat.card {c : Cell n // CornerP (board n) c.1 c.2} := corner_count n
  rw [hc,card_eq_fintype_card,Fintype.card_subtype,←sum_boole]
  rw [Fintype.sum_prod_type,sumPair _ (λ x y => if CornerP (board n) x y then 1 else 0)]
  by_cases hn : n%2=0
  · simp only [rot,hn,if_true]
  · rw [sum_comm (s := range _) (t := range _)]
    apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    simp only [rot,if_neg hn,CornerP]; split_ifs <;> tauto
lemma sumShrink (d : Drawing) (N w h u v : ℕ) (hu : 0<u) (hv : 0<v) (hw : w*u=N) (hh : h*v=N) (V H : ℕ → ℕ → Bool)
    (bv : ∀ j<h, V 0 j=true) (bh : ∀ i<w, H i 0=true)
    (walls : ∀ x<N, ∀ y<N, (d.1 x y ↔ x≠0 ∧ u∣x ∧ V (x/u) (y/v)) ∧ (d.2 x y ↔ y≠0 ∧ v∣y ∧ H (x/u) (y/v))) :
    ∑ x ∈ range N, ∑ y ∈ range N, (if CornerP d x y then (1:ℤ) else 0) =
    ∑ i ∈ range w, ∑ j ∈ range h, (if V i j ∧ H i j then (1:ℤ) else 0) := by
  calc
    _ = ∑ x ∈ range N, (if u∣x then ∑ y ∈ range N, (if v∣y then (if V (x/u) (y/v) ∧ H (x/u) (y/v) then (1:ℤ) else 0) else 0) else 0) := by
      apply sum_congr rfl; intro x hx
      conv_rhs => rw [show (0:ℤ) = ∑ _y ∈ range N, (0:ℤ) by simp]
      rw [←sum_ite_irrel]; apply sum_congr rfl; intro y hy
      have ⟨hv',hh'⟩ := walls x (mem_range.mp hx) y (mem_range.mp hy)
      have bz := bv (y/v) ((div_lt_iff_lt_mul hv).mpr (hh ▸ mem_range.mp hy))
      have az := bh (x/u) ((div_lt_iff_lt_mul hu).mpr (hw ▸ mem_range.mp hx))
      by_cases X : x=0 <;> by_cases Y : y=0 <;> simp_all [CornerP] <;> split_ifs <;> tauto
    _ = _ := by
      have inner (i : ℕ) := sumStride v h hv (λ j => if V i j ∧ H i j then (1:ℤ) else 0)
      rw [hh] at inner; simp_rw [inner]
      exact hw ▸ sumStride u w hu (λ i => ∑ j ∈ range h, if V i j ∧ H i j then 1 else 0)
lemma sumDouble (w : ℕ) (f : ℕ → ℤ) : ∑ x ∈ range (2*w), f x = ∑ i ∈ range w, (f (2*i) + f (2*i+1)) := by
  induction w with
  | zero => simp
  | succ w ih => rw [mul_succ, show 2*w+2=2*w+1+1 by omega, sum_range_succ, sum_range_succ, ih,sum_range_succ]; ring
lemma sum_model (C : ℕ → ℕ → ℤ) (win : ℕ → ℕ → ℕ → ℕ) (step : ℕ → ℕ → ℕ) (hz : win 0 0 0=65)
    (hs : ∀ n s, C (n+1) s = C n (step s 0) + C n (step s 1))
    (hw : ∀ k x y, win (k+1) y (2*x)=step (win k x y) 0 ∧ win (k+1) y (2*x+1)=step (win k x y) 1) (k m : ℕ) :
    ∑ i ∈ range (wd k), ∑ j ∈ range (ht k), C m (win k i j) = C (m+k) 65 := by
  induction k generalizing m with
  | zero => simp [wd,ht,hz]
  | succ k ih =>
    have e : ht (k+1)=2*wd k := by simp [ht,wd,show (k+1+1)/2=k/2+1 by omega, pow_succ, mul_comm]
    rw [show wd (k+1)=ht k by rfl,e]
    simp_rw [sumDouble _ (λ j => C m (win (k+1) _ j)), (hw _ _ _).1, (hw _ _ _).2, ←hs]
    rw [sum_comm]; exact ih (m+1) |>.trans (by rw [show m+1+k=m+(k+1) by omega])
lemma glue (p : Prop) (d e : Decidable p) : @ite ℤ p d 1 0 = Int.ofNat (@ite ℕ p e 1 0) := by
  cases d <;> cases e <;> first | rfl | contradiction
lemma actual (n : ℕ) : (a n : ℤ) = count n 65 := by
  let v := λ (k x y : ℕ) => V k x y
  let h := λ (k x y : ℕ) => H k x y
  let b := λ (k x y : ℕ) => penM k x y
  have sv (k x y d : ℕ) (hd : d<2) : v (k+1) y (2*x+d)=h k x y := by
    interval_cases d
    · simpa [v,h] using (vstep k x y).1.1.1
    · simpa [v,h] using (vstep k x y).1.1.2
  have sh (k x y : ℕ) : h (k+1) y (2*x)=v k x y ∧ h (k+1) y (2*x+1)=b k x y := by simpa [v,h,b] using (vstep k x y).1.2
  have sb (k x y : ℕ) : b k x (y+1)=xor (b k x y) (h k x (y+1)) := by simpa [b,h] using (vstep k x (y+1)).2.1
  have hb (k x : ℕ) (hx : x<wd k) : b k x 0=true := (pen_zero k x).trans ((boundaryM k).2 _ hx)
  let m := (n+1)/2
  have walls := normWalls v h b sv sh sb hb m n (le_refl m)
  have hx : wd n * ux m n = side n := by rw [wd,ux,side,←pow_add]; congr 1 ; dsimp [m] ; omega
  have hy : ht n * uy m n = side n := by rw [ht,uy,side,←pow_add]; congr 1 ; dsimp [m] ; omega
  rw [cornerSum, sumShrink _ _ (wd n) (ht n) (ux m n) (uy m n) (by dsimp [ux]; positivity) (by dsimp [uy]; positivity) hx hy (v n) (h n) (boundaryM n).1 (boundaryM n).2 (λ x hx y hy => walls x y hx hy)]
  let win := λ (k x y : ℕ) => window k x y
  have hw (k x y : ℕ) : win (k+1) y (2*x)=step (win k x y) 0 ∧ win (k+1) y (2*x+1)=step (win k x y) 1 := by simpa [win] using (vstep k x y).2.2
  have sm := sum_model count win step (by decide) (λ _ _ => rfl) hw n 0
  rw [zero_add] at sm
  rw [←sm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
  simp only [win,window,count,packEdge,v,h,V,H,mask,par]
  apply glue

open PowerSeries
abbrev countEquation : Prop :=
    let x : ℤ⟦X⟧ := X
    ((1-x)*(x^2+1)*(2*x^2-1)*(4*x^7-4*x^6+4*x^4-2*x^3+2*x^2+x-1))*(mk λ n => (a n : ℤ)) =
    1-3*x^2+x^3-2*x^4-5*x^5+8*x^6-x^7-4*x^8+8*x^9-4*x^10+4*x^12
lemma castC (r i : ℕ) (f : ℤ⟦X⟧) : coeff i ((r : ℤ⟦X⟧) * f) = (r:ℤ) * coeff i f := by simpa only [nsmul_eq_mul] using map_nsmul (coeff (R := ℤ) i) r f
lemma numC (r i : ℕ) [r.AtLeastTwo] (f : ℤ⟦X⟧) : coeff i ((OfNat.ofNat r : ℤ⟦X⟧) * f) = (OfNat.ofNat r : ℤ) * coeff i f := castC r i f
lemma genfunc (c : ℕ → ℤ) (ha : ∀ n, (a n : ℤ)=c n) (init : (List.range 13).map c = [1,2,3,5,9,15,27,48,91,169,325,618,1201]) (rec : ∀ n, recVal (λ j => c (n+1+j))=0) : countEquation := by
  let A := mk λ n => (a n : ℤ)
  let x := (X : ℤ⟦X⟧)
  change _ * A = _
  have denom : ((1-x)*(x^2+1)*(2*x^2-1)*(4*x^7-4*x^6+4*x^4-2*x^3+2*x^2+x-1))*A = A+x*(-2*A+x*(-2*A+x*(6*A+x*(-7*A+x*(4*A+x*(12*A+x*(-20*A+x*(12*A+x*(0*A+x*(-12*A+x*(16*A+x*(-8*A)))))))))))) := by ring
  rw [denom]; apply PowerSeries.ext; intro n
  have cA (i : ℕ) : coeff i A = c i := by simp [A,ha]
  simp [List.range_succ] at init
  by_cases h : n≤12
  · interval_cases n <;> simp only [x,map_sub,map_add,neg_mul,map_neg,coeff_succ_X_mul,coeff_zero_X_mul,coeff_one,coeff_X_pow,numC 2,numC 3,numC 4,numC 5,numC 6,numC 7,numC 8,numC 12,numC 16,numC 20,cA,init,zero_mul,map_zero] <;> norm_num
  · obtain ⟨m,rfl⟩ : ∃ m, n=m+13 := ⟨n-13, by omega⟩
    simp (disch := omega) only [x,map_sub,map_add,neg_mul,map_neg,coeff_succ_X_mul,coeff_one,coeff_X_pow,numC 2,numC 3,numC 4,numC 5,numC 6,numC 7,numC 8,numC 12,numC 16,numC 20,cA,zero_mul,map_zero,if_neg]
    have hr := rec m
    dsimp only [recVal] at hr
    linear_combination -hr
lemma gasketZero : (a 0 : ℤ) = 1 := (actual 0).trans (by decide)
lemma gasketShift : X * PowerSeries.mk delta = (1 - X) * (PowerSeries.mk λ n => (a n : ℤ)) - 1 := by
  rw [sub_mul,one_mul]; apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [coeff_zero_X_mul,gasketZero]
  | succ n => simp [delta,coeff_one]
end Gasket

open Gasket PowerSeries
theorem OMA.solution : type_of% @OMA.S_oeis_a328079.main := by
  have h := genfunc (λ n => count n 65) actual (by decide +kernel) (λ n => recurrence n 65 (by decide))
  apply X_mul_cancel
  rw [mul_left_comm,gasketShift]
  linear_combination h
end
