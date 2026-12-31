import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1
import Mathlib

-- Credit: @Qwert-ly

section
open Classical
open SimpleGraph Finset OMA.S_opg_mapping_planar_graphs_to_odd_cycles
open scoped Topology RealInnerProductSpace
noncomputable section
namespace OddGrid

abbrev Pt := ℤ × ℤ
abbrev D := Pt × Bool
abbrev Plane := ℝ × ℝ

def dst (d : D) : Pt :=
  if d.2 then (d.1.1 + 1, d.1.2) else (d.1.1, d.1.2 + 1)

def Step (x y : Pt) : Prop := ∃ d : D,
  (d.1 = x ∧ dst d = y) ∨ (d.1 = y ∧ dst d = x)

inductive Route (S : Pt → Prop) (x : Pt) : Pt → Prop
  | nil : S x → Route S x x
  | snoc {y z} : Route S x y → Step y z → S z → Route S x z

variable {S T : Pt → Prop} {x y z : Pt}

lemma Route.last (h : Route S x y) : S y := by cases h <;> assumption

lemma Route.trans (h : Route S x y) (g : Route S y z) : Route S x z := by
  induction g with
  | nil => exact h
  | snoc _ e hz ih => exact ih.snoc e hz

lemma Route.rev (h : Route S x y) : Route S y x := by
  induction h with
  | nil hx => exact .nil hx
  | snoc g e hz ih =>
    obtain ⟨d,hd⟩ := e
    exact ((Route.nil hz).snoc ⟨d, hd.symm⟩ g.last).trans ih

lemma Route.mono (h : Route S x y) (g : ∀ p, S p → T p) : Route T x y := by
  induction h with
  | nil hx => exact .nil (g _ hx)
  | snoc _ e hz ih => exact ih.snoc e (g _ hz)

lemma Route.cross (h : Route S x y) (hx : T x) (hy : ¬ T y) :
    ∃ u v, Route (fun p => S p ∧ T p) x u ∧ Step u v ∧ S v ∧ ¬ T v := by
  by_contra ha
  have aux : ∀ w, Route S x w → Route (fun p => S p ∧ T p) x w := by
    intro w hw
    induction hw with
    | nil h0 => exact .nil ⟨h0,hx⟩
    | snoc _ e' hw' ih' =>
      exact ih'.snoc e' ⟨hw',Classical.byContradiction fun hn => ha ⟨_,_,ih',e',hw',hn⟩⟩
  exact hy (aux y h).last.2

def snap (r : ℝ) (p : Plane) : Pt := (⌊p.1 / r⌋, ⌊p.2 / r⌋)
def site (r : ℝ) (p : Pt) : Plane := (p.1 * r, p.2 * r)
def zone (r : ℝ) (K : Set Plane) (p : Pt) : Prop :=
  ∃ q ∈ K, dist (site r p) q < 2*r

lemma snap_close {r : ℝ} (hr : 0 < r) (q : Plane) : dist (site r (snap r q)) q < r := by
  have h (t : ℝ) : |(⌊t/r⌋ : ℝ)*r - t| < r := by
    have h1 := (le_div_iff₀ hr).mp (Int.floor_le (t/r))
    have h2 := (div_lt_iff₀ hr).mp (Int.lt_floor_add_one (t/r))
    rw [abs_lt]
    constructor <;> linarith
  simpa [Prod.dist_eq, Real.dist_eq, site, snap] using And.intro (h q.1) (h q.2)

lemma near_step {r : ℝ} (hr : 0 < r) {a b : ℝ} (h : dist a b < r) :
    ⌊a/r⌋ ≤ ⌊b/r⌋ + 1 ∧ ⌊b/r⌋ ≤ ⌊a/r⌋ + 1 := by
  rw [Real.dist_eq, abs_lt] at h
  have h1 : a/r < b/r + 1 := by
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hr]
    linarith
  have h2 : b/r < a/r + 1 := by
    rw [← sub_lt_iff_lt_add', ← sub_div, div_lt_iff₀ hr]
    linarith
  exact ⟨by simpa using Int.floor_mono h1.le, by simpa using Int.floor_mono h2.le⟩

lemma zone_route {r : ℝ} (hr : 0 < r) {K : Set Plane} (h : IsPreconnected K)
    {p q : Plane} (hp : p ∈ K) (hq : q ∈ K) :
    Route (zone r K) (snap r p) (snap r q) := by
  refine h.induction₂ (fun a b => Route (zone r K) (snap r a) (snap r b)) ?_
    (fun _ _ _ _ _ _ h₁ h₂ => h₁.trans h₂) (fun _ _ _ _ g => g.rev) hp hq
  intro a ha
  filter_upwards [mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds a hr), self_mem_nhdsWithin] with b hb hbK
  have hba := Metric.mem_ball.mp hb
  rw [Prod.dist_eq, max_lt_iff] at hba
  let u := snap r a
  let v := snap r b
  have hu : zone r K u := ⟨a,ha,(snap_close hr a).trans (by linarith)⟩
  have hv : zone r K v := ⟨b,hbK,(snap_close hr b).trans (by linarith)⟩
  have hw : zone r K (v.1,u.2) := by
    refine ⟨a,ha,?_⟩
    have A := snap_close hr a
    have B := snap_close hr b
    rw [Prod.dist_eq, max_lt_iff] at A B ⊢
    exact ⟨(dist_triangle (site r v).1 b.1 a.1).trans_lt (add_lt_add B.1 hba.1 |>.trans_le
      (by linarith)), A.2.trans (by linarith)⟩
  have h₁ : v.1 ≤ u.1 + 1 ∧ u.1 ≤ v.1 + 1 := near_step hr hba.1
  have h₂ : v.2 ≤ u.2 + 1 ∧ u.2 ≤ v.2 + 1 := near_step hr hba.2
  have hu' : Route (zone r K) u (v.1,u.2) := by
    by_cases he : v.1 = u.1
    · rw [he]; exact .nil hu
    refine (Route.nil hu).snoc ?_ hw
    rcases lt_or_gt_of_ne he with he' | he'
    · exact ⟨((v.1,u.2),true),.inr ⟨rfl,Prod.ext (by change v.1 + 1 = u.1; omega) rfl⟩⟩
    · exact ⟨(u,true),.inl ⟨rfl,Prod.ext (by change u.1 + 1 = v.1; omega) rfl⟩⟩
  change Route _ u v
  by_cases he : u.2 = v.2
  · rw [he] at hu'; exact hu'
  refine hu'.snoc ?_ hv
  rcases lt_or_gt_of_ne he with he' | he'
  · exact ⟨((v.1,u.2),false),.inl ⟨rfl,Prod.ext rfl (by change u.2 + 1 = v.2; omega)⟩⟩
  · exact ⟨(v,false),.inr ⟨rfl,Prod.ext rfl (by change v.2 + 1 = u.2; omega)⟩⟩


lemma mesh {I : Type} [Finite I] (K : I → Set Plane) (hc : ∀ i, IsCompact (K i)) :
    ∃ r : ℝ, 0 < r ∧ ∀ i j p, zone r (K i) p → zone r (K j) p →
      ∃ q, q ∈ K i ∧ q ∈ K j := by
  classical
  have : Fintype I := Fintype.ofFinite I
  have sep (u : I × I) : ∃ t : ℝ, 0 < t ∧ ∀ a ∈ K u.1, ∀ b ∈ K u.2, dist a b < t →
      ∃ q, q ∈ K u.1 ∧ q ∈ K u.2 := by
    by_cases he : ∃ q, q ∈ K u.1 ∧ q ∈ K u.2
    · exact ⟨1,one_pos,fun _ _ _ _ _ => he⟩
    by_cases hn : (K u.1 ×ˢ K u.2).Nonempty
    · obtain ⟨w,hw,hmin⟩ := ((hc u.1).prod (hc u.2)).exists_isMinOn hn
        (continuous_fst.dist continuous_snd).continuousOn
      refine ⟨dist w.1 w.2,dist_pos.mpr (fun h => he ⟨w.1,hw.1,h.symm ▸ hw.2⟩),?_⟩
      exact fun a ha b hb h => (not_lt_of_ge (hmin (show (a,b) ∈ K u.1 ×ˢ K u.2 from
        ⟨ha,hb⟩)) h).elim
    exact ⟨1,one_pos,fun a ha b hb _ => (hn ⟨(a,b),ha,hb⟩).elim⟩
  choose t ht hl using sep
  cases isEmpty_or_nonempty (I × I) with
  | inl h => exact ⟨1,one_pos,fun i j => isEmptyElim (i,j)⟩
  | inr h =>
    obtain ⟨u,_,hu⟩ := exists_min_image univ t univ_nonempty
    refine ⟨t u / 4,by have := ht u; positivity,?_⟩
    rintro i j p ⟨a,ha,h₁⟩ ⟨b,hb,h₂⟩
    apply hl (i,j) a ha b hb
    rw [_root_.dist_comm] at h₁
    linarith [hu (i,j) (mem_univ _),dist_triangle a (site (t u / 4) p) b]

variable {V E : Type}

structure Layout (a b : E → V) where
  tag : Pt → V
  root : V → Pt
  link : E → D
  dir : E → Bool
  left : ∀ e, Route (fun p => tag p = a e) (root (a e))
    (if dir e then (link e).1 else dst (link e))
  right : ∀ e, Route (fun p => tag p = b e) (root (b e))
    (if dir e then dst (link e) else (link e).1)

abbrev J := unitInterval
def lo : J := ⟨1/3, by constructor <;> norm_num⟩
def hi : J := ⟨2/3, by constructor <;> norm_num⟩
lemma bounds : (0 : J) < lo ∧ lo < hi ∧ hi < 1 := by
  change (0 : ℝ) < 1/3 ∧ (1 : ℝ)/3 < 2/3 ∧ (2 : ℝ)/3 < 1
  norm_num

lemma makeLayout [Fintype E] [Nonempty V] (a b : E → V) (ab : ∀ e, a e ≠ b e)
    (p : V → Plane) (f : E → C(J,Plane))
    (pf : ∀ e, p (a e) = f e 0) (qf : ∀ e, p (b e) = f e 1)
    (inj : Function.Injective p) (fi : ∀ e, Function.Injective (f e))
    (avoid : ∀ e t, 0 < t → t < 1 → ∀ v, f e t ≠ p v)
    (apart : ∀ e d, e ≠ d → ∀ t u, 0 < t → t < 1 → 0 < u → u < 1 → f e t ≠ f d u) :
    Nonempty (Layout a b) := by
  let L (e : E) := f e '' Set.Icc 0 lo
  let R (e : E) := f e '' Set.Icc hi 1
  let M (e : E) := f e '' Set.Icc lo hi
  let K : E × Option Bool → Set Plane := fun (e,i) =>
    match i with
    | none => M e
    | some true => L e
    | some false => R e
  have kc : ∀ i, IsCompact (K i) := by
    rintro ⟨e,_ | (_ | _)⟩ <;> exact isCompact_Icc.image (f e).continuous
  obtain ⟨r,hr,hm⟩ := mesh K kc
  obtain ⟨h0,h1,h2⟩ := bounds
  let A (v : V) (x : Pt) := ∃ e, (a e = v ∧ zone r (L e) x) ∨ (b e = v ∧ zone r (R e) x)
  let B (e : E) (x : Pt) := zone r (M e) x
  have outer (e : E) (i : Bool) {t : J}
      (ht : t ∈ (if i then Set.Icc 0 lo else Set.Icc hi 1)) :
      f e t = p (if i then a e else b e) ∨ 0 < t ∧ t < 1 := by
    cases i <;> simp only [Bool.false_eq_true, if_false, if_true, Set.mem_Icc] at ht ⊢
    · rcases ht.2.eq_or_lt with he | ht'
      · rw [he]; exact .inl (qf e).symm
      · exact .inr ⟨(h0.trans h1).trans_le ht.1,ht'⟩
    · rcases ht.1.eq_or_lt with he | ht'
      · rw [← he]; exact .inl (pf e).symm
      · exact .inr ⟨ht',ht.2.trans_lt (h1.trans h2)⟩
  have own (v : V) (x : Pt) (h : A v x) :
      ∃ e : E, ∃ i : Bool, v = (if i then a e else b e) ∧ zone r (K (e,some i)) x := by
    rcases h with ⟨e,⟨he,hz⟩ | ⟨he,hz⟩⟩
    · exact ⟨e,true,he.symm,hz⟩
    · exact ⟨e,false,he.symm,hz⟩
  have km (e : E) (i : Bool) : K (e,some i) =
      f e '' (if i then Set.Icc 0 lo else Set.Icc hi 1) := by cases i <;> rfl
  have uniqueA {v w : V} {x : Pt} (hv : A v x) (hw : A w x) : v = w := by
    obtain ⟨e,i,rfl,he⟩ := own _ _ hv
    obtain ⟨d,j,rfl,hd⟩ := own _ _ hw
    obtain ⟨q,hq,hq'⟩ := hm (e,some i) (d,some j) x he hd
    rw [km] at hq hq'
    obtain ⟨t,ht,rfl⟩ := hq
    obtain ⟨u,hu,hu'⟩ := hq'
    by_cases h : d = e
    · subst d
      have := fi e hu'
      subst u
      cases i <;> cases j <;> simp at ht hu ⊢ <;> order
    rcases outer e i ht with hv' | hv' <;> rcases outer d j hu with hw' | hw'
    · exact inj (hv'.symm.trans (hu'.symm.trans hw'))
    · exact (avoid d u hw'.1 hw'.2 _ (hu'.trans hv')).elim
    · exact (avoid e t hv'.1 hv'.2 _ (hu'.symm.trans hw')).elim
    · exact (apart d e h u t hw'.1 hw'.2 hv'.1 hv'.2 hu').elim
  have mid {t : J} (ht : t ∈ Set.Icc lo hi) : 0 < t ∧ t < 1 :=
    ⟨h0.trans_le ht.1,ht.2.trans_lt h2⟩
  have uniqueB {e d : E} {x : Pt} (he : B e x) (hd : B d x) : e = d := by
    obtain ⟨_,⟨t,ht,rfl⟩,u,hu,h⟩ := hm (d,none) (e,none) x hd he
    exact Classical.byContradiction fun hn =>
      apart e d hn u t (mid hu).1 (mid hu).2 (mid ht).1 (mid ht).2 h
  have meet {e : E} {v : V} {x : Pt} (he : B e x) (hv : A v x) : v = a e ∨ v = b e := by
    obtain ⟨d,i,rfl,hd⟩ := own _ _ hv
    obtain ⟨_,⟨t,ht,rfl⟩,hu⟩ := hm (e,none) (d,some i) x he hd
    rw [km] at hu
    obtain ⟨u,hu,h⟩ := hu
    by_cases hd' : d = e
    · subst d; cases i <;> simp
    rcases outer d i hu with g | g
    · exact (avoid e t (mid ht).1 (mid ht).2 _ (h.symm.trans g)).elim
    · exact (apart d e hd' u t g.1 g.2 (mid ht).1 (mid ht).2 h).elim
  let root := fun v => snap r (p v)
  let C (v : V) (x : Pt) := Route (A v) (root v) x
  let tag := fun x => if h : ∃ v, C v x then Classical.choose h else
    if g : ∃ e, B e x then a (Classical.choose g) else Classical.arbitrary V
  have ta {v x} (h : C v x) : tag x = v := by
    have h' : ∃ v, C v x := ⟨v,h⟩
    dsimp only [tag]
    rw [dif_pos h']
    exact uniqueA (Route.last (choose_spec h')) h.last
  have tb {e x} (h : B e x) (h' : ¬ C (b e) x) : tag x = a e := by
    by_cases hx : ∃ v, C v x
    · obtain ⟨v,hv⟩ := hx
      rw [ta hv]
      exact (meet h hv.last).resolve_right (fun he => h' (he ▸ hv))
    have g : ∃ e, B e x := ⟨e,h⟩
    dsimp only [tag]
    rw [dif_neg hx,dif_pos g,uniqueB (choose_spec g) h]
  have star {v x} (h : C v x) : Route (fun y => tag y = v) (root v) x := by
    unfold C at h
    induction h with
    | nil h => exact .nil (ta (v := v) (.nil h))
    | snoc g s hz ih => exact ih.snoc s (ta (g.snoc s hz))
  have path (e : E) : ∃ d : D, ∃ i : Bool,
      Route (fun y => tag y = a e) (root (a e)) (if i then d.1 else dst d) ∧
      Route (fun y => tag y = b e) (root (b e)) (if i then dst d else d.1) := by
    have ca : C (a e) (snap r (f e lo)) := by
      unfold C root
      rw [pf]
      exact (zone_route hr (isPreconnected_Icc.image _ (f e).continuous.continuousOn)
        (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h0.le))
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h0.le))).mono
        (fun _ h => ⟨e,.inl ⟨rfl,h⟩⟩)
    have cb : C (b e) (snap r (f e hi)) := by
      unfold C root
      rw [qf]
      exact (zone_route hr (isPreconnected_Icc.image _ (f e).continuous.continuousOn)
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h2.le))
        (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h2.le))).mono
        (fun _ h => ⟨e,.inr ⟨rfl,h⟩⟩)
    have cm : Route (B e) (snap r (f e lo)) (snap r (f e hi)) :=
      zone_route hr (isPreconnected_Icc.image _ (f e).continuous.continuousOn)
        (Set.mem_image_of_mem _ (Set.left_mem_Icc.mpr h1.le))
        (Set.mem_image_of_mem _ (Set.right_mem_Icc.mpr h1.le))
    obtain ⟨u,v,gu,⟨d,hd⟩,_,hv⟩ := cm.cross (T := fun x => ¬ C (b e) x)
      (fun h => ab e (uniqueA ca.last h.last)) (not_not.mpr cb)
    have ga := (star ca).trans (gu.mono (fun _ g => tb g.1 g.2))
    have gb := star (not_not.mp hv)
    rcases hd with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨d,true,ga,gb⟩
    · exact ⟨d,false,ga,gb⟩
  choose link dir left right using path
  exact ⟨⟨tag,root,link,dir,left,right⟩⟩

-- A finite grid current and its integral on the dual lattice.
variable {A : Type} [AddCommGroup A]

def jump (P Q : Prop) (v : A) : A := (if P then v else 0) - (if Q then v else 0)
def cut (F : Pt → Prop) (d : D) (v : A) := jump (F d.1) (F (dst d)) v

lemma jump_add (p q : Prop) (u v : A) :
    jump p q (u+v) = jump p q u + jump p q v := by
  by_cases hp : p <;> by_cases hq : q <;> simp [jump,hp,hq]
  all_goals abel

lemma jump_neg (p q : Prop) (u : A) : jump p q (-u) = jump q p u := by
  by_cases hp : p <;> by_cases hq : q <;> simp [jump,hp,hq]

def Sends (X : D → A) (x y : Pt) (u : A) : Prop :=
  ∃ S : Finset D, (∀ d ∉ S, X d = 0) ∧ ∀ T : Finset D, S ⊆ T →
    ∀ F : Pt → Prop, ∑ d ∈ T, cut F d (X d) = jump (F x) (F y) u

lemma Sends.join {X Y : D → A} {u : A} (h : Sends X x y u) (g : Sends Y y z u) :
    Sends (X+Y) x z u := by
  obtain ⟨s,hs,hs'⟩ := h
  obtain ⟨t,ht,ht'⟩ := g
  refine ⟨s ∪ t,fun d hd => ?_,fun w hw f => ?_⟩
  · simp only [mem_union,not_or] at hd
    simp [hs d hd.1,ht d hd.2]
  · simp only [Pi.add_apply,cut,jump_add,sum_add_distrib]
    change (∑ d ∈ w, cut f d (X d)) + (∑ d ∈ w, cut f d (Y d)) = _
    rw [hs' w (subset_union_left.trans hw),ht' w (subset_union_right.trans hw)]
    unfold jump
    abel

def pin (d : D) (u : A) (e : D) := if e = d then u else 0

lemma pin_sends (d : D) (b : Bool) (u : A) :
    Sends (pin d (if b then u else -u)) (if b then d.1 else dst d)
      (if b then dst d else d.1) u := by
  refine ⟨{d},fun e he => if_neg (by simpa using he),fun T ht F => ?_⟩
  rw [sum_eq_single_of_mem d (singleton_subset_iff.mp ht)]
  · cases b <;> simp [pin,cut,jump_neg]
  · intro e _ he
    simp [cut,pin,he,jump]

lemma transport {t : Pt → V} {v : V} (h : Route (fun q => t q = v) x y) (u : A) :
    ∃ X, Sends X x y u ∧ ∀ d : D, t d.1 ≠ t (dst d) → X d = 0 := by
  induction h with
  | nil =>
    exact ⟨0,⟨∅,by simp,by simp [cut,jump]⟩,by simp⟩
  | @snoc y z g s hz ih =>
    obtain ⟨X,hX,hX'⟩ := ih
    obtain ⟨d,h⟩ := s
    have hy : t y = v := g.last
    change t z = v at hz
    rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine ⟨_,hX.join (pin_sends d true u),fun e he => ?_⟩
      have hn : e ≠ d := by rintro rfl; exact he (hy.trans hz.symm)
      simp [hX' e he,pin,hn]
    · refine ⟨_,hX.join (pin_sends d false u),fun e he => ?_⟩
      have hn : e ≠ d := by rintro rfl; exact he (hz.trans hy.symm)
      simp [hX' e he,pin,hn]

def faceL (d : D) := d.1
def faceR (d : D) : Pt :=
  if d.2 then (d.1.1,d.1.2-1) else (d.1.1-1,d.1.2)
def curl (L : Pt → A) (d : D) : A :=
  if d.2 then L (faceL d) - L (faceR d) else L (faceR d) - L (faceL d)

lemma sum_pin (s : Finset D) (X : D → A) (hs : ∀ d ∉ s, X d = 0) (d : D) :
    (∑ e ∈ s, if e = d then X e else 0) = X d := by
  rw [sum_ite_eq']
  split
  · rfl
  · exact (hs d (by assumption)).symm

lemma integrate (s : Finset D) (X : D → A) (hs : ∀ d ∉ s, X d = 0)
    (h : ∀ F : Pt → Prop, ∑ d ∈ s, cut F d (X d) = 0) :
    ∃ L : Pt → A, ∀ d, X d = curl L d := by
  let R (p : Pt) (d : D) := if d.2 = true ∧ d.1.1 = p.1 ∧ d.1.2 ≤ p.2 then X d else 0
  let L (p : Pt) := ∑ d ∈ s, R p d
  refine ⟨L,?_⟩
  rintro ⟨⟨i,j⟩,_ | _⟩
  · let F := fun p : Pt => p.1 = i ∧ p.2 ≤ j
    have eq (d : D) : cut F d (X d) = R (i,j) d - R (i-1,j) d +
        (if d = ((i,j),false) then X d else 0) := by
      rcases d with ⟨⟨a,b⟩,_ | _⟩ <;>
        simp [cut,jump,F,R,dst,Prod.mk.injEq] <;>
        split_ifs <;> first | omega | abel
    have g := h F
    simp_rw [eq] at g
    rw [sum_add_distrib,sum_sub_distrib,sum_pin s X hs] at g
    change X ((i,j),false) = L (i-1,j) - L (i,j)
    apply eq_sub_iff_add_eq.mpr
    apply sub_eq_zero.mp
    unfold L
    (convert g using 1; abel)
  · have eq (d : D) : R (i,j) d - R (i,j-1) d =
        if d = ((i,j),true) then X d else 0 := by
      rcases d with ⟨⟨a,b⟩,_ | _⟩ <;> simp [R,Prod.mk.injEq]
      all_goals (split_ifs <;> first | omega | abel)
    change X ((i,j),true) = L (i,j) - L (i,j-1)
    unfold L
    rw [← sum_sub_distrib]
    simp_rw [eq]
    exact (sum_pin s X hs _).symm


lemma curl_closed (s : Finset D) (L : Pt → A) (hs : ∀ d ∉ s, curl L d = 0)
    (F : Pt → Prop) : ∑ d ∈ s, cut F d (curl L d) = 0 := by
  let Y := curl L
  have localSum (p : Pt) : ∑ d ∈ s, cut (· = p) d (Y d) = 0 := by
    rcases p with ⟨i,j⟩
    have eq (d : D) : cut (· = (i,j)) d (Y d) =
        (if d = ((i,j),true) then Y d else 0) +
        (if d = ((i,j),false) then Y d else 0) -
        (if d = ((i-1,j),true) then Y d else 0) -
        (if d = ((i,j-1),false) then Y d else 0) := by
      rcases d with ⟨⟨a,b⟩,_ | _⟩ <;>
        simp [cut,jump,dst,Prod.mk.injEq,eq_sub_iff_add_eq]
    simp_rw [eq]
    simp only [sum_sub_distrib,sum_add_distrib,sum_pin s Y hs]
    simp [Y,curl,faceL,faceR]
  let P := s.image Prod.fst ∪ s.image dst
  have expansion (d : D) (hd : d ∈ s) :
      cut F d (Y d) = ∑ p ∈ P, if F p then cut (· = p) d (Y d) else 0 := by
    have h₁ : d.1 ∈ P := mem_union_left _ (mem_image_of_mem _ hd)
    have h₂ : dst d ∈ P := mem_union_right _ (mem_image_of_mem _ hd)
    have hne : dst d ≠ d.1 := by
      rcases d with ⟨⟨i,j⟩,b⟩
      cases b <;> simp [dst]
    have hcut1 : cut (· = d.1) d (Y d) = Y d := by
      simp [cut, jump, hne]
    have hcut2 : cut (· = dst d) d (Y d) = -Y d := by
      simp [cut, jump, Ne.symm hne]
    let f : Pt → A := fun p => if F p then cut (· = p) d (Y d) else 0
    have hpair : ({d.1, dst d} : Finset Pt) ⊆ P := by
      intro p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact h₁
      · rw [mem_singleton.mp hp]; exact h₂
    have hzero : ∀ p ∈ P, p ∉ ({d.1, dst d} : Finset Pt) → f p = 0 := by
      intro p _ hnot
      have hp1 : p ≠ d.1 := fun h => hnot (by simp [h])
      have hp2 : p ≠ dst d := fun h => hnot (by simp [h])
      have hc : cut (· = p) d (Y d) = 0 := by
        simp [cut, jump, Ne.symm hp1, Ne.symm hp2]
      simp [f, hc]
    have hsum : (∑ p ∈ P, f p) = f d.1 + f (dst d) := by
      rw [← Finset.sum_subset hpair hzero]
      rw [Finset.sum_pair hne.symm]
    calc
      cut F d (Y d) = (if F d.1 then Y d else 0) - (if F (dst d) then Y d else 0) := rfl
      _ = f d.1 + f (dst d) := by
        simp only [f, hcut1, hcut2]
        by_cases h1 : F d.1 <;> by_cases h2 : F (dst d) <;> simp [h1, h2]
      _ = ∑ p ∈ P, f p := hsum.symm
      _ = ∑ p ∈ P, if F p then cut (· = p) d (Y d) else 0 := rfl
  change ∑ d ∈ s, cut F d (Y d) = 0
  rw [sum_congr rfl expansion,sum_comm]
  apply sum_eq_zero
  intro p _
  by_cases hp : F p <;> simp [hp,localSum]

variable [Fintype E] {a b : E → V}

def ClosedNet (a b : E → V) (w : E → A) :=
  ∀ F : V → Prop, ∑ e, jump (F (a e)) (F (b e)) (w e) = 0

lemma faces (l : Layout a b) (ab : ∀ e, a e ≠ b e)
    (inj : ∀ e f, s(a e,b e) = s(a f,b f) → e = f)
    (w : E → A) (hw : ClosedNet a b w) :
    ∃ U W : E → A, (∀ e, w e = U e - W e) ∧
      ∀ f : A → ℝ, ClosedNet a b (fun e => f (U e) - f (W e)) := by
  have tags (e : E) : (if l.dir e then l.tag (l.link e).1 else l.tag (dst (l.link e))) = a e ∧
      (if l.dir e then l.tag (dst (l.link e)) else l.tag (l.link e).1) = b e := by
    have h : l.tag (if l.dir e then (l.link e).1 else dst (l.link e)) = a e :=
      (l.left e).last
    have g : l.tag (if l.dir e then dst (l.link e) else (l.link e).1) = b e :=
      (l.right e).last
    cases hd : l.dir e <;> simp [hd] at h g ⊢ <;> exact ⟨h,g⟩
  have pair (e : E) : s(a e,b e) = s(l.tag (l.link e).1,l.tag (dst (l.link e))) := by
    rw [← (tags e).1,← (tags e).2]
    cases l.dir e
    · exact Sym2.eq_swap
    · rfl
  have distinct (e : E) : l.tag (l.link e).1 ≠ l.tag (dst (l.link e)) := by
    intro he
    apply ab e
    rw [← (tags e).1,← (tags e).2,he]
  have li : Function.Injective l.link := by
    intro e f h
    apply inj
    rw [pair,pair f,h]
  have lift (e : E) : ∃ X, Sends X (l.root (a e)) (l.root (b e)) (w e) ∧
      ∀ d : D, l.tag d.1 ≠ l.tag (dst d) →
        X d = pin (l.link e) (if l.dir e then w e else -w e) d := by
    obtain ⟨P,hP,hP'⟩ := transport (l.left e) (w e)
    obtain ⟨Q,hQ,hQ'⟩ := transport (l.right e).rev (w e)
    refine ⟨_,(hP.join (pin_sends (l.link e) (l.dir e) (w e))).join hQ,fun d hd => ?_⟩
    simp [hP' d hd,hQ' d hd]
  choose X hX hpin using lift
  unfold Sends at hX
  choose S hS hcut using hX
  let Y := fun d => ∑ e, X e d
  let s := (univ.biUnion S) ∪ univ.image l.link
  have hs : ∀ d ∉ s, Y d = 0 := by
    intro d hd
    exact sum_eq_zero fun e he => hS e d (fun h =>
      hd (mem_union_left _ (mem_biUnion.mpr ⟨e,he,h⟩)))
  have cy (F : Pt → Prop) : ∑ d ∈ s, cut F d (Y d) = 0 := by
    have eq (d : D) : cut F d (Y d) = ∑ e, cut F d (X e d) := by
      by_cases h : F d.1 <;> by_cases g : F (dst d) <;>
        simp [cut,jump,h,g,Y,sum_neg_distrib]
    simp_rw [eq]
    rw [sum_comm]
    refine (sum_congr rfl ?_).trans (hw (fun v => F (l.root v)))
    intro e he
    exact hcut e s (fun d hd => mem_union_left _ (mem_biUnion.mpr ⟨e,he,hd⟩)) F
  obtain ⟨L,hL⟩ := integrate s Y hs cy
  have hy (e : E) : curl L (l.link e) = if l.dir e then w e else -w e := by
    rw [← hL]
    unfold Y
    rw [sum_eq_single e]
    · rw [hpin e _ (distinct e)]; simp [pin]
    · intro f _ h
      rw [hpin f _ (distinct e)]
      exact if_neg (fun g => h (li g.symm))
    · simp
  let U := fun e => if (l.link e).2 = l.dir e then L (faceL (l.link e)) else L (faceR (l.link e))
  let W := fun e => if (l.link e).2 = l.dir e then L (faceR (l.link e)) else L (faceL (l.link e))
  refine ⟨U,W,fun e => ?_,fun f F => ?_⟩
  · have h := hy e
    cases h₁ : (l.link e).2 <;> cases h₂ : l.dir e <;>
      simp [U,W,curl,h₁,h₂] at h ⊢ <;>
      first | exact h.symm | (apply neg_injective; rw [← h]; abel)
  let Z := curl (f ∘ L)
  have zero (d : D) (hd : Y d = 0) : Z d = 0 := by
    rw [hL] at hd
    unfold Z curl
    unfold curl at hd
    split at hd <;> simp [sub_eq_zero.mp hd]
  have cc := curl_closed s (f ∘ L) (fun d hd => zero d (hs d hd)) (F ∘ l.tag)
  have eq (e : E) : jump (F (a e)) (F (b e)) (f (U e) - f (W e)) =
      cut (F ∘ l.tag) (l.link e) (Z (l.link e)) := by
    rw [← (tags e).1,← (tags e).2]
    cases h₁ : (l.link e).2 <;> cases h₂ : l.dir e <;>
      simp [cut,Z,curl,U,W,h₁,h₂] <;>
      unfold jump <;> split_ifs <;> abel
  simp_rw [eq]
  rw [← sum_image (f := fun d => cut (F ∘ l.tag) d (Z d)) li.injOn]
  refine (sum_subset (show univ.image l.link ⊆ s from subset_union_right) ?_).trans cc
  intro d _ hd
  by_cases he : l.tag d.1 = l.tag (dst d)
  · simp [cut,jump,he]
  have hz : Y d = 0 := by
    apply sum_eq_zero
    intro e he'
    rw [hpin e d he]
    exact if_neg (fun g => hd (mem_image.mpr ⟨e,he',g.symm⟩))
  simp [zero d hz,cut,jump]


lemma support_bound {G : SimpleGraph V} {g : ℕ}
    (hg : ∀ v (w : G.Walk v v), w.IsCycle → g ≤ w.length)
    (adj : ∀ e, G.Adj (a e) (b e))
    (inj : ∀ e f, s(a e,b e) = s(a f,b f) → e = f)
    (c : E → ℝ) (hc : ClosedNet a b c) (hn : ∃ e, c e ≠ 0) :
    g ≤ (univ.filter fun e => c e ≠ 0).card := by
  let s := univ.filter fun e => c e ≠ 0
  let pair := fun e => s(a e,b e)
  let T := s.image pair
  let H := fromEdgeSet (T : Set (Sym2 V))
  have sub : H ≤ G := by
    intro u v h
    have h' := ((fromEdgeSet_adj (T : Set (Sym2 V))).mp h).1
    rw [Finset.mem_coe, Finset.mem_image] at h'
    obtain ⟨e,_,he⟩ := h'
    exact (mem_edgeSet G).mp (he ▸ ((mem_edgeSet G).mpr (adj e) : pair e ∈ G.edgeSet))
  have ha (e : E) (he : c e ≠ 0) : H.Adj (a e) (b e) :=
    (fromEdgeSet_adj (T : Set (Sym2 V))).mpr
      ⟨mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,he⟩,rfl⟩,(adj e).ne⟩
  obtain ⟨e,he⟩ := hn
  let D' := H.deleteEdges {pair e}
  have hr : D'.Reachable (a e) (b e) := by
    by_contra h
    let F := D'.Reachable (a e)
    have eq := hc F
    rw [sum_eq_single e] at eq
    · have h1 : F (a e) := Reachable.refl _
      have h2 : ¬ F (b e) := h
      exact he (by simpa [jump,h1,h2] using eq)
    · intro f _ hf
      by_cases hz : c f = 0
      · simp [jump,hz]
      have h' : D'.Adj (a f) (b f) :=
        deleteEdges_adj.mpr ⟨ha f hz,fun hfe => hf (inj f e hfe)⟩
      have iff' : F (a f) ↔ F (b f) :=
        ⟨fun g => g.trans h'.reachable,fun g => g.trans h'.symm.reachable⟩
      simp [jump,iff']
    · simp
  obtain ⟨v,w,hw,_⟩ := adj_and_reachable_delete_edges_iff_exists_cycle.mp ⟨ha e he,hr⟩
  have hle : w.edges.toFinset ⊆ T := by
    intro d hd
    have h := w.edges_subset_edgeSet (List.mem_toFinset.mp hd)
    unfold H at h
    rw [edgeSet_fromEdgeSet] at h
    exact h.1
  calc
    g ≤ (w.mapLe sub).length := hg _ _ ((Walk.isCycle_mapLe sub).mpr hw)
    _ = w.edges.toFinset.card := by
      rw [Walk.length_mapLe,List.toFinset_card_of_nodup hw.edges_nodup,Walk.length_edges]
    _ ≤ T.card := card_le_card hle
    _ ≤ s.card := card_image_le

lemma rank_bound {G : SimpleGraph V} {g : ℕ}
    (hg : ∀ v (w : G.Walk v v), w.IsCycle → g ≤ w.length)
    (adj : ∀ e, G.Adj (a e) (b e))
    (inj : ∀ e f, s(a e,b e) = s(a f,b f) → e = f)
    (l : Layout a b) (P : Matrix E E ℝ) (hp : ClosedNet a b P.row)
    (s : Finset E) (hs : ∀ e ∉ s, P.row e = 0) :
    g * P.rank ≤ 2 * s.card := by
  obtain ⟨U,W,he,hf⟩ := faces l (fun e => (adj e).ne) inj P.row hp
  let t := univ.filter fun e => U e ≠ W e
  let B := t.image U ∪ t.image W
  have ts : t ⊆ s := by
    intro e h
    by_contra hn
    exact (mem_filter.mp h).2 (sub_eq_zero.mp ((he e).symm.trans (hs e hn)))
  have rk : P.rank ≤ B.card := by
    rw [Matrix.rank_eq_finrank_span_row]
    refine (Submodule.finrank_mono (Submodule.span_le.mpr ?_)).trans
      (finrank_span_finset_le_card (R := ℝ) B)
    rintro _ ⟨e,rfl⟩
    rw [he]
    by_cases hn : U e = W e
    · rw [hn, sub_self]; exact Submodule.zero_mem _
    have h : e ∈ t := mem_filter.mpr ⟨mem_univ _,hn⟩
    exact Submodule.sub_mem _ (Submodule.subset_span (mem_union_left _ (mem_image_of_mem _ h) :
      U e ∈ B)) (Submodule.subset_span (mem_union_right _ (mem_image_of_mem _ h) : W e ∈ B))
  let hit (q : E → ℝ) (e : E) := (if U e = q then 1 else 0 : ℕ) +
    (if W e = q then 1 else 0)
  have low (q) (hq : q ∈ B) : g ≤ ∑ e ∈ t, hit q e := by
    let f (x : E → ℝ) : ℝ := if x = q then 1 else 0
    let c := fun e => f (U e) - f (W e)
    have nz : ∃ e, c e ≠ 0 := by
      rcases mem_union.mp hq with hu | hw
      · obtain ⟨e,ht,rfl⟩ := mem_image.mp hu
        exact ⟨e,by simp [c,f,Ne.symm (mem_filter.mp ht).2]⟩
      · obtain ⟨e,ht,rfl⟩ := mem_image.mp hw
        exact ⟨e,by simp [c,f,(mem_filter.mp ht).2]⟩
    let r := univ.filter fun e => c e ≠ 0
    have rt : r ⊆ t := by
      intro e h
      exact mem_filter.mpr ⟨mem_univ _,fun h' => (mem_filter.mp h).2 (by simp [c,h'])⟩
    calc
      g ≤ r.card := support_bound hg adj inj c (hf f) nz
      _ = ∑ _e ∈ r, 1 := by simp
      _ ≤ ∑ e ∈ r, hit q e := by
        apply sum_le_sum
        intro e h
        have hn := (mem_filter.mp h).2
        by_cases hu : U e = q
        · simp [hit,hu]
        by_cases hw : W e = q
        · simp [hit,hw]
        exact (hn (by simp [c,f,hu,hw])).elim
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg rt (fun _ _ _ => Nat.zero_le _)
  calc
    g * P.rank ≤ g * B.card := Nat.mul_le_mul_left _ rk
    _ = ∑ _q ∈ B, g := by simp [mul_comm]
    _ ≤ ∑ q ∈ B, ∑ e ∈ t, hit q e := sum_le_sum low
    _ = ∑ e ∈ t, ∑ q ∈ B, hit q e := sum_comm
    _ ≤ ∑ _e ∈ t, 2 := by
      apply sum_le_sum
      intro e he'
      have h₁ : U e ∈ B := mem_union_left _ (mem_image_of_mem _ he')
      have h₂ : W e ∈ B := mem_union_right _ (mem_image_of_mem _ he')
      simp [hit,sum_add_distrib,h₁,h₂]
    _ = 2 * t.card := by simp [mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card ts)

-- Weighted least squares on vertex differences.
def grad (a b : E → V) (u : V → ℝ) (e : E) := u (a e) - u (b e)
def unit (i j : E) : ℝ := if j = i then 1 else 0
def cost (a b : E → V) (w : E → ℝ) (i : E) (u : V → ℝ) :=
  ∑ e, w e * (unit i e - grad a b u e)^2


lemma leastSq (a b : E → V) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (i : E) :
    ∃ u : V → ℝ, ∀ v : V → ℝ,
      ∑ j, w j * (unit i j - grad a b u j) * grad a b v j = 0 := by
  let T : (V → ℝ) →ₗ[ℝ] EuclideanSpace ℝ E :=
    { toFun := fun v => WithLp.toLp 2 (fun j => Real.sqrt (w j) * grad a b v j)
      map_add' := by intro u v; ext j; simp [grad]; ring
      map_smul' := by intro c v; ext j; simp [grad]; ring }
  let x : EuclideanSpace ℝ E := WithLp.toLp 2 (fun j => Real.sqrt (w j) * unit i j)
  obtain ⟨_,⟨u,rfl⟩,ho⟩ :=
    Submodule.HasOrthogonalProjection.exists_orthogonal (K := LinearMap.range T) x
  refine ⟨u,fun v => ?_⟩
  have eq := (Submodule.mem_orthogonal (LinearMap.range T) _).mp ho (T v) ⟨v,rfl⟩
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct] at eq
  refine (sum_congr rfl ?_).trans eq
  intro j _
  (simp [T,x]; linear_combination -(unit i j - grad a b u j) * grad a b v j * Real.sq_sqrt (hw j))

lemma no_bad {G : SimpleGraph V} {n : ℕ}
    (hg : ∀ v (w : G.Walk v v), w.IsCycle → 2*n+1 ≤ w.length)
    (adj : ∀ e, G.Adj (a e) (b e))
    (inj : ∀ e f, s(a e,b e) = s(a f,b f) → e = f)
    (l : Layout a b) (w : E → ℝ) (hw : ∀ i, 0 ≤ w i) (hn : ∑ i, w i = 1)
    (bad : ∀ i u, w i ≤ (n : ℝ) * cost a b w i u) : False := by
  choose u hu using leastSq a b w hw
  let R (i j : E) := unit i j - grad a b (u i) j
  have dot (i j : E) : ∑ k, w k * R i k * R j k = w j * R i j := by
    calc
      _ = ∑ k, (w k * R i k * unit j k - w k * R i k * grad a b (u j) k) :=
        sum_congr rfl fun _ _ => mul_sub _ _ _
      _ = _ := by
        rw [sum_sub_distrib,show (∑ k, w k * R i k * grad a b (u j) k) = 0 from hu i (u j)]
        simp [unit,mul_ite]
  have sym (i j : E) : w j * R i j = w i * R j i := by
    rw [← dot i j,← dot j i]
    exact sum_congr rfl fun _ _ => by ring
  let P : Matrix E E ℝ := Matrix.of fun i j => if w j = 0 then 0 else R i j
  have orth (j : E) (v : V → ℝ) : ∑ i, P i j * grad a b v i = 0 := by
    by_cases hj : w j = 0
    · simp [P,hj]
    apply mul_left_cancel₀ hj
    rw [mul_zero,mul_sum]
    refine (sum_congr rfl ?_).trans (hu j v)
    intro i _
    rw [← mul_assoc,show P i j = R i j by simp [P,hj],sym]
  have net : ClosedNet a b P.row := by
    intro F
    funext j
    rw [Finset.sum_apply]
    refine (sum_congr rfl ?_).trans (orth j (fun v => if F v then 1 else 0))
    intro i _
    by_cases h : F (a i) <;> by_cases g : F (b i) <;> simp [jump,h,g,grad,Matrix.row]
  have p0 (i : E) (hi : w i = 0) : P.row i = 0 := by
    funext j
    change P i j = 0
    by_cases hj : w j = 0
    · simp [P,hj]
    have h := sym i j
    rw [hi,zero_mul] at h
    simp [P,hj,(mul_eq_zero.mp h).resolve_left hj]
  have idem : P * P = P := by
    ext i j
    rw [Matrix.mul_apply]
    calc
      _ = ∑ k, (P k j * unit i k - P k j * grad a b (u i) k) := by
        apply sum_congr rfl
        intro k _
        by_cases hk : w k = 0
        · have hz : P k j = 0 := congrFun (p0 k hk) j
          simp [hz]
        rw [show P i k = R i k by simp [P,hk],mul_comm,← mul_sub]
      _ = _ := by rw [sum_sub_distrib,orth]; simp [unit,mul_ite]
  have idlin : IsIdempotentElem P.toLin' := by
    change P.toLin'.comp P.toLin' = P.toLin'
    rw [← Matrix.toLin'_mul,idem]
  have tr : ∑ i, P i i = (P.rank : ℝ) := by
    change P.trace = _
    rw [← Matrix.trace_toLin'_eq,(LinearMap.IsIdempotentElem.isProj_range _ idlin).trace,Matrix.toLin'_apply',Matrix.rank]
  let s := univ.filter fun i => w i ≠ 0
  have out (i : E) (hi : i ∉ s) : P.row i = 0 := p0 i (by simpa [s] using hi)
  have bound := rank_bound hg adj inj l P net s out
  have diag (i : E) (hi : i ∈ s) : 1 ≤ (n : ℝ) * P i i := by
    have hne := (mem_filter.mp hi).2
    have eq : cost a b w i (u i) = w i * R i i := by
      rw [← dot]
      exact sum_congr rfl fun k _ => by dsimp [R]; ring
    apply le_of_mul_le_mul_left _ (lt_of_le_of_ne (hw i) (Ne.symm hne))
    rw [mul_one,show P i i = R i i by simp [P,hne],mul_left_comm,← eq]
    exact bad i (u i)
  have hcard : (s.card : ℝ) ≤ (n : ℝ) * P.rank := by
    rw [← tr,mul_sum]
    rw [← sum_subset (subset_univ s) (f := fun i => (n : ℝ) * P i i)
      (fun i _ hi => by rw [show P i i = 0 from congrFun (out i hi) i,mul_zero])]
    simpa using sum_le_sum diag
  have hc : s.card ≤ n * P.rank := by exact_mod_cast hcard
  have hs : 0 < s.card := by
    by_contra! hz
    have hzero : ∀ i, w i = 0 := by
      intro i
      by_contra h
      exact (not_lt_of_ge hz) (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    simp [hzero] at hn
  rw [add_mul,one_mul,mul_assoc] at bound
  have : 0 < P.rank := Nat.pos_of_ne_zero fun h => by
    rw [h, mul_zero] at hc
    omega
  omega


-- Minimize a common slack over the simplex. A loose constraint could be
-- tightened by increasing its own weight, then normalizing all weights.
lemma weights [Nonempty E] (a b : E → V) (n : ℕ)
    (ob : ∀ w : E → ℝ, (∀ i, 0 ≤ w i) → ∑ i, w i = 1 →
      (∀ i u, w i ≤ (n : ℝ) * cost a b w i u) → False) :
    ∃ w : E → ℝ, (∀ i, 0 < w i) ∧ ∀ i, ∃ u, (n : ℝ) * cost a b w i u < w i := by
  let K : Set (ℝ × (E → ℝ)) := {p | p ∈ Set.Icc 0 1 ∧ ∑ i, p.2 i = 1 ∧
    ∀ i u, p.2 i ≤ p.1 + (n : ℝ) * cost a b p.2 i u}
  have ck : IsCompact K := by
    have hc : IsClosed {p : ℝ × (E → ℝ) | ∀ i u, p.2 i ≤ p.1 + (n : ℝ) * cost a b p.2 i u} := by
      simp only [Set.ofPred_forall]
      apply isClosed_iInter
      intro i
      apply isClosed_iInter
      intro u
      unfold cost
      apply isClosed_le <;> fun_prop
    have he : IsClosed {p : ℝ × (E → ℝ) | ∑ i, p.2 i = 1} :=
      isClosed_eq (by fun_prop) continuous_const
    exact isCompact_Icc.inter_right (he.inter hc)
  have mk (t : ℝ) (w : E → ℝ) (ht : 0 ≤ t) (ht' : t ≤ 1)
      (hw : ∀ i, 0 ≤ w i) (hs : ∑ i, w i = 1)
      (h : ∀ i u, w i ≤ t + (n : ℝ) * cost a b w i u) : (t,w) ∈ K := by
    refine ⟨⟨⟨ht,hw⟩,⟨ht',?_⟩⟩,hs,h⟩
    intro i
    exact (single_le_sum (f := w) (fun j _ => hw j) (mem_univ i)).trans_eq hs
  have hn : K.Nonempty := by
    let e := Classical.arbitrary E
    have hu : ∀ i, 0 ≤ unit e i := by intro i; unfold unit; split <;> norm_num
    refine ⟨_,mk 1 (unit e) zero_le_one le_rfl hu (by simp [unit]) ?_⟩
    intro i u
    have h : 0 ≤ cost a b (unit e) i u :=
      sum_nonneg fun j _ => mul_nonneg (hu j) (sq_nonneg _)
    exact (show unit e i ≤ 1 by unfold unit; split <;> norm_num).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨⟨t,w⟩,⟨hbox,hs,h⟩,hmin⟩ := ck.exists_isMinOn hn continuous_fst.continuousOn
  change ∑ i, w i = 1 at hs
  change ∀ i u, w i ≤ t + (n : ℝ) * cost a b w i u at h
  have hw : ∀ i, 0 ≤ w i := hbox.1.2
  have ht : 0 < t := by
    by_contra! ht
    exact ob w hw hs fun i u => by linarith [h i u]
  have strict (i : E) : ∃ u, (n : ℝ) * cost a b w i u < w i := by
    by_contra! hb
    let d := 1 + t
    have hd : 0 < d := by unfold d; positivity
    let q := fun j => (w j + t * unit i j) / d
    have hq (j) : 0 ≤ q j := by
      have hu : 0 ≤ unit i j := by unfold unit; split <;> norm_num
      exact div_nonneg (add_nonneg (hw j) (mul_nonneg ht.le hu)) hd.le
    have hsum : ∑ j, q j = 1 := by
      unfold q
      rw [← sum_div,sum_add_distrib,hs,← mul_sum]
      simp only [unit,sum_ite_eq',mem_univ,if_true,mul_one]
      exact div_self hd.ne'
    have hsmall : t / d < t := (div_lt_iff₀ hd).mpr (by dsimp [d]; nlinarith)
    have hmem : (t/d,q) ∈ K := by
      refine mk _ _ (by positivity) (hsmall.le.trans hbox.2.1) hq hsum ?_
      intro j u
      have hcost : cost a b w j u ≤ cost a b q j u * d := by
        unfold cost
        rw [sum_mul]
        apply sum_le_sum
        intro k _
        rw [mul_right_comm (q k),show q k * d = w k + t * unit i k from div_mul_cancel₀ _ hd.ne']
        have hunit : 0 ≤ unit i k := by unfold unit; split <;> norm_num
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)
      have he := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) n)
      change (w j + t * unit i j) / d ≤ t / d + (n : ℝ) * cost a b q j u
      rw [div_le_iff₀ hd,add_mul,div_mul_cancel₀ _ hd.ne']
      by_cases hj : j = i
      · subst j; rw [show unit i i = 1 by simp [unit]]; linarith [hb u]
      · rw [show unit i j = 0 from if_neg hj]; linarith [h j u]
    exact (not_lt_of_ge (show t ≤ t/d from hmin hmem)) hsmall
  refine ⟨w,fun i => ?_,strict⟩
  obtain ⟨u,hlt⟩ := strict i
  exact lt_of_le_of_lt (mul_nonneg (Nat.cast_nonneg _)
    (sum_nonneg fun j _ => mul_nonneg (hw j) (sq_nonneg _))) hlt


def gap (x : ℝ) := |x - (round x : ℝ)|

lemma cont_gap : Continuous gap := by
  have h (x y : ℝ) : gap x ≤ |x-y| + gap y := by
    refine (round_le x (round y)).trans ?_
    simpa [gap] using abs_sub_le x y (round y : ℝ)
  suffices hg : LipschitzWith 1 gap from hg.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  have g := h y x
  rw [abs_sub_comm y x] at g
  constructor <;> linarith [h x y]

def err (a b : E → V) (x : V → ℝ) (z : E → ℤ) (e : E) : ℝ :=
  grad a b x e - 1/2 - z e

lemma minimum [Fintype V] (a b : E → V) (w : E → ℝ) (hw : ∀ i, 0 < w i) :
    ∃ x z, ∀ y t, ∑ e, w e * (err a b x z e)^2 ≤ ∑ e, w e * (err a b y t e)^2 := by
  let H := fun x : V → ℝ => ∑ e, w e * gap (grad a b x e - 1/2)^2
  have ch : Continuous H := by
    unfold H grad
    exact continuous_finsetSum _ fun i _ =>
      continuous_const.mul ((cont_gap.comp (by fun_prop)).pow 2)
  obtain ⟨x,_,hx⟩ := (isCompact_Icc (a := (0 : V → ℝ)) (b := 1)).exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) ch.continuousOn
  refine ⟨x,fun e => round (grad a b x e - 1/2),fun y t => ?_⟩
  let y' : V → ℝ := fun v => y v - ⌊y v⌋
  have hy : y' ∈ Set.Icc (0 : V → ℝ) 1 := by
    constructor
    · exact fun v => sub_nonneg.mpr (Int.floor_le _)
    · intro v
      change y v - (⌊y v⌋ : ℝ) ≤ 1
      linarith [Int.lt_floor_add_one (y v)]
  have hh : H x ≤ H y' := hx hy
  have eq : (∑ e, w e * (err a b x (fun i => round (grad a b x i - 1/2)) e)^2) = H x := by
    simp [err,H,gap,sq_abs]
  rw [eq]
  refine hh.trans (sum_le_sum fun e _ => mul_le_mul_of_nonneg_left ?_ (hw e).le)
  let k := t e - ⌊y (a e)⌋ + ⌊y (b e)⌋
  have hk : grad a b y' e - 1/2 - k = err a b y t e := by
    dsimp [err,grad,y',k]
    push_cast
    simp only [Int.fract]
    ring
  rw [← hk,← sq_abs (grad a b y' e - 1/2 - k)]
  exact pow_le_pow_left₀ (abs_nonneg _) (round_le _ k) _

lemma close_to_half [Fintype V] (a b : E → V) (n : ℕ) (w : E → ℝ) (hw : ∀ i, 0 < w i)
    (hu : ∀ i, ∃ u, (n : ℝ) * cost a b w i u < w i) :
    ∃ x z, ∀ i, |2 * (n : ℝ) * err a b x z i| < 1 := by
  obtain ⟨x,z,hmin⟩ := minimum a b w hw
  let r := err a b x z
  have expand (y : V → ℝ) (t : E → ℤ) (q : E → ℝ)
      (hq : ∀ e, err a b y t e = r e + q e) :
      0 ≤ (∑ e, w e * (q e)^2) + 2 * ∑ e, w e * r e * q e := by
    have h := sub_nonneg.mpr (hmin y t)
    refine h.trans_eq ?_
    rw [← sum_sub_distrib,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    rw [hq]
    dsimp [r]
    ring
  refine ⟨x,z,fun i => ?_⟩
  obtain ⟨u,hs⟩ := hu i
  let g := grad a b u
  have ortho : ∑ e, w e * r e * g e = 0 := by
    have eq (c : ℝ) : 0 ≤ (∑ e, w e * (g e)^2) * (c*c) +
        (2 * ∑ e, w e * r e * g e) * c + 0 := by
      have h := expand (fun v => x v + c * u v) z (fun e => c * g e)
        (by intro e; dsimp [r,g,err,grad]; ring)
      refine h.trans_eq ?_
      rw [add_zero,mul_assoc (2 : ℝ),sum_mul,sum_mul]
      congr 1
      · exact sum_congr rfl fun _ _ => by ring
      · congr 1
        exact sum_congr rfl fun _ _ => by ring
    have h := discrim_le_zero eq
    unfold discrim at h
    nlinarith
  have step (m : ℤ) :
      0 ≤ (m : ℝ)^2 * cost a b w i u - 2 * m * (w i * r i) := by
    have h := expand (fun v => x v + m * u v) (fun e => z e + if e = i then m else 0)
      (fun e => (m : ℝ) * (g e - unit i e)) (by
        intro e
        dsimp [err,r,g,grad,unit]
        split_ifs <;> push_cast <;> ring)
    have h₁ : (∑ e, w e * ((m : ℝ) * (g e - unit i e))^2) =
        (m : ℝ)^2 * cost a b w i u := by
      unfold cost
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by dsimp [g]; ring
    have h₂ : (∑ e, w e * r e * ((m : ℝ) * (g e - unit i e))) =
        (m : ℝ) * ((∑ e, w e * r e * g e) - ∑ e, w e * r e * unit i e) := by
      rw [← sum_sub_distrib,mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [h₁,h₂,ortho] at h
    simp only [unit,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,if_true] at h
    linarith
  have h₁ := step 1
  have h₂ := step (-1)
  norm_num at h₁ h₂
  change |2 * (n : ℝ) * r i| < 1
  rw [abs_lt]
  constructor <;> apply lt_of_mul_lt_mul_left _ (hw i).le <;>
    linarith [mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) n)]

open scoped Fin.CommRing

lemma rounding (k : ℕ) (hk : 1 ≤ k) (x y : ℝ) (z : ℤ)
    (h : |2 * (↑(2*k+1 : ℕ) : ℝ) * (x-y-1/2-z)| < 1) :
    (cycleGraph (2*k+1)).Adj
      (2 * (⌊(↑(2*k+1 : ℕ) : ℝ) * x⌋ : Fin (2*k+1)))
      (2 * (⌊(↑(2*k+1 : ℕ) : ℝ) * y⌋ : Fin (2*k+1))) := by
  let n := 2*k+1
  have : NeZero n := ⟨by dsimp [n]; omega⟩
  let i := ⌊(n : ℝ) * x⌋
  let j := ⌊(n : ℝ) * y⌋
  have h₁ : (i : ℝ) ≤ (n : ℝ) * x := Int.floor_le _
  have h₂ : (n : ℝ) * x < (i : ℝ) + 1 := Int.lt_floor_add_one _
  have h₃ : (j : ℝ) ≤ (n : ℝ) * y := Int.floor_le _
  have h₄ : (n : ℝ) * y < (j : ℝ) + 1 := Int.lt_floor_add_one _
  have hh : |2 * (n : ℝ) * (x-y-1/2-z)| < 1 := h
  rw [abs_lt] at hh
  have hn : (n : ℝ) = 2*(k : ℝ)+1 := by dsimp [n]; push_cast; ring
  have hl : (k : ℤ) - 1 < i - j - (n : ℤ)*z := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  have hu : i - j - (n : ℤ)*z < (k : ℤ) + 2 := by
    apply (Int.cast_lt (R := ℝ)).mp
    push_cast
    linarith
  have hn' : (n : ℤ) = 2*(k : ℤ)+1 := by dsimp [n]
  have hh' : i-j-(n : ℤ)*z = k ∨ i-j-(n : ℤ)*z = (k : ℤ)+1 := by omega
  have hd : 2*i - 2*j = (n : ℤ)*(2*z+1) - 1 ∨ 2*j - 2*i = (n : ℤ)*(-2*z-1) - 1 := by
    rcases hh' with he | he
    · left; linear_combination 2*he - hn'
    · right; linear_combination -2*he + hn'
  have hip : (2 * (i : Fin n)) - (2 * (j : Fin n)) = (1 : Fin n) ∨
      (2 * (j : Fin n)) - (2 * (i : Fin n)) = (1 : Fin n) := by
    rcases hd with hd | hd
    · right
      have e := congrArg (fun t : ℤ => (t : Fin n)) hd
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Fin.natCast_self,
        zero_mul, Int.cast_one, Int.cast_ofNat, Int.cast_add] at e
      ring_nf at e ⊢
      linear_combination -e
    · left
      have e := congrArg (fun t : ℤ => (t : Fin n)) hd
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Fin.natCast_self,
        zero_mul, Int.cast_one, Int.cast_ofNat, Int.cast_neg] at e
      ring_nf at e ⊢
      linear_combination -e
  change (cycleGraph n).Adj (2 * (i : Fin n)) (2 * (j : Fin n))
  have hn2 : 2 ≤ n := by dsimp [n]; omega
  rcases hip with hip | hip
  · exact (cycleGraph_adj').mpr (Or.inl (by rw [hip]; simp [Nat.mod_eq_of_lt hn2]))
  · exact (cycleGraph_adj').mpr (Or.inr (by rw [hip]; simp [Nat.mod_eq_of_lt hn2]))


theorem color (k : ℕ) (hk : 1 ≤ k) [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hp : IsPlanar G)
    (hg : ∀ v (w : G.Walk v v), w.IsCycle → 4*k+3 ≤ w.length) :
    Nonempty (G →g cycleGraph (2*k+1)) := by
  by_cases he : Nonempty G.edgeSet
  · obtain ⟨p,f,hp',hf,hends,havoid,hdis⟩ := hp
    have ends (e : G.edgeSet) :
        ∃ u v, s(u,v) = e.val ∧ p u = f e 0 ∧ p v = f e 1 := by
      obtain ⟨⟨u,v⟩,hu⟩ := Sym2.mk_surjective e.val
      change s(u,v) = e.val at hu
      have h := hends e
      rw [← hu,Sym2.map_mk,Sym2.eq_iff] at h
      rcases h with h | h
      · exact ⟨u,v,hu,h⟩
      · exact ⟨v,u,Sym2.eq_swap.trans hu,h.2,h.1⟩
    choose a b hpair ha hb using ends
    have adj (e : G.edgeSet) : G.Adj (a e) (b e) := by
      rw [← mem_edgeSet,hpair]
      exact e.property
    have inj (e d : G.edgeSet) (h : s(a e,b e) = s(a d,b d)) : e = d :=
      Subtype.ext ((hpair e).symm.trans (h.trans (hpair d)))
    let _ : Nonempty V := ⟨a (Classical.choice he)⟩
    obtain ⟨l⟩ := makeLayout a b (fun e => (adj e).ne) p f ha hb hp' hf
      (fun e t h₁ h₂ => havoid e t ⟨h₁,h₂⟩)
      (fun e d h t u h₁ h₂ h₃ h₄ => hdis e d h t u ⟨h₁,h₂⟩ ⟨h₃,h₄⟩)
    have girth (v : V) (w : G.Walk v v) (h : w.IsCycle) : 2*(2*k+1)+1 ≤ w.length := by
      have := hg v w h
      omega
    obtain ⟨w,hw,hu⟩ := weights a b (2*k+1) (no_bad girth adj inj l)
    obtain ⟨x,z,hx⟩ := close_to_half a b (2*k+1) w hw hu
    let c : V → Fin (2*k+1) := fun v => 2 * (⌊(↑(2*k+1 : ℕ) : ℝ) * x v⌋ : Fin (2*k+1))
    have good (e : G.edgeSet) : (cycleGraph (2*k+1)).Adj (c (a e)) (c (b e)) :=
      rounding k hk _ _ (z e) (hx e)
    refine ⟨⟨c,?_⟩⟩
    intro u v huv
    let e : G.edgeSet := ⟨s(u,v),(mem_edgeSet G).mpr huv⟩
    have h : s(a e,b e) = s(u,v) := hpair e
    rcases Sym2.eq_iff.mp h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
    · rw [← h₁,← h₂]; exact good e
    · rw [← h₁,← h₂]; exact (good e).symm
  · exact ⟨⟨fun _ => 0,fun {u v} h => (he ⟨⟨s(u,v),(mem_edgeSet G).mpr h⟩⟩).elim⟩⟩

end OddGrid
end
end

theorem OMA.solution : OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1.H2 := by
  intro k hk V _ _ G _ hp _ _ _ hg
  exact OddGrid.color k hk G hp hg
