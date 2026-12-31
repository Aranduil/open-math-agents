import OMAReductions.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1
import Mathlib

/-
Adapted under Apache-2.0 from Will Howe, Grant Huffman, Jensen Kohlmeyer, and Liam Kruer,
"The balanced colouring conjecture of Erdos and Gyarfas" (https://github.com/H0W4RD-dev/erdos-617-proof),
which builds on Robert Sneiderman's erdos-617-fixed-cases and harfe's fixed-point-theorems-lean4 (MIT).
-/

namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
structure Web (V : Type) where
  link : V → V → Prop
  diag : ∀ x, link x x
  sym : ∀ {x y}, link x y → link y x
variable {G : Web V}
def Web.hit (G : Web V) (x y : V) : ℝ := if G.link x y then 1 else 0
lemma Web.on (h : G.link x y) : G.hit x y = 1 := if_pos h
lemma Web.off (h : ¬G.link x y) : G.hit x y = 0 := if_neg h
lemma Web.self (G : Web V) (x : V) : G.hit x x = 1 := Web.on (G.diag x)
lemma Web.flip (G : Web V) (x y : V) : G.hit x y = G.hit y x := by
  have a : G.link x y ↔ G.link y x := ⟨G.sym,G.sym⟩
  simp only [hit,a]
lemma Web.nn (G : Web V) (x y : V) : 0 ≤ G.hit x y := by
  unfold hit; split <;> norm_num
lemma Web.ub (G : Web V) (x y : V) : G.hit x y ≤ 1 := by
  unfold hit; split <;> norm_num
def Cap (G : Web V) (X : Finset V) (a : ℕ) :=
  ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬G.link x y) → I.card ≤ a
def Full (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, G.link x y
def rect (G : Web V) (X Y : Finset V) (w v : V → ℝ) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ Y, w i * v j * G.hit i j
def sq (G : Web V) (X : Finset V) (w : V → ℝ) := rect G X X w w
def load (G : Web V) (X : Finset V) (w : V → ℝ) (x : V) :=
  ∑ y ∈ X, w y * G.hit x y
def Nonneg (X : Finset V) (v : V → ℝ) := ∀ x ∈ X, 0 ≤ v x
def Positive (X : Finset V) (w : V → ℝ) := ∀ x ∈ X, 0 < w x
def normCost (X : Finset V) (w v : V → ℝ) := ∑ x ∈ X, (v x)^2 / w x
def Pal (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → sq G X v ≤
    (1-δ) * normCost X w v + δ * (∑ x ∈ X, l x * v x)^2
def energy (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  sq G X w - 2 * ∑ i ∈ X, w i + a
def lengthCost (X : Finset V) (w l : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)
structure System (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  cap : Cap G X a
  pal : Pal G X w l δ
lemma Nonneg.mono (h : Nonneg X v) (s : Y ⊆ X) : Nonneg Y v := fun i hi => h i (s hi)
lemma Positive.mono (h : Positive X v) (s : Y ⊆ X) : Positive Y v := fun i hi => h i (s hi)
lemma Positive.nn (h : Positive X v) : Nonneg X v := fun i hi => (h i hi).le
lemma Nonneg.sum (h : Nonneg X v) : 0 ≤ ∑ i ∈ X, v i := sum_nonneg h
lemma rect_load (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = ∑ i ∈ X, w i * load G Y v i := by
  simp only [rect, load, mul_sum, mul_assoc]
lemma rect_sym (G : Web V) (X Y : Finset V) (w v : V → ℝ) :
    rect G X Y w v = rect G Y X v w := by
  unfold rect
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [G.flip i j,mul_comm (w i)]
lemma rect_add (G : Web V) (X Y : Finset V) (w v t : V → ℝ) :
    rect G X Y (w+v) t = rect G X Y w t + rect G X Y v t := by
  simp only [rect_load,Pi.add_apply,add_mul,sum_add_distrib]
lemma sq_add (G : Web V) (X : Finset V) (w v : V → ℝ) :
    sq G X (w+v) = sq G X w + 2 * rect G X X w v + sq G X v := by
  unfold sq
  rw [rect_add,rect_sym G X X w (w+v),rect_sym G X X v (w+v),rect_add,rect_add,
    rect_sym G X X v w]
  ring
lemma rect_left (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G X Z w v = rect G (X \ Y) Z w v + rect G Y Z w v :=
  (sum_sdiff h).symm
lemma rect_right (G : Web V) (h : Y ⊆ X) (Z : Finset V) (w v : V → ℝ) :
    rect G Z X w v = rect G Z (X \ Y) w v + rect G Z Y w v := by
  rw [rect_sym,rect_left G h,rect_sym G (X\Y),rect_sym G Y]
lemma sq_split (G : Web V) (h : Y ⊆ X) (w : V → ℝ) :
    sq G X w = sq G (X\Y) w + 2 * rect G Y (X\Y) w w + sq G Y w := by
  unfold sq
  rw [rect_left G h,rect_right G h,rect_right G h,rect_sym G (X\Y) Y]
  ring
lemma rect_nn (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    0 ≤ rect G X Y w v :=
  sum_nonneg fun i hi => sum_nonneg fun j hj => mul_nonneg (mul_nonneg (hw i hi)
    (hv j hj)) (G.nn i j)
lemma rect_upper (G : Web V) (hw : Nonneg X w) (hv : Nonneg Y v) :
    rect G X Y w v ≤ (∑ i ∈ X, w i) * ∑ j ∈ Y, v j := by
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [mul_sum]
  exact sum_le_sum fun j hj =>
    mul_le_of_le_one_right (mul_nonneg (hw i hi) (hv j hj)) (G.ub i j)
lemma sq_upper (G : Web V) (hw : Nonneg X w) :
    sq G X w ≤ (∑ i ∈ X, w i)^2 := by
  rw [sq,pow_two]
  exact rect_upper G hw hw
lemma sq_full (h : Full G X) (w : V → ℝ) :
    sq G X w = (∑ i ∈ X, w i)^2 := by
  rw [pow_two,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j hj => by rw [Web.on (h i hi j hj),mul_one]
lemma sq_erase (G : Web V) (hx : x ∈ X) (e : w x = 0) :
    sq G (X.erase x) w = sq G X w := by
  have h := sq_split G (singleton_subset_iff.mpr hx) w
  rw [sdiff_singleton_eq_erase] at h
  simpa [sq,rect,e] using h.symm
def transferOne (x y : V) (c : ℝ) (i : V) : ℝ :=
  (if y=i then c else 0) - (if x=i then c else 0)
lemma shift_total (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (w : V → ℝ) :
    ∑ i ∈ X, transferOne x y c i * w i = c * w y - c * w x := by
  simp [transferOne,sub_mul,ite_mul,sum_sub_distrib,hx,hy]
lemma shift_rect (G : Web V) (hx : x ∈ X) (hy : y ∈ X) (c : ℝ) (v : V → ℝ) :
    rect G X X (transferOne x y c) v = c * load G X v y - c * load G X v x := by
  rw [rect_load,shift_total hx hy]
lemma shift_sq (hx : x ∈ X) (hy : y ∈ X) (link : G.link x y) (c : ℝ) :
    sq G X (transferOne x y c) = 0 := by
  unfold sq
  rw [shift_rect G hx hy]
  unfold load
  rw [shift_total hx hy,shift_total hx hy,Web.on link,Web.on (G.sym link),G.self,G.self]
  ring
lemma Cap.mono (h : Cap G X a) (sub : Y ⊆ X) : Cap G Y a :=
  fun I si => h I (si.trans sub)
theorem Cap.lower (h : Cap G X a) (nw : Nonneg X w) :
    (∑ i ∈ X, w i)^2 ≤ (a:ℝ) * sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      have f : (∑ i ∈ X, w i)^2 ≤ (X.card:ℝ)*∑ i ∈ X, (w i)^2 := by
        simpa using sum_mul_sq_le_sq_mul_sq X (fun _ => (1:ℝ)) w
      rw [q]
      exact f.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast n)
        (sum_nonneg fun _ _ => sq_nonneg _))
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y → load G X w y ≤ load G X w x →
        (∑ k ∈ X, w k)^2 ≤ (a:ℝ) * sq G X w by
      rcases le_total (load G X w i) (load G X w j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,if_neg n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (h.mono (erase_subset ..)) hn
    have t : ∑ i ∈ X, u i = 0 := by
      simpa [u] using shift_total hx hy (w x) (fun _ => 1)
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,sub_zero] at p
    simp only [Pi.add_apply] at p
    rw [Finset.sum_add_distrib,
      t,add_zero,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy] at p
    exact p.trans (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left less (nw _ hx)]) (by positivity))
def row (G : Web V) (X : Finset V) (x : V) := X.filter (G.link x)
lemma row_sub (G : Web V) (X : Finset V) (x : V) : row G X x ⊆ X := filter_subset ..
lemma row_mem (G : Web V) (hx : x ∈ X) : x ∈ row G X x := mem_filter.mpr ⟨hx,G.diag x⟩
lemma row_sum (G : Web V) (X : Finset V) (v : V → ℝ) (x : V) :
    ∑ i ∈ row G X x, v i = load G X v x := by
  simp [row,load,Web.hit,sum_filter]
def gather (E : Finset W) (f : W → V) (v : W → ℝ) (i : V) :=
  ∑ e ∈ E, if f e = i then v e else 0
lemma gather_nn {E : Finset W} {u : W → ℝ} (f : W → V) (hn : Nonneg E u) (i : V) :
    0 ≤ gather E f u i :=
  sum_nonneg fun e he => by split; exact hn e he; exact le_rfl
lemma gather_sum {E : Finset W} {f : W → V} (hf : ∀ e ∈ E, f e ∈ Y)
    (u : W → ℝ) (t : V → ℝ) :
    ∑ i ∈ Y, gather E f u i * t i = ∑ e ∈ E, u e * t (f e) := by
  simp only [gather,sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  exact sum_congr rfl fun e he => by rw [sum_ite_eq,if_pos (hf e he)]
lemma gather_total {E : Finset W} {f : W → V} (hf : ∀ e ∈ E, f e ∈ Y)
    (u : W → ℝ) :
    ∑ i ∈ Y, gather E f u i = ∑ e ∈ E, u e := by
  simpa using gather_sum hf u (fun _ => 1)
structure Arcs (V W : Type) where
  E : Finset W
  fst : W → V
  snd : W → V
  wt : W → ℝ
namespace Arcs
variable {D : Arcs V W}
def both (D : Arcs V W) (v : W → ℝ) := gather D.E D.fst v + gather D.E D.snd v
def pay (D : Arcs V W) := D.both D.wt
def total (D : Arcs V W) := ∑ e ∈ D.E, D.wt e
def defect (D : Arcs V W) (Y : Finset V) (w l : V → ℝ) :=
  ∑ x ∈ Y, (w x - D.pay x)*(l x-1)
def cost (D : Arcs V W) (l : V → ℝ) (e : W) := l (D.fst e) + l (D.snd e)
structure Ready (D : Arcs V W) (G : Web V) (Y : Finset V) : Prop where
  pos : Positive D.E D.wt
  left : ∀ e ∈ D.E, D.fst e ∈ Y
  right : ∀ e ∈ D.E, D.snd e ∈ Y
  gap : ∀ e ∈ D.E, ¬G.link (D.fst e) (D.snd e)
def Test (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ v : W → ℝ, Nonneg D.E v →
    (1-δ) * normCost Y w (D.both v) ≤
      (1-δ) * normCost D.E D.wt v + sq G Y (gather D.E D.snd v)
structure Valid (D : Arcs V W) (G : Web V) (Y : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends Ready D G Y where
  le : ∀ x ∈ Y, D.pay x ≤ w x
  test : D.Test G Y w δ
lemma both_nn {u : W → ℝ} (h : Nonneg D.E u) (x : V) : 0 ≤ D.both u x :=
  add_nonneg (gather_nn _ h x) (gather_nn _ h x)
lemma Ready.pay_nn (h : D.Ready G Y) (x : V) : 0 ≤ D.pay x := both_nn h.pos.nn x
lemma Ready.total_nn (h : D.Ready G Y) : 0 ≤ D.total := h.pos.nn.sum
lemma Ready.paid (h : D.Ready G Y) : (∑ x ∈ Y, D.pay x) = 2*D.total := by
  simp only [pay,both,Pi.add_apply,sum_add_distrib,gather_total h.left,gather_total h.right,
    total,two_mul]
lemma Ready.integrate (h : D.Ready G Y) (v : W → ℝ) (l : V → ℝ) :
    ∑ x ∈ Y, D.both v x * l x = ∑ e ∈ D.E, v e * D.cost l e := by
  simp only [both,cost,Pi.add_apply,add_mul,sum_add_distrib,gather_sum h.left,
    gather_sum h.right,mul_add]
def attach (D : Arcs V W) (G : Web V) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ G.link (D.fst i) (D.snd j) ∨
        G.link (D.snd i) (D.fst j)
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr (G.sym h))
      · exact .inr (.inl (G.sym h))
lemma Ready.lower_cap (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.attach G) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ ¬G.link (D.snd i) (D.fst j) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun e => t (.inr (.inr e))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he⟩ := ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1
def cross (D : Arcs V W) (G : Web V) (Z : Finset V) (u : W → ℝ) (v : V → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ Z, u i * v j * (D.attach G).hit (.inr i) (.inl j)
def internal (D : Arcs V W) (G : Web V) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.attach G).hit (.inr i) (.inr j)
lemma attach_sq (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.attach G) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.internal G (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.attach G).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.attach G).flip]
    rfl
  rw [h]
  unfold internal cross
  have b (x y : V) : (D.attach G).hit (.inl x) (.inl y) = G.hit x y := rfl
  simp only [b,Function.comp_apply]
  ring
lemma Ready.cross_le (h : D.Ready G Y) {u : W → ℝ} (nu : Nonneg D.E u)
    (nv : Nonneg Z v) :
    D.cross G Z u v ≤ rect G Y Z (D.both u) v := by
  rw [rect_load,h.integrate]
  unfold cross cost load
  refine sum_le_sum fun e he => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have t : (D.attach G).hit (.inr e) (.inl i) ≤ G.hit (D.fst e) i + G.hit (D.snd e) i := by
    by_cases b : (D.attach G).link (.inr e) (.inl i)
    · rw [Web.on b]
      rcases b with b|b
      · rw [Web.on b]; exact le_add_of_nonneg_right (G.nn ..)
      · rw [Web.on b]; exact le_add_of_nonneg_left (G.nn ..)
    rw [Web.off b]
    exact add_nonneg (G.nn ..) (G.nn ..)
  rw [← mul_add, ← mul_assoc]
  exact mul_le_mul_of_nonneg_left t (mul_nonneg (nu e he) (nv i hi))
lemma Ready.inside_le (h : D.Ready G Y) {u : W → ℝ} (nu : Nonneg D.E u) :
    D.internal G u + sq G Y (gather D.E D.snd u) ≤ sq G Y (D.both u) := by
  unfold both
  rw [sq_add, ← sub_le_iff_le_add,add_sub_cancel_right]
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f u) (gather D.E g u) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, u e * u j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  have m : ∀ a b c : ℝ, b = c → a + 2*b = a + (b+c) := fun _ _ _ e => by rw [← e,two_mul]
  rw [m _ _ _ (rect_sym G Y Y (gather D.E D.fst u) (gather D.E D.snd u)),
      sq,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (nu _ hi) (nu _ hj))
  have a := G.nn (D.fst i) (D.fst j)
  have b := G.nn (D.fst i) (D.snd j)
  have c := G.nn (D.snd i) (D.fst j)
  by_cases d : (D.attach G).link (.inr i) (.inr j)
  · rw [Web.on d]
    rcases d with d|d|d <;> rw [Web.on d] <;> linarith
  rw [Web.off d]
  positivity
def newW (D : Arcs V W) (w : V → ℝ) : V ⊕ W → ℝ := Sum.elim w D.wt
def newL (D : Arcs V W) (l : V → ℝ) : V ⊕ W → ℝ := Sum.elim l (D.cost l)
lemma rect_eq_of_agree (G : Web V) {w' v' : V → ℝ} (a : ∀ i ∈ X, w i = w' i)
    (b : ∀ i ∈ Y, v i = v' i) : rect G X Y w v = rect G X Y w' v' :=
  sum_congr rfl fun i hi => sum_congr rfl fun j hj => by rw [a i hi,b j hj]
lemma Valid.palette (h : D.Valid G Y w δ) (pal : Pal G X w l δ) (s : Y ⊆ X) :
    Pal (D.attach G) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := if_neg (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := if_pos hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq)
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  have n : normCost X w g + normCost D.E D.wt u =
      normCost ((X\Y).disjSum D.E) (D.newW w) f + normCost Y w (D.both u) := by
    unfold normCost
    rw [← sum_sdiff s,sum_disjSum,add_right_comm]
    congr 1
    · congr 1
      apply sum_congr rfl
      intro i hi
      rw [g₁ i hi]
      rfl
    · apply sum_congr rfl; intro i hi; rw [g₂ i hi]
  rw [ll] at b
  rw [attach_sq]
  have t := h.test u nu
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,t,c,p,congrArg ((1-δ) * ·) n]
lemma Valid.step (h : D.Valid G (row G X x) w δ) (s : System G X w l δ (a+1)) (hx : x ∈ X) :
    System (D.attach G) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  refine ⟨?_,?_,h.lower_cap hx s.cap,h.palette s.pal (row_sub ..)⟩
  · rintro (i|i) hi
    · exact s.pos _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    · exact h.pos _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · exact s.len _ (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
    · have he := inr_mem_disjSum.mp hi
      have e := s.len _ (row_sub G X x (h.left _ he))
      have t := s.len _ (row_sub G X x (h.right _ he))
      change 1 ≤ l (D.fst i) + l (D.snd i)
      linarith
lemma new_total (D : Arcs V W) (s : Y ⊆ X) (w : V → ℝ) :
    ∑ i ∈ (X\Y).disjSum D.E, D.newW w i =
      (∑ i ∈ X, w i) - (∑ i ∈ Y, w i) + D.total := by
  rw [sum_disjSum,← sum_sdiff s,add_sub_cancel_right]
  rfl
lemma Ready.new_length (h : D.Ready G Y) (s : Y ⊆ X) (w l : V → ℝ) :
    lengthCost ((X\Y).disjSum D.E) (D.newW w) (D.newL l) =
      lengthCost X w l + D.total - D.defect Y w l := by
  have p := h.integrate D.wt l
  have t := h.paid
  unfold lengthCost defect
  rw [sum_disjSum,← sum_sdiff s]
  change _ + (∑ i ∈ D.E, D.wt i * (D.cost l i-1)) = _
  simp only [newW, newL, Sum.elim_inl, sub_mul,mul_sub,mul_one,sum_sub_distrib]
  unfold pay total at *
  linarith
lemma Valid.defect_nn (h : D.Valid G Y w δ) (len : ∀ x ∈ Y, 1 ≤ l x) :
    0 ≤ D.defect Y w l := sum_nonneg fun x hx =>
  mul_nonneg (sub_nonneg.mpr (h.le x hx)) (sub_nonneg.mpr (len x hx))
lemma Valid.residual (h : D.Valid G Y w δ) :
    Nonneg Y (w-D.pay) := fun i hi => sub_nonneg.mpr (h.le i hi)
def scale (D : Arcs V W) (s : ℝ) : Arcs V W :=
  { D with wt := fun i => s * D.wt i }
lemma scale_total (D : Arcs V W) (s : ℝ) : (D.scale s).total = s * D.total := by
  simp only [total,scale,mul_sum]
lemma scale_pay (D : Arcs V W) (s : ℝ) (i : V) : (D.scale s).pay i = s * D.pay i := by
  simp only [scale,pay,both,gather,Pi.add_apply,mul_add,mul_sum,mul_ite,mul_zero]
lemma Valid.scale_of (h : D.Valid G Y w δ) (d : δ ≤ 1) {s : ℝ} (p : 0 < s) (u : s ≤ 1) :
    (D.scale s).Valid G Y w δ := by
  refine ⟨⟨fun i hi => mul_pos p (h.pos _ hi),h.left,h.right,h.gap⟩,?_,?_⟩
  · intro i hi
    rw [scale_pay]
    exact (mul_le_of_le_one_left (h.pay_nn _) u).trans (h.le _ hi)
  intro v nv
  refine (h.test v nv).trans (add_le_add_left ?_ _)
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr d)
  unfold normCost
  apply sum_le_sum
  intro i hi
  exact div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos p (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos _ hi).le u)
def empty (V : Type) : Arcs V V := ⟨∅,id,id,fun _ => 0⟩
lemma empty_total : (empty V).total = 0 := by simp [empty,total]
lemma empty_pay (x : V) : (empty V).pay x = 0 := by simp [pay,empty,both,gather]
lemma empty_valid (G : Web V) (nw : Nonneg Y w) (δ : ℝ) :
    (empty V).Valid G Y w δ := by
  refine ⟨⟨by simp [Positive,empty],by simp [empty],by simp [empty],by simp [empty]⟩,
    fun x hx => by simpa [empty_pay] using nw x hx,?_⟩
  intro v hn
  simp [empty,normCost,both,gather,sq,rect]
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
namespace Arcs
lemma Ready.no_load (h : D.Ready G Y) (e : D.pay x = 0) (v : W → ℝ) : D.both v x = 0 := by
  have t {f : W → V} (ha : gather D.E f D.wt x = 0) : gather D.E f v x = 0 := by
    apply sum_eq_zero
    intro i hi
    have p := single_le_sum (f:=fun j => if f j = x then D.wt j else 0)
      (fun j hj => by split; exact (h.pos _ hj).le; exact le_rfl) hi
    change _ ≤ gather D.E f D.wt x at p
    rw [ha] at p
    split
    · rename_i a
      rw [if_pos a] at p
      exact ((h.pos _ hi).not_ge p).elim
    · rfl
  have a := gather_nn D.fst h.pos.nn x
  have b := gather_nn D.snd h.pos.nn x
  change gather D.E D.fst D.wt x + gather D.E D.snd D.wt x = 0 at e
  unfold both
  rw [Pi.add_apply,t (f:=D.fst) (by linarith),t (f:=D.snd) (by linarith),add_zero]
lemma Ready.out (h : D.Ready G P) (hx : x ∉ P) : D.pay x = 0 := by
  have l (e : W) (he : e ∈ D.E) : D.fst e ≠ x := fun a => hx (a ▸ h.left _ he)
  have r (e : W) (he : e ∈ D.E) : D.snd e ≠ x := fun a => hx (a ▸ h.right _ he)
  unfold pay both
  simp only [Pi.add_apply,gather]
  rw [sum_eq_zero (fun e he => if_neg (l _ he)),
    sum_eq_zero (fun e he => if_neg (r _ he)),add_zero]
end Arcs
def missed (G : Web V) (C : Finset V) (x : V) :=
  C.filter (fun i => ¬G.link x i)
def holes (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :=
  ∑ i ∈ missed G C x, w i
def denom (c d f : ℝ) := f + d*(1-f/c)
variable {c : ℝ}
lemma len_nonneg (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) : 0 ≤ lengthCost X w l :=
  sum_nonneg fun _ hi => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma len_mono (nw : Nonneg X w) (le : ∀ i ∈ X, 1 ≤ l i) (sub : Y ⊆ X) :
    lengthCost Y w l ≤ lengthCost X w l :=
  sum_le_sum_of_subset_of_nonneg sub fun _ hi _ => mul_nonneg (nw _ hi) (sub_nonneg.mpr (le _ hi))
lemma Pal.subset (h : Pal G X w l δ) (sub : Y ⊆ X) : Pal G Y w l δ := by
  intro v nv
  let u := fun i => if i ∈ Y then v i else 0
  have p := h u fun i _hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl
  have a : sq G X u = sq G Y v := by
    have k (i : V) : ∑ j ∈ Y, u i * v j * G.hit i j = ∑ j ∈ X, u i * u j * G.hit i j := by
      rw [← sum_sdiff sub (f:=fun j => u i * u j * G.hit i j)]
      rw [sum_eq_zero (s:=X\Y) (fun j hj => by simp [u,(mem_sdiff.mp hj).2]),zero_add]
      exact sum_congr rfl fun j hj => by simp [u,hj]
    rw [sq,rect,sq,rect]
    simp_rw [← k]
    rw [← sum_sdiff sub (f:=fun i => ∑ j ∈ Y, u i * v j * G.hit i j)]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have b : normCost X w u = normCost Y w v := by
    rw [normCost,← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have e : (∑ i ∈ X, l i * u i) = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  rwa [a,b,e] at p
lemma holes_add (G : Web V) (C : Finset V) (w : V → ℝ) (x : V) :
    holes G C w x + load G C w x = ∑ i ∈ C, w i := by
  rw [holes,missed,sum_filter,load,← sum_add_distrib]
  exact sum_congr rfl fun i hi => by by_cases h : G.link x i <;> simp [Web.hit,h]
def extra (X : Finset V) (w l φ : V → ℝ) :=
  ∑ i ∈ X, w i * (l i-1)*φ i
namespace System
variable {q z m : ℝ}
lemma energy_nn (h : System G X w l δ a) (pa : 0 < a) :
    0 ≤ energy G X w a := by
  have p : (0:ℝ) < a := by exact_mod_cast pa
  unfold energy
  apply nonneg_of_mul_nonneg_right _ p
  linarith only [h.cap.lower h.pos.nn,sq_nonneg ((∑ i ∈ X, w i)-(a:ℝ))]
lemma energy_mass (h : System G X w l δ a) (pa : 0 < a) :
    2*(∑ i ∈ X, w i) ≤ sq G X w + a := by
  have n := h.energy_nn pa
  unfold energy at n
  linarith
lemma min_row (_h : System G X w l δ a) (tot : 0 < ∑ i ∈ X, w i) :
    ∃ (x : V) (z : ℝ), x ∈ X ∧ (∑ i ∈ row G X x, w i) = 1+z ∧
      (∀ i ∈ X, 1+z ≤ load G X w i) := by
  have ne : X.Nonempty := by
    by_contra! e
    simp [e] at tot
  obtain ⟨x,hx,u⟩ := exists_min_image X (load G X w) ne
  refine ⟨x,load G X w x-1,hx,?_,?_⟩
  · rw [row_sum]; ring
  · simpa using u
lemma test (h : System G X w l δ a) :
    sq G X w ≤ (1-δ)*(∑ i ∈ X, w i) + δ*((∑ i ∈ X, w i)+lengthCost X w l)^2 := by
  have k := h.pal w h.pos.nn
  have e : normCost X w w = ∑ i ∈ X, w i :=
    sum_congr rfl fun i hi => by have := h.pos _ hi; field_simp
  have u : (∑ i ∈ X, l i * w i) = (∑ i ∈ X, w i)+lengthCost X w l := by
    rw [lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by ring
  rwa [e,u] at k
lemma scale (h : System G X w l δ a) (ud : δ ≤ 1)
    (pq : 0 < q) (uq : q ≤ 1) :
    System G X (fun i => q*w i) l δ a := by
  refine ⟨fun i hi => mul_pos pq (h.pos _ hi),h.len,h.cap,?_⟩
  intro v nv
  apply (h.pal _ nv).trans
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr ud)
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos pq (h.pos _ hi))
    (mul_le_of_le_one_left (h.pos.nn _ hi) uq)
lemma clique (h : System G X w l δ 1) : Full G X := by
  intro i hi j hj
  by_contra e
  have ne : i ≠ j := by rintro rfl; exact e (G.diag _)
  have sub : ({i,j} : Finset V) ⊆ X := insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have m := h.cap _ sub
  simp only [card_pair ne] at m
  apply (by decide : ¬(2 ≤ 1))
  apply m
  simp only [mem_insert,mem_singleton]
  rintro x (rfl|rfl) y (rfl|rfl) a
  · exact (a rfl).elim
  · exact e
  · exact mt G.sym e
  · exact (a rfl).elim
end System
end
end Packet617
end Bounty
namespace Bounty
namespace Topology617
open scoped Classical
section
structure SpernerCube where
  n : ℕ
  p : ℕ
  RL : (Fin n → Fin (p+1)) → ℕ
  rl_proper : ∀ (I: Fin n → Fin (p+1) ), RL I ≤ n ∧
      ∀ (k : Fin n), (I k = 0 → RL I ≠ k.1) ∧ (I k = p → RL I ≤ k.1)
namespace SpernerCube
abbrev G (SC : SpernerCube) := Fin SC.n → Fin (SC.p+1)
end SpernerCube
variable (SC : SpernerCube)
variable {n1 : ℕ}
variable {hn1 : n1 + 1 = SC.n}
def simplex (m:ℕ ) (I : Fin (m+1)→ SC.G) := Function.Injective I
    ∧ ∀ i < m, ∀ j : Fin SC.n, (I (Fin.ofNat _ i) j).1 ≤ (I (Fin.ofNat _ (i+1)) j).1
    ∧ (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1
def complete_simplex (m:ℕ ) (I : Fin (m+1) → SC.G ) := simplex SC m I
    ∧ Set.range (fun (i:Fin (m+1))↦ SC.RL (I i)) = {j : ℕ | j ≤ m}
def is_face I J :=
    simplex SC n1 I ∧ simplex SC SC.n J ∧ Set.range I ⊆ Set.range J
def is_boundary_face I := ∃! J, @is_face SC n1 I J
def complete_boundary_face I := is_boundary_face SC I ∧ complete_simplex SC n1 I
def case_A (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = 0
def case_B (I : Fin (n1 +1) → SC.G) := ∃ j, ∀ k, I k j = Fin.last SC.p
def case_C (I : Fin (n1 +1) → SC.G) :=
    ∃ j, ∃ (q : Fin (SC.p + 1)), (q ≠ 0 ∧ q ≠ Fin.last SC.p ) ∧ ∀ k, I k j = q
def case_D (I : Fin (n1 +1) → SC.G) := ∀ j, ∀ q, ∃ k,I k j ≠ q
lemma one_of_ABCD (I : Fin (n1 +1) → SC.G) :
    case_A SC I ∨ case_B SC I ∨ case_C SC I ∨ case_D SC I := by {
  by_cases h1 : case_D SC I
  exact Or.inr (Or.inr (Or.inr h1))
  unfold case_D at h1
  push Not at h1
  obtain ⟨j , ⟨ q, h2 ⟩⟩ := h1
  by_cases q0 : q = 0
  {
    apply Or.inl
    use j
    rwa [← q0]
  }
  by_cases qp : q = Fin.last SC.p
  {
    apply Or.inr (Or.inl _)
    use j
    intro k
    rwa [h2 k]
  }
  suffices h3 : case_C SC I by {
    simp only [h3, true_or, or_true]
  }
  use j, q
}
section simplex_properties
lemma monotone_1_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1))
    (h1 : i1 ≤ i2) : ∀ j, I i1 j ≤ I i2 j := by {
  intro j
  let f := fun i ↦ I i j
  have h2 := @Fin.monotone_iff_le_succ m _ _ f
  suffices h3 : Monotone f by exact (h3 h1)
  rw [h2]
  clear i1 i2 h1
  intro i1
  have h3 := (hs.2 i1.1 i1.2 j).1
  simp only [Fin.val_fin_le] at h3
  convert h3 <;> ext <;> simp [Fin.ofNat_eq_cast, Nat.mod_eq_of_lt]
}
lemma monotone_2_of_simplex {m:ℕ } (I : Fin (m+1)→ SC.G) (hs : simplex SC m I) (i1 i2 : Fin (m+1)) :
    i1 ≤ i2 ↔ ∀ j, I i1 j ≤ I i2 j := by {
  apply Iff.intro
  {
    intro h1 j
    apply monotone_1_of_simplex _ I hs i1 i2 h1
  }
  {
    intro h1
    by_contra h2
    have h3 : i1 ≠ i2 := ne_of_not_le h2
    apply h3
    apply hs.1
    apply funext
    intro j
    apply le_antisymm (h1 j)
    apply monotone_1_of_simplex _ _ hs i2 i1 (le_of_not_ge h2)
  }
}
lemma last_of_simplex {m: ℕ} I (hs : simplex SC m I) j :
    (I (Fin.last m) j).1 ≤ (I 0 j).1 + 1 := by {
  cases m
  simp only [Fin.last_zero, Fin.isValue, le_add_iff_nonneg_right, zero_le]
  rename_i m
  have h3 : 0 < m + 1 := by omega
  exact (hs.2 0 h3 j).2
}
lemma le_add_one_of_simplex {m: ℕ} I (hs : simplex SC m I) (i1 i2 : Fin (m+1)) j :
    (I i1 j).1 ≤ (I i2 j).1 + 1 := by {
  have h1 := last_of_simplex SC I hs j
  apply le_trans _ (le_trans h1 _)
  apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  apply Nat.add_le_add_right
  apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2)
}
end simplex_properties
lemma p_ne_zero_of_cube {hn1 : n1 + 1 = SC.n}: Fin.last SC.p ≠ 0 := by {
  simp only [ne_eq, Fin.last_eq_zero_iff]
  intro h1
  let v : Fin SC.n → Fin (SC.p + 1) := fun _ ↦ 0
  have h3 : NeZero SC.n := by {
    rw [←hn1]
    exact instNeZeroNatHAdd_1
  }
  have h4 : v 0 = 0 := by {rfl}
  have h2 := (SC.rl_proper v).2 0
  simp only [Fin.val_zero, ne_eq, h1, Fin.val_eq_zero_iff, nonpos_iff_eq_zero] at h2
  exact h2.1 h4 (h2.2 h4)
}
section simplex_child
def insert_index (j : Fin (SC.n+1)) (a: Fin (n1 +1 )) : Fin (SC.n+1) :=
{ val := if a.val < j.val then a.val else a.val+1,
  isLt := by {
    by_cases hlt : a.val < j.val
    {
      simp only [hlt, ↓reduceIte]
      exact Nat.lt_trans hlt j.2
    }
    {
      simp only [hlt, ↓reduceIte, add_lt_add_iff_right]
      rw [← hn1]
      exact a.2
    }
} }
def delete_vertex (j: Fin (SC.n+1)) (I : Fin (SC.n+1)→ SC.G) : Fin (n1 + 1) → SC.G :=
  fun a ↦ I (@insert_index SC n1 hn1 j a)
lemma insert_index_ne j a : @insert_index SC n1 hn1 j a ≠ j := by {
  apply Fin.ne_of_val_ne
  unfold insert_index
  by_cases hlt : a.val < j.val
  {
    simp only [hlt, ↓reduceIte]
    omega
  }
  {
    simp only [hlt, ↓reduceIte, ne_eq]
    omega
  }
}
lemma almost_surjective_of_insert_index (j : Fin (SC.n+1)) (a : Fin (SC.n+1)) (h : a ≠ j)
    : ∃ k : Fin (n1 + 1) , a = @insert_index SC n1 hn1 j k := by {
  unfold insert_index
  by_cases hlt : a.1 < j.1
  {
    use (Fin.ofNat _ a.1)
    have h2 : a.1 = (Fin.ofNat (n1 + 1) a.1) := by {
      rw [Fin.ofNat_eq_cast, Fin.val_cast_of_lt]
      rw [hn1]
      apply lt_of_lt_of_le hlt
      exact Fin.is_le j
    }
    simp only [← h2, hlt]
    rfl
  }
  {
    have h2 : j.1 < a.1 := by {
      have := Fin.val_ne_of_ne (id (Ne.symm h))
      omega
    }
    let a1 := a.1 - 1
    have h3 : a1 + 1 = a.1 := by {
      show a.1 - 1 + 1 = a.1
      omega
    }
    let a1f := Fin.ofNat (n1 + 1) a1
    use a1f
    ext
    have h4 : a1 < n1 +1 := by {
      have h5 := a.2
      show a.1 - 1 < n1 + 1
      omega
    }
    have h6 : a1f.1 = a1 := by {
      unfold a1f
      simp only [Fin.ofNat_eq_cast, Fin.val_natCast, Nat.mod_succ_eq_iff_lt, Nat.succ_eq_add_one]
      exact h4
    }
    have h5 : ¬ (a1f < j.1) := by {
      simp only [not_lt, h6]
      show j.1 ≤ a.1 - 1
      omega
    }
    simp only [h5, ↓reduceIte]
    rw [← h3, h6]
  }
}
lemma insert_index_strict_mono j : StrictMono (@insert_index SC n1 hn1 j) := by {
  intro a b h1
  have h2 : a.1 < b.1 := by {exact h1}
  have h21 : a.1 < b.1 + 1 := by omega
  unfold insert_index
  by_cases h3 : a.1 < j.1
  {
    by_cases h4 : b.1 < j.1
    repeat {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, Fin.val_fin_lt, gt_iff_lt]
      assumption
    }
  }
  {
    by_cases h4 : b.1 < j.1
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
    {
      simp only [h3, ↓reduceIte, h4, Fin.mk_lt_mk, gt_iff_lt]
      omega
    }
  }
}
lemma insert_index_inj j : Function.Injective (@insert_index SC n1 hn1 j) := by {
  apply StrictMono.injective
  apply insert_index_strict_mono
}
lemma delete_vertex_inj J {hs : simplex SC SC.n J} i1 i2
    (h1 : @delete_vertex SC n1 hn1 i1 J = @delete_vertex SC n1 hn1 i2 J ) : i1 = i2 := by {
  by_contra h2
  obtain ⟨k, h3 ⟩ := @almost_surjective_of_insert_index SC n1 hn1 i2 i1 h2
  apply @insert_index_ne SC n1 hn1 i1 k
  apply hs.1
  nth_rewrite 2 [h3]
  exact (congrFun h1) k
}
lemma delete_vertex_simplex J {hs : simplex SC SC.n J} i :
    simplex SC n1 (@delete_vertex SC n1 hn1 i J) := by {
  apply And.intro
  {
    intro k1 k2 h2
    apply insert_index_inj SC i
    apply hs.1 h2
  }
  {
    intro i2 hi2 j
    unfold delete_vertex
    apply And.intro
    {
      apply monotone_1_of_simplex SC J hs
      rw [StrictMono.le_iff_le]
      {
        simp only [Fin.ofNat_eq_cast]
        apply Fin.natCast_mono hi2
        exact Nat.le_add_right i2 1
      }
      apply insert_index_strict_mono
    }
    apply le_add_one_of_simplex SC J hs
  }
}
lemma delete_vertex_is_face J {hs : simplex SC SC.n J} i :
    is_face SC (@delete_vertex SC n1 hn1 i J) J := by {
  apply And.intro
  {
    apply delete_vertex_simplex
    exact hs
  }
  {
    apply And.intro hs
    intro c hc
    obtain ⟨ i2, hi2 ⟩ := hc
    use @insert_index SC n1 hn1 i i2
    exact hi2
  }
}
lemma is_id_of_strict_mono (m: ℕ ) (f : Fin m → Fin m) (hsm : StrictMono f)
    : ∀ k, f k = k := by {
  suffices h1 : ∀ (a : ℕ), ∀ k, k.1 < a → f k = k by {
    intro k
    exact h1 m k k.2
  }
  intro a
  induction' a with a ha
  {
    intro k h1
    omega
  }
  {
    have h1 : Function.Injective f := by {exact StrictMono.injective hsm}
    have h2 : Function.Surjective f := Finite.surjective_of_injective h1
    intro k hk
    have h3 j : j < k → f j = j := by {
      intro hj
      apply ha
      omega
    }
    by_cases h4 : f k < k
    apply h1 (h3 (f k) h4)
    simp only [not_lt] at h4
    apply le_antisymm _ h4
    obtain ⟨l, h9⟩ := h2 k
    suffices h8 : k ≤ l by {rwa [← hsm.le_iff_le, h9] at h8}
    by_contra! h6
    have h7 := h3 l h6
    rw [h9] at h7
    rw [h7] at h6
    exact (lt_self_iff_false l).mp h6
  }
}
lemma is_insert_index_of_strict_mono f (hsm : StrictMono f)
    : ∃ j, f = @insert_index SC n1 hn1 j := by {
  have h31 : Function.Injective f := by {exact hsm.injective}
  have hns : ∃ j, ∀ i, f i ≠ j := by {
    by_contra! h1
    have h2 : Function.Surjective f := by {exact h1 }
    have h5 : Function.Bijective f :=  And.intro h31 h2
    have h4 := Nat.card_eq_of_bijective f h5
    simp only [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.add_right_cancel_iff] at h4
    rw [h4] at hn1
    simp only [Nat.add_eq_left, one_ne_zero] at hn1
  }
  obtain ⟨ j, hj⟩ := hns
  use j
  have h1 : ∀ k1, ∃ k2, f k1 = @insert_index SC n1 hn1 j k2 := by {
    intro k1
    apply almost_surjective_of_insert_index
    exact hj k1
  }
  obtain ⟨g, hg⟩ := Classical.axiomOfChoice h1
  have h2 : StrictMono g := by {
    intro k1 k2
    contrapose!
    intro h4
    rw [←hsm.le_iff_le, hg k1, hg k2]
    have h5 := @insert_index_strict_mono SC n1 hn1 j
    rw [h5.le_iff_le]
    exact h4
  }
  have h3 := is_id_of_strict_mono _ g h2
  ext1 k
  rw [hg k, h3 k]
}
lemma child_simplex_char (I : Fin (n1 +1) → SC.G) J {hs : simplex SC SC.n J}
    : is_face SC I J ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J := by {
  apply Iff.intro
  {
    intro h1
    have h2 : ∃ (f : Fin (n1+1) → Fin (SC.n+1)), ∀ k, I k = J (f k) := by {
      have h2 := h1.2.2
      have h3 : ∀ k, ∃ j, I k = J j := by {
        intro k
        have h4 : I k ∈ Set.range I := by {
          exact Set.mem_range_self k
        }
        have h3 := h2 h4
        obtain ⟨j, hj⟩ := h2 h4
        use j
        exact hj.symm
      }
      apply Classical.axiom_of_choice h3
    }
    obtain ⟨f, hf ⟩ := h2
    have h31 : Function.Injective f := by {
      intro k1 k2 h2
      apply h1.1.1
      rw [hf k1, hf k2, h2]
    }
    have h3 : StrictMono f := by {
      apply Monotone.strictMono_of_injective _ h31
      intro k1 k2 h2
      rw [monotone_2_of_simplex SC J hs]
      rw [← hf k1, ← hf k2]
      rwa [←monotone_2_of_simplex SC I h1.1]
    }
    obtain ⟨j, hj⟩ := is_insert_index_of_strict_mono SC f h3
    use j
    ext k
    unfold delete_vertex
    rw [hf k, hj]
  }
  {
    intro h1
    obtain ⟨ i, hi⟩ := h1
    rw [hi]
    apply @delete_vertex_is_face SC _ _ J hs
  }
}
end simplex_child
section cases_ABCD
lemma insert_vertex I (v : SC.G) j :
    ∃ J, I = @delete_vertex SC n1 hn1 j J ∧ J j = v := by {
  have h1 : ∀ j2, ∃ w, (j2 = j → w = v)
      ∧ ∀ i, @insert_index SC n1 hn1 j i = j2 → I i = w := by {
    intro j2
    by_cases h1 : j2 = j
    {
      use v
      simp only [implies_true, true_and]
      intro i
      have h3 : @insert_index SC n1 hn1 j i ≠ j := by {apply insert_index_ne}
      simp only [h1, h3, IsEmpty.forall_iff]
    }
    {
      have h3 : ∃ i, j2 = @insert_index SC n1 hn1 j i := by {
        apply almost_surjective_of_insert_index
        exact h1
      }
      obtain ⟨ i, hi⟩ := h3
      use (I i)
      simp only [h1, IsEmpty.forall_iff, true_and]
      intro i2 h2
      congr!
      apply insert_index_inj SC j
      rw [h2, hi]
    }
  }
  obtain ⟨J, h2⟩ := Classical.axiomOfChoice h1
  use J
  apply And.intro
  {
    funext i
    exact (h2 (@insert_index SC n1 hn1 j i)).2 i rfl
  }
  exact (h2 j).1 rfl
}
lemma surround_index (j : Fin (SC.n + 1)) (i : Fin (n1 + 1)) (hij : i.1 + 1 = j.1 )
    (hj1 : j ≠ Fin.last SC.n): ((@insert_index SC n1 hn1 j i).1 + 1 = j.1
    ∧ j.1 + 1 = @insert_index SC n1 hn1 j (i+1)) := by {
  unfold insert_index
  have h2 : i.1 < j.1 := by omega
  have h3 : (i+1).1 = i.1 + 1 := by {
    refine Fin.val_add_one_of_lt ?_
    simp only [Nat.succ_eq_add_one]
    show i.1 < n1
    have h6 := Fin.val_lt_last hj1
    omega
  }
  apply And.intro
  {
    simp only [h2, ↓reduceIte]
    exact hij
  }
  simp only [h3, hij, lt_self_iff_false, ↓reduceIte]
}
lemma parent_injective I (hs : simplex SC n1 I) J j
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    : Function.Injective J := by {
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3
    := by {apply almost_surjective_of_insert_index}
  intro j1 j2 h4
  have h7 j3 : J j3 = J j → j3 = j := by {
      intro h7
      by_contra h51
      apply h2
      obtain ⟨i3, hi3⟩ := h5 j3 h51
      use i3
      rw [←h7,h1,hi3]
      rfl
  }
  by_cases h8 : j1 = j
  {
    rw [h8, h7 j2]
    rw [←h8,h4]
  }
  by_cases h9 : j2 = j
  {
    rw [h9, h7 j1]
    rw [←h9,h4]
  }
  obtain ⟨i1, hi1⟩ := h5 j1 h8
  obtain ⟨i2, hi2⟩ := h5 j2 h9
  suffices h11 : i1 = i2 by {rw [hi1,hi2,h11] }
  apply hs.1
  rw [h1]
  unfold delete_vertex
  rw [← hi1,← hi2, h4]
}
lemma parent_simplex_case_BC I (hs : simplex SC n1 I) J
    (h1 : I = @delete_vertex SC n1 hn1 0 J) (h2 : J 0 ≠ I 0)
    (h3 : ∀ k, J 0 k ≤ I 0 k ∧ (I (Fin.last n1) k).1 ≤ (J 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use 0
    exact h4
  }
  have h4 : J 0 ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i1)
  }
  apply And.intro ( parent_injective SC I hs J 0 h1 h4)
  have h5 j2 : j2 < n1 + 1 →  J (Fin.ofNat _ (j2+1)) = I (Fin.ofNat _ j2) := by {
    rw [h1]
    unfold delete_vertex insert_index
    congr! with h7
    simp only [Fin.ofNat_eq_cast, Fin.val_zero, not_lt_zero, ↓reduceIte]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt h7]
    omega
  }
  intro j1 hj1 k1
  apply And.intro
  {
    rw [←hn1] at hj1
    rw [h5 j1 hj1]
    cases j1
    {
      simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
      exact (h3 k1).1
    }
    rename_i j2
    rw [h5 j2]
    apply monotone_1_of_simplex SC I hs
    simp only [Fin.ofNat_eq_cast]
    apply Fin.natCast_mono
    exact Nat.le_of_lt_succ hj1
    exact Nat.le_add_right j2 1
    exact Nat.lt_of_succ_lt hj1
  }
  {
    have h6 := h5 n1 (lt_add_one n1)
    have e1 : (Fin.ofNat (SC.n + 1) (n1 + 1) : Fin (SC.n + 1)) = Fin.last SC.n := by
      rw [← hn1]; simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    have e2 : (Fin.ofNat (n1 + 1) n1 : Fin (n1 + 1)) = Fin.last n1 := by
      simp [Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    rw [e1, e2] at h6
    rw [congrFun h6 k1]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_AC I (hs : simplex SC n1 I) J j (hj : j = Fin.last SC.n)
    (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ≠ I (Fin.last n1))
    (h3 : ∀ k, I (Fin.last n1) k ≤ J j k ∧ (J j k).1 ≤ (I 0 k).1 + 1) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h4 : J j ∉ Set.range I := by {
    intro h5
    obtain ⟨i1, hi1⟩ := h5
    apply h2
    apply funext
    intro k
    apply le_antisymm _ (h3 k).1
    rw [←hi1]
    apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i1)
  }
  have h5 j2 : j2 < SC.n → J (Fin.ofNat _ j2) = I (Fin.ofNat _ j2) := by {
    intro h6
    rw [h1,hj]
    unfold delete_vertex insert_index
    congr!
    have h7 : (Fin.ofNat (n1+1) j2).1 < (Fin.last SC.n).1 := by {
      simp only [Fin.ofNat_eq_cast, Fin.val_last]
      rw [Fin.val_cast_of_lt]
      exact h6
      rwa [←hn1] at h6
    }
    simp only [h7,↓reduceIte]
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt, Fin.val_cast_of_lt]
    rwa [←hn1] at h6
    exact Nat.lt_add_right 1 h6
  }
  apply And.intro ( parent_injective SC I hs J j h1 h4)
  intro j1 hj1 k1
  apply And.intro
  {
    rw [h5 _ hj1]
    by_cases h12 : j1 + 1 < SC.n
    {
      rw [h5 _ h12]
      apply monotone_1_of_simplex SC I hs
      simp only [Fin.ofNat_eq_cast]
      apply Fin.natCast_mono
      apply Nat.le_of_lt_add_one
      rwa [hn1]
      exact Nat.le_add_right j1 1
    }
    have h16 : j1+1 = SC.n := by omega
    have h13 : Fin.ofNat _ j1 = Fin.last n1 := by {
      suffices h15 : j1 = n1 by {
        simp only [h15, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
      }
      omega
    }
    have h14 : Fin.ofNat _ (j1+1) = j := by {
      rw [hj]
      simp only [h16, Fin.ofNat_eq_cast, Fin.natCast_eq_last]
    }
    rw [h13,h14]
    exact (h3 k1).1
  }
  {
    have h7 : J 0 = I 0 := by {
      have h6 := h5 0 (Nat.zero_lt_of_lt hj1)
      simp only [Fin.ofNat_eq_cast] at h6
      exact h6
    }
    rw [h7,←hj]
    exact (h3 k1).2
  }
}
lemma parent_simplex_case_D I (hs : simplex SC n1 I) J j i
    (hij : i.1 + 1 = j.1 ) (h1 : I = @delete_vertex SC n1 hn1 j J) (h2 : J j ∉ Set.range I)
    (h3 : ∀ k, I i k ≤ J j k ∧ J j k ≤ I (i+1) k) : is_face SC I J := by {
  suffices h4 : simplex SC SC.n J by {
    rw [child_simplex_char]
    use j
    exact h4
  }
  have h5 j3 : j3 ≠ j → ∃ i3, j3 = @insert_index SC n1 hn1 j i3 := by {
    apply almost_surjective_of_insert_index
  }
  have h6 j3 : j3 ≠ j → ∃ i3, I i3 = J j3 := by {
    intro h7
    obtain ⟨i3, hi3⟩ := h5 j3 h7
    use i3
    rw [h1, hi3]
    rfl
  }
  apply And.intro (parent_injective SC I hs J j h1 h2)
  intro i2 h4 k2
  have h5 := h3 k2
  apply And.intro
  {
    simp only [Fin.ofNat_eq_cast, Fin.val_fin_le]
    rw [h1] at h5
    unfold delete_vertex at h5
    have h6 : (@insert_index SC n1 hn1 j i).1 + 1 = j := by {
      unfold insert_index
      have h7 : i.1 < j.1 := by omega
      simp only [h7, ↓reduceIte]
      exact hij
    }
    by_cases h8 : i2 = j.1
    {
      convert h5.2
      simp only [h8, Fin.cast_val_eq_self]
      have h11 : j ≠ Fin.last SC.n := by {
        suffices h12 : j.1 ≠ SC.n by exact Ne.symm (Fin.ne_of_val_ne (Ne.symm h12))
        rw [←h8]
        exact Nat.ne_of_lt h4
      }
      have h9 := @surround_index SC n1 hn1 j i hij h11
      rw [h8, h9.2]
      exact Fin.cast_val_eq_self (insert_index SC j (i + 1))
    }
    by_cases h9 : i2 + 1 = j.1
    {
      rw [←h9] at h6
      simp only [Nat.add_right_cancel_iff] at h6
      convert h5.1
      rw [←h6]
      simp only [Fin.cast_val_eq_self]
      rw [h9]
      simp only [Fin.cast_val_eq_self]
    }
    have h11 : ∃ i3, (Fin.ofNat _ i2) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h8
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      apply lt_trans h4 (lt_add_one SC.n)
    }
    have h12 : ∃ i3, (Fin.ofNat _ (i2+1)) = @insert_index SC n1 hn1 j i3 := by {
      apply almost_surjective_of_insert_index
      intro h12
      apply h9
      rw [← h12]
      simp only [Fin.ofNat_eq_cast]
      rw [Fin.val_cast_of_lt]
      omega
    }
    simp only [Fin.ofNat_eq_cast] at h11 h12
    obtain ⟨i3, hi3⟩ := h11
    obtain ⟨i4, hi4⟩ := h12
    rw [hi3, hi4]
    suffices h21 : I i3 k2 ≤ I i4 k2 by {rwa [h1] at h21}
    apply monotone_1_of_simplex SC I hs
    have h21 : StrictMono (@insert_index SC n1 hn1 j) := by {
      apply insert_index_strict_mono
    }
    rw [←h21.le_iff_le]
    rw [←hi3, ← hi4]
    refine (Fin.natCast_le_natCast ?_ h4).mpr ?_
    exact Nat.le_of_succ_le h4
    exact Nat.le_succ i2
  }
  {
    have h11 : (J (Fin.last SC.n) k2).1 ≤ (I (Fin.last n1) k2).1 := by {
      simp only [Fin.val_fin_le]
      by_cases h12 : Fin.last SC.n = j
      {
        rw [h12]
        apply le_trans h5.2
        apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
      }
      obtain ⟨ i3, hi3⟩ := h6 _ h12
      rw [←hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last _)
    }
    have h13 := last_of_simplex SC I hs k2
    apply le_trans h11 (le_trans h13 _)
    simp only [add_le_add_iff_right, Fin.val_fin_le]
    by_cases h14 : 0 = j
    {
      rw [h14]
      apply le_trans _ h5.1
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
    {
      obtain ⟨i3, hi3⟩ := h6 _ h14
      rw [← hi3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.zero_le _)
    }
  }
}
def coord_change_count (v1 v2 : SC.G) := Finset.card {i | v1 i ≠ v2 i}
lemma ccc_add {m} I (hs : simplex SC m I) (i1 i2 i3) (h1 : i1 ≤ i2 ∧ i2 ≤ i3) :
    coord_change_count SC (I i1) (I i3) =
    coord_change_count SC (I i1) (I i2) + coord_change_count SC (I i2) (I i3) := by {
  unfold coord_change_count
  rw [←Finset.card_union_of_disjoint]
  congr
  apply Finset.ext_iff.mpr
  intro k2
  simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  rw [←Decidable.not_and_iff_not_or_not]
  apply Iff.intro
  {
    intro h3 h4
    apply h3
    rw [h4.1, h4.2]
  }
  {
    intro h2 h3
    apply h2
    have h4 := monotone_1_of_simplex SC I hs i1 i2 h1.1 k2
    have h5 := monotone_1_of_simplex SC I hs i2 i3 h1.2 k2
    rw [h3] at h4 ⊢
    suffices h1 : I i3 k2 = I i2 k2 by exact ⟨h1, Eq.symm h1⟩
    exact Fin.le_antisymm h4 h5
  }
  {
    apply Finset.disjoint_filter.mpr
    intro k1 hk1 h2 h3
    apply h3
    have h4 : ∀ k, I i1 k ≤ I i2 k :=  monotone_1_of_simplex SC I hs i1 i2 h1.1
    have h5 : I i1 k1 < I i2 k1 := lt_of_le_of_ne (h4 k1) h2
    have h6 : (I i3 k1).1 ≤ (I i1 k1).1 + 1 := by {
      apply le_add_one_of_simplex _ _ hs
    }
    apply le_antisymm ( monotone_1_of_simplex SC I hs i2 i3 h1.2 k1)
    apply le_trans h6 h5
  }
}
lemma ccc_pos {m} I (hs : simplex SC m I) i1 i2 (h1 : i1 ≠ i2)
    : 0 < coord_change_count SC (I i1) (I i2) := by {
  unfold coord_change_count
  by_contra! h2
  apply h1
  apply hs.1
  simp only [ne_eq, nonpos_iff_eq_zero, Finset.card_eq_zero] at h2
  apply funext
  intro k
  rw [Finset.filter_eq_empty_iff] at h2
  simp only [Finset.mem_univ, Decidable.not_not, forall_const] at h2
  apply h2
}
def ccc_fun {m} (I : Fin (m+1)→ SC.G) (i : Fin (m+1)) : Fin (SC.n + 1 )
    := ⟨ coord_change_count SC (I 0) (I i), by {
      refine Nat.lt_succ_of_le ?_
      exact card_finset_fin_le {i_1 | I 0 i_1 ≠ I i i_1}
    } ⟩
lemma ccc_fun_strict_mono {m} I (hs : simplex SC m I) :
    StrictMono (ccc_fun SC I) := by {
  intro i1 i2 h1
  unfold ccc_fun
  simp only [Fin.mk_lt_mk]
  have h3 : 0 ≤ i1 ∧ i1 ≤ i2 := ⟨ (Fin.zero_le i1), (Fin.le_of_lt h1) ⟩
  rw [ccc_add SC I hs 0 i1 i2 h3]
  simp only [lt_add_iff_pos_right, gt_iff_lt]
  apply ccc_pos SC I hs _ _ $ Fin.ne_of_lt h1
}
lemma ccc_fun_is_insert_index I (hs : simplex SC n1 I) :
    ∃ j, ccc_fun SC I = @insert_index SC n1 hn1 j := by {
  apply is_insert_index_of_strict_mono
  apply ccc_fun_strict_mono SC I hs
}
lemma ccc_fun_case_D_iff {m} I (hs : simplex SC m I) :
    case_D SC I ↔ ccc_fun SC I (Fin.last m) = Fin.last SC.n := by {
  have h1 : (ccc_fun SC I (Fin.last m) = Fin.last SC.n) ↔ ∀ k, I 0 k ≠ I (Fin.last m) k  := by {
    unfold ccc_fun coord_change_count
    rw [Fin.ext_iff]
    have h3 : SC.n = Fintype.card (Fin SC.n) := by {exact Eq.symm (Fintype.card_fin SC.n)}
    simp only [ne_eq, Fin.val_last]
    nth_rewrite 7 [h3]
    rw [Finset.card_eq_iff_eq_univ, Finset.eq_univ_iff_forall]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  }
  apply Iff.trans _ h1.symm
  unfold case_D
  apply Iff.intro
  {
    intro h2 k1
    obtain ⟨i2, hi2⟩ := h2 k1 (I 0 k1)
    intro h3
    apply hi2
    apply le_antisymm
    {
      rw [h3]
      apply monotone_1_of_simplex SC I hs _ _ (Fin.le_last i2)
    }
    exact monotone_1_of_simplex SC I hs _ _ (Fin.zero_le i2) k1
  }
  {
    contrapose!
    intro h2
    obtain ⟨k2, ⟨q, hq⟩ ⟩ := h2
    use k2
    rw [hq, hq]
  }
}
lemma last_eq_first_add_one J (hs : simplex SC SC.n J)
    : ∀ k, (J (Fin.last SC.n) k).1 = (J 0 k).1 + 1 := by {
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  have h2 := (ccc_fun_case_D_iff SC J hs).mpr (h3 _)
  unfold case_D at h2
  intro k
  apply le_antisymm  (last_of_simplex SC J hs k)
  apply Nat.add_one_le_of_lt
  obtain ⟨j1, hj1⟩ := h2 k (J 0 k)
  have h4 := monotone_1_of_simplex SC J hs _ _ (Fin.le_last j1) k
  apply lt_of_lt_of_le _ h4
  apply lt_of_le_of_ne (monotone_1_of_simplex SC J hs _ _ (Fin.zero_le j1) k) hj1.symm
}
lemma delete_vertex_ccc_fun_match J (hs : simplex SC SC.n J) j1 j2
    ( h1 : ccc_fun SC (@delete_vertex SC n1 hn1 j1 J) = @insert_index SC n1 hn1 j2)
    : (j1 = 0 → j2 = Fin.last SC.n) ∧ (j1 ≠ 0 → j1 = j2) := by {
  let I := @delete_vertex SC n1 hn1 j1 J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by { exact h2.1}
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j1
  }
  have scnpos : 0 < SC.n := by omega
  by_cases h4 : j1 = 0
  {
    simp only [h4, forall_const, ne_eq, not_true_eq_false, IsEmpty.forall_iff, and_true]
    have h5 : I 0 = J 1 := by {
      unfold I delete_vertex insert_index
      congr!
      rw [h4]
      simp only [Fin.val_zero, lt_self_iff_false, ↓reduceIte, zero_add]
      simp only [Fin.val_one']
      refine Eq.symm (Nat.mod_eq_of_lt ?_)
      exact Nat.lt_add_of_pos_left scnpos
    }
    symm
    by_contra h6
    obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h6
    have h8 : (ccc_fun SC I i1).1 = SC.n := by {
      unfold I
      rw [h1, ← hi1]
      simp only [Fin.val_last]
    }
    unfold ccc_fun at h8
    simp only [h5] at h8
    unfold I delete_vertex at h8
    let c2 := coord_change_count SC (J 0) (J 1)
    have c2pos : 0 < c2 := by {
      apply ccc_pos _ _ hs
      simp only [ne_eq, Fin.zero_eq_one_iff, Nat.add_eq_right]
      omega
    }
    let j3 := @insert_index SC n1 hn1 j1 i1
    have h9 : (ccc_fun SC J j3).1 = c2 + SC.n:= by {
      simp only [← h8]
      apply ccc_add SC J hs
      simp only [Fin.zero_le, true_and]
      suffices h9 : j3 ≠ j1 by {
        rw [h4] at h9
        exact Fin.one_le_of_ne_zero h9
      }
      apply insert_index_ne
    }
    have h10 : c2 + SC.n ≤ SC.n := by {
      rw [←h9]
      exact Fin.is_le (ccc_fun SC J j3)
    }
    simp only [add_le_iff_nonpos_left, nonpos_iff_eq_zero] at h10
    omega
  }
  simp only [h4, IsEmpty.forall_iff, ne_eq, not_false_eq_true, forall_const, true_and]
  have h2 : I 0 = J 0 := by {
    unfold I delete_vertex
    congr!
    unfold insert_index
    simpa only [Fin.val_zero, Fin.val_pos_iff, zero_add, Fin.mk_eq_zero,
        ite_eq_left_iff, not_lt,Fin.le_zero_iff, one_ne_zero, imp_false]
  }
  have h3 : ∀ j3, ccc_fun SC J j3 = j3 := by {
    apply is_id_of_strict_mono
    apply ccc_fun_strict_mono SC J hs
  }
  symm
  by_contra h5
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 _ _ h5
  have h6 : ccc_fun SC I i1 = ccc_fun SC J j2 := by {
    unfold ccc_fun
    simp [h2]
    congr
    rw [hi1]
    rfl
  }
  rw [h1, h3 j2] at h6
  contrapose h6
  apply insert_index_ne
}
lemma case_D_iff_not_end_1 I (hs : simplex SC n1 I) j
    (h1 : ccc_fun SC I = @insert_index SC n1 hn1 j) :
    case_D SC I ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  rw [ccc_fun_case_D_iff SC I hs, h1]
  have h2 : j ≠ 0 := by {
    intro h3
    apply @insert_index_ne SC n1 hn1 j 0
    rw [←h1, h3]
    unfold ccc_fun coord_change_count
    simp only [ne_eq, not_true_eq_false, Finset.filter_false, Finset.card_empty, Fin.zero_eta]
  }
  simp only [ne_eq, h2, not_false_eq_true, true_and]
  apply Iff.intro
  {
    intro h3 h4
    apply @insert_index_ne SC n1 hn1 j (Fin.last n1)
    rw [h3,h4]
  }
  {
    intro h3
    have h32 : Fin.last SC.n ≠ j := fun a ↦ h3 (Eq.symm a)
    obtain ⟨i2, hi2⟩  := @almost_surjective_of_insert_index SC n1 hn1 j (Fin.last SC.n) h32
    apply le_antisymm
    exact Fin.le_last (insert_index SC j (Fin.last n1))
    rw [hi2]
    have h4 := @insert_index_strict_mono SC n1 hn1 j
    rw [h4.le_iff_le]
    exact Fin.le_last i2
  }
}
lemma case_D_iff_not_end_2 J (hs : simplex SC SC.n J) j :
    case_D SC (@delete_vertex SC n1 hn1 j J) ↔ j ≠ 0 ∧ j ≠ Fin.last SC.n := by {
  let I := @delete_vertex SC n1 hn1 j J
  have hsI : simplex SC n1 I := by {
    suffices h2 : is_face SC I J by exact h2.1
    rw [@child_simplex_char SC n1 hn1 I J hs]
    use j
  }
  obtain ⟨j2, hj2⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hsI
  have h1 := @delete_vertex_ccc_fun_match SC n1 hn1 J hs j j2 hj2
  by_cases h2 : j = 0
  {
    rw [ccc_fun_case_D_iff SC I hsI]
    simp only [h2, ne_eq, not_true_eq_false, Fin.zero_eq_last_iff, false_and, iff_false]
    rw [←h1.1 h2, hj2]
    apply insert_index_ne
  }
  rw [@case_D_iff_not_end_1 SC n1 hn1 I hsI]
  rw [hj2, ← h1.2 h2]
}
lemma same_delete_index_eq_iff J1 J2 j
    (h1 : @delete_vertex SC n1 hn1 j J1 = @delete_vertex SC n1 hn1 j J2)
    : J1 = J2 ↔ J1 j = J2 j := by {
  apply Iff.intro (fun a ↦ congrFun a j)
  intro h2
  funext j2
  by_cases h3 : j2 = j
  rw [h3,h2]
  obtain ⟨i1, hi1⟩ := @almost_surjective_of_insert_index SC n1 hn1 j j2 h3
  rw [hi1]
  exact congrFun h1 i1
}
lemma case_D_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_D SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨ j1, hj1 ⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
  have h2 : j1 ≠ 0 ∧ j1 ≠ Fin.last SC.n := by {
    rw [←case_D_iff_not_end_1 SC I hs j1 hj1]
    exact h1
  }
  have h3 : ∃ (i1: Fin (n1 + 1)), i1.1 + 1 = j1.1 := by {
    obtain ⟨a, ha⟩ := Fin.exists_succ_eq_of_ne_zero h2.1
    rw [← ha]
    simp only [Fin.val_succ, Nat.add_right_cancel_iff]
    use ⟨ a.1, by {rw [hn1]; exact a.2}⟩
  }
  obtain ⟨ i1, hi1⟩ := h3
  have h32 : i1 ≤ i1 + 1 := by {
    refine Fin.le_of_lt ?_
    refine Fin.lt_add_one_iff.mpr ?_
    show i1.1 < n1
    have h3 := Fin.val_lt_last h2.2
    omega
  }
  have h11 := @surround_index SC n1 hn1 j1 i1 hi1 h2.2
  have h12 : @insert_index SC n1 hn1 j1 i1 ≤ j1 ∧ j1 ≤ @insert_index SC n1 hn1 j1 (i1+1) := by {
    rw [Fin.le_def, Fin.le_def, ←h11.2]
    apply And.intro
    rw [←h11.1]
    apply Nat.le_add_right
    apply Nat.le_add_right
  }
  have h3 : coord_change_count SC (I i1) (I (i1+1)) = 2 := by {
    have h3 : (@insert_index SC n1 hn1 j1 i1).1 + 2
        = (@insert_index SC n1 hn1 j1 (i1 +1)).1 := by {
      rw [← h11.2, ←h11.1]
    }
    have h4 : (ccc_fun SC I (i1+1)).1 = (ccc_fun SC I i1).1
        + coord_change_count SC (I i1) (I (i1 + 1)) := by {
      apply ccc_add SC I hs
      simp only [Fin.zero_le, true_and, h32]
    }
    rw [← hj1, h4 ] at h3
    simp only [Nat.add_left_cancel_iff] at h3
    exact h3.symm
  }
  have h4 : ∃ k1, ∃ k2, k1 ≠ k2 ∧ {k | I i1 k ≠ I (i1 +1) k} = {k1, k2} := by {
    unfold coord_change_count at h3
    rw [Finset.card_eq_two] at h3
    convert h3
    simp only [ne_eq]
    rw [←Finset.coe_eq_pair]
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
  }
  obtain ⟨k1, ⟨k2, h4⟩ ⟩ := h4
  have hk1 : I i1 k1 ≠ I (i1+1) k1 := by {
    have h5 := Set.mem_insert k1 {k2}
    rwa [←h4.2] at h5
  }
  have hk2 : I i1 k2 ≠ I (i1+1) k2 := by {
    have h5 : k2 ∈ ({k1, k2} : Set _) := Set.mem_insert_of_mem k1 rfl
    rwa [←h4.2] at h5
  }
  have h5 k3 : I i1 k3 ≠ I (i1+1) k3 → ∃ J3,
      I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3 := by {
    intro h21
    let ins : SC.G := fun k ↦ if k = k3 then I (i1 + 1) k else I i1 k
    obtain ⟨J3, hJ3⟩ := @insert_vertex SC n1 hn1 I ins j1
    have h6 : ∀ k, I i1 k ≤ ins k ∧ ins k ≤ I (i1+1) k := by {
      intro k
      unfold ins
      have h13 : I i1 k3 ≤ I (i1+1) k3 := monotone_1_of_simplex SC I hs _ _ h32 k3
      by_cases h12 : k = k3
      simp only [h12, ↓reduceIte, le_refl, and_true, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k3
      simp only [h12, ↓reduceIte, le_refl, true_and, ge_iff_le]
      exact monotone_1_of_simplex SC I hs _ _ h32 k
    }
    have h22 : J3 j1 k3 ≠ I i1 k3 := by {
      rw [hJ3.2]
      unfold ins
      simp only [↓reduceIte, ne_eq]
      exact h21.symm
    }
    have h23 : ∃ k4, k3 ≠ k4 ∧ I i1 k4 ≠ I (i1+1) k4 := by {
      by_cases h24 : k3 = k1
      use k2
      rw [h24]
      apply And.intro h4.1 hk2
      use k1
    }
    have h7 : ins ∉ Set.range I := by {
      intro h9
      obtain ⟨i2,hi2⟩ := h9
      rw [forall_and, ← hi2] at h6
      rw [← monotone_2_of_simplex _ _ hs,← monotone_2_of_simplex _ _ hs] at h6
      have h13 : i2 = i1 ∨ i2 = i1 + 1 := by {
        refine (WCovBy.le_and_le_iff ?_).mp h6
        apply And.intro h32
        intro i3 h33
        simp only [not_lt]
        exact Fin.add_one_le_of_lt h33
      }
      cases' h13 with h13 h13
      apply h22
      rw [hJ3.2, ←hi2, h13]
      obtain ⟨k4, hk4⟩ := h23
      apply hk4.2
      rw [←h13, hi2]
      unfold ins
      simp only [right_eq_ite_iff]
      intro h33
      exact False.elim $ hk4.1 h33.symm
    }
    use J3
    apply And.intro hJ3.1 (And.intro _ h22)
    apply @parent_simplex_case_D SC n1 hn1 I hs J3 _ _ hi1 hJ3.1
    rwa [hJ3.2]
    rwa [hJ3.2]
  }
  obtain ⟨J1, hJ1⟩ := h5 k1 hk1
  obtain ⟨J2, hJ2⟩ := h5 k2 hk2
  have h6 J3 : I = @delete_vertex SC n1 hn1 j1 J3 → is_face SC I J3
    → ∀ k, I i1 k ≤ J3 j1 k ∧ J3 j1 k ≤ I (i1+1) k := by {
    intro h14 h13 k3
    rw [h14]
    apply And.intro
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.1
    apply monotone_1_of_simplex SC J3 h13.2.1 _ _ h12.2
  }
  have h7 J3 k3 : I = @delete_vertex SC n1 hn1 j1 J3 ∧ is_face SC I J3 ∧ J3 j1 k3 ≠ I i1 k3
      → J3 j1 k3 = I (i1+1) k3 ∧ ∀ k4, k3 ≠ k4 → J3 j1 k4 = I i1 k4 := by {
    intro h9
    have h6 := h6 J3 h9.1 h9.2.1
    have h31 := h3
    rw [h9.1] at h31
    have h21 := ccc_add SC J3 h9.2.1.2.1 _ _ _ h12
    unfold delete_vertex at h31
    rw [h31] at h21
    have h22 c1 c2 : 2 = c1 + c2 → 0 < c2 → c1 ≤ 1 := by omega
    have h23 : coord_change_count SC (I i1) (J3 j1) ≤ 1 := by {
      rw [h9.1]
      apply h22 _ _ h21
      apply ccc_pos SC
      exact h9.2.1.2.1
      symm
      apply insert_index_ne
    }
    apply And.intro
    {
      apply le_antisymm (h6 k3).2
      rw [Fin.le_def]
      have h24 := le_add_one_of_simplex SC I hs (i1+1) i1 k3
      apply le_trans h24
      apply Fin.val_add_one_le_of_lt (lt_of_le_of_ne (h6 k3).1 h9.2.2.symm)
    }
    intro k4 hk4
    contrapose! h23
    refine Finset.one_lt_card_iff.mpr ?_
    use k3, k4
    simp only [ne_eq, Finset.mem_filter, Finset.mem_univ, true_and]
    exact And.intro h9.2.2.symm ( And.intro h23.symm hk4)
  }
  refine Finset.card_eq_two.mpr ?_
  use J1, J2
  apply And.intro
  {
    have h71 := (h7 J1 k1 hJ1).2 k2 h4.1
    intro h9
    apply hJ2.2.2
    rw [←h9, h71]
  }
  apply subset_antisymm
  {
    intro J3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    intro hJ3
    have h14 := (@child_simplex_char SC n1 hn1 I J3 hJ3.2.1).mp hJ3
    obtain ⟨j2, hj2⟩ := h14
    rw [hj2] at hj1
    have h13 := @delete_vertex_ccc_fun_match SC n1 hn1 J3 hJ3.2.1 j2 j1 hj1
    have h15 := @case_D_iff_not_end_2 SC n1 hn1 J3 hJ3.2.1 j2
    rw [←hj2] at h15
    have h16 : j2 = j1 := h13.2 (h15.mp h1).1
    rw [h16] at hj2
    rw [same_delete_index_eq_iff SC J3 J1 j1, same_delete_index_eq_iff SC J3 J2 j1]
    have h71 := h7 J1 k1 hJ1
    have h72 := h7 J2 k2 hJ2
    have h18 : ∃ k5, J3 j1 k5 ≠ I i1 k5 := by {
      suffices h19 : J3 j1 ≠ I i1 by exact Function.ne_iff.mp h19
      intro h19
      apply @insert_index_ne SC n1 hn1 j1 i1
      apply hJ3.2.1.1
      rw [h19, hj2]
      rfl
    }
    obtain ⟨k5, hk5⟩ := h18
    have h73 := h7 J3 k5 ⟨hj2, ⟨ hJ3, hk5⟩ ⟩
    clear h15 h13
    have h19 : k5 = k1 ∨ k5 = k2 := by {
      have h21 : I i1 k5 ≠ I (i1+1) k5 := by {
        rw [←h73.1]
        exact hk5.symm
      }
      exact h4.2.subset h21
    }
    have h20 (J4 : _ → SC.G) : (J4 j1 k5 = I (i1+1) k5 ∧ ∀ k4, k5 ≠ k4 → J4 j1 k4 = I i1 k4)
        → J3 j1 = J4 j1:= by {
      intro h21
      apply funext
      intro k6
      by_cases h22 : k5 = k6
      rw [←h22,h21.1,h73.1]
      rw [h21.2 k6 h22, h73.2 k6 h22]
    }
    cases h19
    left
    rename_i h21
    apply h20
    rwa [h21]
    right
    rename_i h21
    apply h20
    rwa [h21]
    rw [←hJ2.1, ←hj2]
    any_goals exact hn1
    rw [←hJ1.1, ←hj2]
  }
  {
    refine Finset.insert_subset ?_ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ1.2.1
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hJ2.2.1
  }
}
lemma unique_const_ABC {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) k1 q1
    (h1 : ∀ i, I i k1 = q1): ∀ k2, k1 ≠ k2 → I 0 k2 ≠ I (Fin.last n1) k2 := by {
  intro k2 h3 h2
  let s : Finset (Fin SC.n) := {i | I 0 i ≠ I (Fin.last n1) i}
  have h4 : n1 ≤ s.card := by {
    obtain ⟨j, hj⟩ := @ccc_fun_is_insert_index SC n1 hn1 I hs
    show n1 ≤ (ccc_fun SC I (Fin.last n1)).1
    rw [hj]
    unfold insert_index
    simp only [Fin.val_last]
    by_cases h11 : n1 < j.1
    simp only [h11, ↓reduceIte, le_refl]
    simp only [h11, ↓reduceIte, le_add_iff_nonneg_right, zero_le]
  }
  have h6 : 2 ≤ sᶜ.card := by {
    show 1 < sᶜ.card
    rw [Finset.one_lt_card]
    use k2
    unfold s
    simp only [ne_eq, Finset.compl_filter, Decidable.not_not, Finset.mem_filter,
        Finset.mem_univ,h2, and_self, true_and]
    use k1
    apply And.intro _ h3.symm
    rw [h1,h1]
  }
  have h7 := add_le_add h4 h6
  simp only [Finset.card_add_card_compl, Fintype.card_fin] at h7
  rw [←hn1,add_le_add_iff_left] at h7
  simp only [Nat.not_ofNat_le_one] at h7
}
lemma case_AC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hAC : q ≠ Fin.last SC.p)
    : ∃! J, I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J := by {
  have h1 k2 : I 0 k2 ≠ Fin.last SC.p := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hAC
      rw [←hABC 0,h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.le_last (I (Fin.last n1) k2)
  }
  let ins2 : SC.G := fun k ↦ (I 0 k) + 1
  have h2 k : (ins2 k).1 = (I 0 k).1 + 1 := by {
    apply Fin.val_add_one_of_lt
    rw [Fin.lt_last_iff_ne_last]
    exact h1 k
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 (Fin.last SC.n)
  have h3 : J1 (Fin.last SC.n) ≠ I (Fin.last n1) := by {
    intro h12
    have h11 : I 0 k1 = I 0 k1 + 1 := by {
      show I 0 k1 = ins2 k1
      rw [←hJ1.2, h12,hABC,hABC]
    }
    simp only [left_eq_add, Fin.one_eq_zero_iff, Nat.add_eq_right] at h11
    apply @p_ne_zero_of_cube SC n1 hn1
    simp only [Fin.last_eq_zero_iff, h11]
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_AC SC I hs J1 (Fin.last SC.n) rfl hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    {
      rw [Fin.le_def, h2 k2]
      apply le_add_one_of_simplex SC I hs
    }
    rw [h2 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1)]
  rw [hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  rw [h5, h2 k1]
  suffices h6 : I 0 = J2 0 by {rw [h6]}
  rw [hJ2.1]
  unfold delete_vertex insert_index
  congr!
  simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
    not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
  rw [←hn1]
  omega
}
lemma case_B_not_last I (h1 : case_B SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I 0 = J 0 := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    congr!
    simp only [Fin.val_zero, Fin.val_last, zero_add, ite_eq_left_iff,
        not_lt, nonpos_iff_eq_zero,one_ne_zero, imp_false]
    rw [←hn1]
    omega
  }
  have h5 := (J (Fin.last SC.n) k1).is_le
  rw [h3 k1,←h4,hk1 0] at h5
  contrapose! h5
  exact lt_add_one SC.p
}
lemma case_BC_ex_unique I (hs : simplex SC n1 I) k1 q
    (hABC : ∀ i, I i k1 = q) (hBC : q ≠ 0)
    : ∃! J, I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J := by {
  have h1 k2 : I (Fin.last n1) k2 ≠ 0 := by {
    intro h11
    have h12 : k1 ≠ k2 := by {
      intro h13
      apply hBC
      rw [←hABC (Fin.last n1),h13,h11]
    }
    apply @unique_const_ABC SC n1 hn1 I hs k1 q hABC k2 h12
    apply le_antisymm
    apply monotone_1_of_simplex SC I hs
    exact Fin.zero_le (Fin.last n1)
    rw [h11]
    exact Fin.zero_le (I 0 k2)
  }
  let ins2 : SC.G := fun k ↦ (I (Fin.last n1) k) - 1
  have h22 k := Fin.val_sub_one_of_ne_zero (h1 k)
  have h21 k : (ins2 k).1 + 1 = (I (Fin.last n1) k).1  := by {
    rw [h22]
    apply Nat.sub_one_add_one ( Fin.val_ne_zero_iff.mpr (h1 k))
  }
  obtain ⟨J1, hJ1⟩ := @insert_vertex SC n1 hn1 I ins2 0
  have h3 : J1 0 ≠ I 0 := by {
    intro h12
    have h11 : (ins2 k1).1 + 1 = ins2 k1 := by {
      rw [h21 k1, hABC, ←hJ1.2,h12,hABC]
    }
    simp only [Nat.add_eq_left, one_ne_zero] at h11
  }
  have h4 : is_face SC I J1 := by {
    apply parent_simplex_case_BC SC I hs J1 hJ1.1 h3
    intro k2
    rw [hJ1.2]
    apply And.intro
    rw [Fin.le_def, ←add_le_add_iff_right 1, h21 k2]
    exact le_add_one_of_simplex SC I hs (Fin.last n1) 0 k2
    rw [h21 k2]
  }
  use J1
  simp only
  apply And.intro (And.intro hJ1.1 h4)
  intro J2 hJ2
  rw [@same_delete_index_eq_iff SC n1 hn1 _ _ _ (hJ2.1.symm.trans hJ1.1), hJ1.2]
  apply funext
  intro k1
  ext
  have h5 := last_eq_first_add_one SC J2 hJ2.2.2.1 k1
  have h6 : I (Fin.last n1) = J2 (Fin.last SC.n) := by {
    rw [hJ2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  rw [←h6, ←h21 k1] at h5
  omega
}
lemma zero_ne_last {hn1 : n1 + 1 = SC.n} : 0 ≠ Fin.last SC.n := by {
  simp only [ne_eq, Fin.zero_eq_last_iff]
  rw [←hn1]
  omega
}
lemma case_A_not_zero I (h1 : case_A SC I) J
    (h2 : I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J) : False := by {
  have h3 := last_eq_first_add_one SC J h2.2.2.1
  obtain ⟨k1, hk1⟩ := h1
  have h4 : I (Fin.last n1) = J (Fin.last SC.n) := by {
    rw [h2.1]
    unfold delete_vertex insert_index
    simp only [Fin.val_last, Fin.val_zero, not_lt_zero, ↓reduceIte]
    congr!
  }
  apply Nat.zero_ne_add_one (J 0 k1).1
  rw [←h3 k1,← h4,hk1]
  rfl
}
lemma case_ABC_count_disj {hn1 : n1 + 1 = SC.n} I k1 q
    (hABC : ∀ i, I i k1 = q) : Finset.card { J | is_face SC I J}
    = Finset.card {J | I = @delete_vertex SC n1 hn1 0 J ∧ is_face SC I J}
    + Finset.card {J | I = @delete_vertex SC n1 hn1 (Fin.last SC.n) J ∧ is_face SC I J} := by {
  have hnd : ¬ case_D SC I := by {
    contrapose! hABC
    exact hABC k1 q
  }
  rw [←Finset.card_union_of_disjoint]
  congr
  ext J
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
  apply Iff.intro
  {
    intro h1
    simp only [h1, and_true]
    rw [child_simplex_char] at h1
    obtain ⟨j1, hj1⟩ := h1
    have h2 := @case_D_iff_not_end_2 SC n1 hn1 J h1.2.1 j1
    rw [hj1,h2] at hnd
    have h3 := Decidable.or_iff_not_not_and_not.mpr hnd
    cases' h3 with h3 h3
    rw [hj1,h3]
    exact Or.inl rfl
    rw [hj1,h3]
    exact Or.inr rfl
    · exact hn1
    · exact h1.2.1
  }
  {
    intro h1
    rw [←or_and_right] at h1
    exact h1.2
  }
  apply Finset.disjoint_filter.mpr
  intro J h1 h2 h3
  apply @zero_ne_last SC n1 hn1
  apply @delete_vertex_inj SC n1 hn1 J h2.2.2.1
  rw [←h2.1,←h3.1]
}
lemma case_C_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h1 : case_C SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 2 := by {
  obtain ⟨k1,q, h1⟩  := h1
  have h2 := @case_AC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.2
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 q h1.2 h1.1.1
  rw [Fintype.existsUnique_iff_card_one] at h2 h3
  rw [case_ABC_count_disj SC I k1 q h1.2,h2,h3]
  exact hn1
}
lemma case_B_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_B SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_BC_ex_unique SC n1 hn1 I hs k1 _ h1 h4
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 (Fin.last SC.p) h1, h3]
  simp only [Nat.add_eq_left]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_B_not_last SC I h2
  exact hn1
}
lemma case_A_parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) (h2 : case_A SC I )
    : Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} = 1 := by {
  obtain ⟨k1, h1⟩  := id h2
  have h4 : Fin.last SC.p ≠ 0 := @p_ne_zero_of_cube SC n1 hn1
  have h3 := @case_AC_ex_unique SC n1 hn1 I hs k1 _ h1 h4.symm
  rw [Fintype.existsUnique_iff_card_one] at h3
  rw [case_ABC_count_disj SC I k1 0 h1, h3]
  simp only [Nat.add_eq_right]
  apply Finset.card_filter_eq_zero_iff.mpr
  intro J h5
  apply case_A_not_zero SC I h2
  exact hn1
}
end cases_ABCD
lemma boundary_is_A_or_B {hn1 : n1 + 1 = SC.n} I (hbf : @is_boundary_face SC n1 I)
    : case_A SC I ∨ case_B SC I := by {
  have hs : simplex SC n1 I := by {
    obtain ⟨J,hJ⟩ := hbf
    exact hJ.1.1
  }
  unfold is_boundary_face at hbf
  rw [Fintype.existsUnique_iff_card_one] at hbf
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  assumption
  cases' h1 with h1 h1
  rw [@case_C_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
  rw [@case_D_parent_count SC n1 hn1 I hs h1] at hbf
  simp only [OfNat.ofNat_ne_one] at hbf
}
lemma case_B_boundary {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I)
    (h1 : case_B SC I) : is_boundary_face SC I :=
  (Fintype.existsUnique_iff_card_one _).mpr (@case_B_parent_count SC n1 hn1 I hs h1)
lemma parent_count {hn1 : n1 + 1 = SC.n} I (hs : simplex SC n1 I) :
    Finset.card { J : Fin (SC.n + 1) → SC.G | is_face SC I J} ∈ {c | c = 1 ∨ c = 2} := by {
  simp only [Set.mem_ofPred_eq]
  have h1 := one_of_ABCD SC I
  rw [←or_assoc] at h1
  cases' h1 with h1 h1
  left
  cases' h1 with h2 h2
  exact @case_A_parent_count SC n1 hn1 I hs h2
  exact @case_B_parent_count SC n1 hn1 I hs h2
  right
  cases' h1 with h2 h2
  exact @case_C_parent_count SC n1 hn1 I hs h2
  exact @case_D_parent_count SC n1 hn1 I hs h2
}
end
section
section completeness
lemma complete_simplex_iff {SC} m I(hs : simplex SC m I) :
    complete_simplex SC m I ↔ ∀ c, c ≤ m → ∃ i, SC.RL (I i) = c := by {
  apply Iff.intro
  {
    intro h1 c hc
    rwa [← Set.mem_range, h1.2, Set.mem_ofPred_eq]
  }
  {
    intro c1
    apply And.intro hs
    refine Set.toFinset_inj.mp ?_
    refine (Finset.eq_iff_card_ge_of_superset ?_).mp ?_
    {
      simp only [Set.toFinset_range, Set.toFinset_subset, Finset.coe_image, Finset.coe_univ,
        Set.image_univ]
      intro c hc
      simp only [Set.mem_range, c1 c hc]
    }
    let f1 := fun (j : ℕ ) ↦ SC.RL (I (Fin.ofNat _ j))
    apply Finset.card_le_card_of_surjOn f1
    intro j h1
    simp only [Set.toFinset_range, Finset.coe_image, Finset.coe_univ, Set.image_univ,
      Set.mem_range] at h1
    obtain ⟨ i, hi⟩ := h1
    use i
    simp only [Set.coe_toFinset, Set.mem_ofPred_eq]
    apply And.intro (Fin.is_le i)
    unfold f1
    rw [← hi]
    simp only [Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
  }
}
lemma rl_inj_of_complete {SC} m I (hcs : complete_simplex SC m I):
    ∀ i1 i2, SC.RL (I i1) = SC.RL (I i2) → i1 = i2 := by {
  let f1 : Fin (m+1) → Fin (m+1) := fun j ↦ Fin.ofNat _ (SC.RL (I j))
  suffices h1 : Function.Injective f1 by {
    intro i1 i2 h2
    apply h1
    unfold f1
    rw [h2]
  }
  have h2 := hcs.2
  apply Function.Surjective.injective_of_finite
  rfl
  rw [complete_simplex_iff _ _ hcs.1] at hcs
  intro c
  obtain ⟨a, ha⟩ := hcs c (Fin.is_le c)
  use a
  unfold f1
  rw [ha]
  exact Fin.cast_val_eq_self c
}
lemma char_complete_face {SC n1 hn1} I J (hs : simplex SC SC.n J) :
    complete_simplex SC n1 I ∧ is_face SC I J
    ↔ ∃ i, I = @delete_vertex SC n1 hn1 i J
    ∧ ∀ (c:ℕ ), c ≤ n1 → ∃ i2, i2 ≠ i ∧ SC.RL (J i2) = c := by {
  apply Iff.intro
  {
    rw [child_simplex_char]
    intro h1
    obtain ⟨i, hi1 ⟩ := h1.2
    use i
    apply And.intro hi1
    intro c hc
    have h2 := (complete_simplex_iff n1 I h1.1.1).mp h1.1 c hc
    obtain ⟨j, hj⟩ := h2
    rw [← hj, hi1]
    unfold delete_vertex
    use @insert_index SC n1 hn1 i j
    apply And.intro _ rfl
    apply insert_index_ne
    exact hn1
    exact hs
  }
  {
    intro h1
    obtain ⟨i, hi1 ⟩ := h1
    have hface : is_face SC I J := by {
      rw [child_simplex_char]
      use i
      exact hi1.1
      exact hs
    }
    apply And.intro _ hface
    rw [complete_simplex_iff n1 I hface.1]
    intro c hc
    obtain ⟨i2, hi2⟩ := hi1.2 c hc
    have h3 := @almost_surjective_of_insert_index SC n1 hn1 i i2 hi2.1
    obtain ⟨j, hj⟩ := h3
    use j
    rw [hi1.1, ← hi2.2, hj]
    rfl
  }
}
lemma complete_child_uniq {SC n1} {hn1 : n1 + 1 = SC.n} J (hcs : complete_simplex SC SC.n J) :
    ∃! (I : Fin (n1+1) → SC.G), complete_simplex SC n1 I ∧ is_face SC I J := by {
  have h4 : ∃ i, SC.RL (J i) = SC.n := by {
    rw [← Set.mem_range, hcs.2]
    simp only [Set.mem_ofPred_eq, le_refl]
  }
  obtain ⟨ i, hi⟩ := h4
  let I := @delete_vertex SC n1 hn1 i J
  have hs2 : simplex SC n1 I := by {
    apply delete_vertex_simplex
    exact hcs.1
  }
  use I
  have h1 : complete_simplex SC n1 I ∧ is_face SC I J := by
  {
    rw [@char_complete_face SC n1 hn1 _ _ hcs.1]
    use i
    apply And.intro rfl
    rw [complete_simplex_iff] at hcs
    {
      intro c hc
      have h3 : c ≤ SC.n := by omega
      obtain ⟨i2, hi2 ⟩ := hcs c h3
      use i2
      apply And.intro _ hi2
      intro h4
      rw [h4, hi, ← hn1] at hi2
      rw [← hi2] at hc
      revert hc
      simp only [add_le_iff_nonpos_right, nonpos_iff_eq_zero, one_ne_zero, imp_self]
    }
    {
      exact hcs.1
    }
  }
  simp only
  apply And.intro h1
  intro I2 h2
  rw [@char_complete_face SC n1 hn1 _ _ hcs.1] at h2
  obtain ⟨ i2, hi2 ⟩ := h2
  have h2 : SC.RL (J i2) = SC.n := by {
    let c2 := SC.RL (J i2)
    suffices h3 : ¬ (c2 ≤ n1) by {
      apply le_antisymm (SC.rl_proper (J i2)).1
      omega
    }
    intro h2
    obtain ⟨i3, hi3⟩ := hi2.2 c2 h2
    apply hi3.1
    apply rl_inj_of_complete SC.n J hcs
    exact hi3.2
  }
  suffices h3 : i2 = i by {
    rw [hi2.1, h3]
  }
  apply rl_inj_of_complete SC.n J hcs
  rw [h2]
  exact (Eq.symm hi)
}
lemma incomplete_childs {SC n1} {hn1 : n1 + 1 = SC.n} J (hs : simplex SC SC.n J)
    (hnc : ¬ complete_simplex SC SC.n J):
    Even (Finset.card { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}) := by {
  let S : Finset _:= { I : Fin (n1 + 1) → SC.G | complete_simplex SC n1 I ∧ is_face SC I J}
  let c := S.card
  suffices h1 : c > 0 → c = 2 by {
    suffices h2 : Even c by {exact h2}
    by_cases h3 : c > 0
    rw [h1 h3]
    exact even_two
    use 0
    omega
  }
  intro cpos
  have h1 : Finset.Nonempty S := by {
    apply Finset.card_ne_zero.mp
    omega
  }
  obtain ⟨I1, h1 ⟩ := h1
  have hI1S := h1
  unfold S at h1
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1
  obtain ⟨i1, hi1 ⟩ := (@char_complete_face SC n1 hn1 I1 J hs).mp h1
  apply Finset.card_eq_two.mpr
  have h2 : SC.RL (J i1) ≤ n1 := by {
    by_contra h3
    apply hnc
    rw [complete_simplex_iff _ _ hs]
    intro c hc
    by_cases h4 : c ≤ n1
    {
      obtain ⟨i2, hi2 ⟩ := hi1.2 c h4
      use i2
      exact hi2.2
    }
    {
      use i1
      have h6 : c = SC.n := le_antisymm hc (le_of_eq_of_le hn1.symm (not_le.mp h4))
      rw [h6]
      apply le_antisymm (SC.rl_proper (J i1)).1
      exact le_of_eq_of_le hn1.symm (not_le.mp h3)
    }
  }
  obtain ⟨i2, hi2⟩ := hi1.2 (SC.RL (J i1)) h2
  let I2 := @delete_vertex SC n1 hn1 i2 J
  have hI2S : I2 ∈ S := by {
    unfold S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [@char_complete_face SC n1 hn1 I2 J hs]
    use i2
    apply And.intro rfl
    intro c hc
    obtain ⟨i3, hi3⟩ := hi1.2 c hc
    by_cases h4 : i3 = i2
    {
      use i1
      rw [← hi3.2,h4, hi2.2]
      exact And.intro hi2.1.symm rfl
    }
    {
      use i3
      exact And.imp_left (fun a ↦ h4) hi3
    }
  }
  use I1, I2
  apply And.intro
  {
    intro h3
    apply hi2.1
    apply @delete_vertex_inj SC n1 hn1 J hs
    rw [← hi1.1, h3]
  }
  ext I3
  simp only [Finset.mem_insert, Finset.mem_singleton]
  apply Iff.intro
  {
    intro h3
    unfold S at h3
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
    have h31 := h3
    rw [@char_complete_face SC n1 hn1 I3 J hs] at h3
    obtain ⟨ i3, hi3 ⟩ := h3
    by_contra h4
    simp only [not_or] at h4
    rw [hi1.1] at h4
    have h7 : ∀ i4, ¬ (I3 = @delete_vertex SC n1 hn1 i4 J) → i4 ≠ i3 := by {
      intro i4 h8 h9
      apply h8
      rw [hi3.1, h9]
    }
    have h5 := @almost_surjective_of_insert_index SC n1 hn1 i3
    obtain ⟨ k1, hk1 ⟩ := h5 i1 (h7 i1 h4.1)
    obtain ⟨ k2, hk2 ⟩ := h5 i2 (h7 i2 h4.2)
    apply hi2.1
    suffices h7 : k1 = k2 by {
      rw [hk1, hk2, h7]
    }
    apply rl_inj_of_complete n1 I3 h31.1
    rw [hi3.1]
    unfold delete_vertex
    rw [← hk1, ← hk2]
    exact hi2.2.symm
  }
  {
    intro h5
    cases h5
    rename_i h9
    rwa [h9]
    rename_i h9
    rwa [h9]
  }
}
lemma complete_boundary_face_last {SC n1} {hn1 : n1 + 1 = SC.n} (I : Fin (n1 + 1) → SC.G)
    (hcbf : complete_boundary_face SC I) :
    ∀ i, ∀ j, j.1 + 1 = SC.n →  (I i j).1 = SC.p := by {
  intro i j hj
  revert i
  have h3 := @boundary_is_A_or_B SC n1 hn1 I hcbf.1
  have h1 : j.1 = n1 := by omega
  have h4 : ∀ n2, n2 ≤ n1 → ∃ i, SC.RL (I i) = n2 := by {
    intro n2 hn2
    rw [← Set.mem_range, hcbf.2.2]
    simp only [Set.mem_ofPred_eq, hn2]
  }
  have h6 (j2 : Fin SC.n) : j2.1 ≤ n1 := by omega
  cases h3
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    exfalso
    obtain ⟨i, hi⟩ := h4 j2.1 (h6 j2)
    have h5 := ((SC.rl_proper (I i)).2 j2).1 (hj2 i)
    exact h5 hi
  }
  {
    rename_i h1
    obtain ⟨ j2, hj2⟩ := h1
    have hj3 i : (I i j2).1 = SC.p := by {
      rw [hj2 i]
      exact Fin.val_last SC.p
    }
    suffices h3 : j = j2 by {
      intro i
      rw [h3, hj3 i]
    }
    have h3 := SC.rl_proper
    obtain ⟨i, hi⟩ := h4 n1 (Nat.le_refl n1)
    have h5 := ((SC.rl_proper (I i)).2 j2).2 (hj3 i)
    rw [hi] at h5
    ext
    rw [h1]
    exact Nat.le_antisymm h5 (h6 j2)
  }
}
end completeness
section handshake
variable {A B : Type*}
variable [Fintype A] [Fintype B]
lemma handshake_3 (r : A → B → Prop) (c : A → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    : Odd (Finset.card {a | c a}) ↔ Odd (∑ a, Finset.card {b | r a b}) := by {
  rw [Finset.odd_sum_iff_odd_card_odd]
  rw [iff_eq_eq]
  congr
  ext a
  exact h1 a
}
lemma handshake_2 (r : A → B → Prop)
    (c : A → Prop) (d : B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c] [DecidablePred d]
    (h1 : ∀ a, c a ↔ Odd (Finset.card {b | r a b}))
    (h2 : ∀ b, d b ↔ Odd (Finset.card {a | r a b})) :
    Odd (Finset.card {a | c a}) → Odd (Finset.card {b | d b}) := by {
  intro h3
  have h5 : ∑ a, Finset.card {b | r a b} = ∑ b, Finset.card {a | r a b} := by {
    apply Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
  }
  let r2 b a := r a b
  rw [handshake_3 r2 d h2, ←h5]
  rwa [←handshake_3 r c h1]
}
lemma handshake_1 (r : A → B → Prop)
    (c1 c2 c3: A → Prop) (d1 d2: B → Prop)
    [∀ a b, Decidable (r a b)] [DecidablePred c1] [DecidablePred c2] [DecidablePred d1]
    (h1 : ∀ b, d1 b → ∃! a, c2 a ∧ r a b)
    (h2 : ∀ b, d2 b → ¬ d1 b → Even (Finset.card { a | c2 a ∧ r a b}))
    (h3 : ∀ a, c3 a → Finset.card { b | r a b} ∈ {c | c = 1 ∨ c = 2})
    (h5 : ∀ a, c1 a ↔ (∃! b, r a b) ∧ c2 a)
    (h6 : ∀ a, c2 a → c3 a) (h7 : ∀ b, ∀ a, r a b → d2 b)
    : Odd (Finset.card {a : A | c1 a}) → Odd (Finset.card {b : B | d1 b}) := by {
  let r2 a b := c2 a ∧ r a b
  apply handshake_2 r2
  {
    intro a
    rw [h5]
    by_cases p1 : c2 a
    unfold r2
    simp only [p1, and_true, true_and]
    rw [Fintype.existsUnique_iff_card_one]
    apply Iff.intro
    {
      intro p2
      use 0
      rwa [mul_zero, zero_add]
    }
    {
      intro p2
      have p3 := h3 a (h6 a p1)
      simp only [Set.mem_ofPred_eq] at p3
      cases p3
      rename_i p4
      exact p4
      rename_i p4
      rw [p4] at p2
      exfalso
      revert p2
      simp only [imp_false, Nat.not_odd_iff_even, even_two]
    }
    {
      unfold r2
      simp only [p1, and_false, false_and, Finset.filter_false, Finset.card_empty, Nat.not_odd_zero]
    }
  }
  {
    intro b
    by_cases p1 : d1 b
    {
      simp only [p1, true_iff]
      use 0
      rw [mul_zero, zero_add]
      rw [← Fintype.existsUnique_iff_card_one]
      exact h1 b p1
    }
    {
      simp only [p1, false_iff]
      intro p2
      have p5 : Finset.Nonempty {a | r2 a b} := by {
        have p3 : Odd (Finset.card { a | r2 a b}) := by {
          convert p2
        }
        apply Finset.card_ne_zero.mp
        intro p4
        revert p3
        rw [p4]
        simp only [Nat.not_odd_zero, imp_self]
      }
      have p3 : d2 b := by {
        obtain ⟨a, p6⟩ := p5
        apply h7 b a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at p6
        exact p6.2
      }
      revert p2
      have p4 := h2 b p3 p1
      simp only [imp_false, Nat.not_odd_iff_even]
      convert p4
    }
  }
}
end handshake
lemma odd_of_boundary_faces SC {n1} {hn1 : n1 + 1 = SC.n}:
    Odd (Finset.card { I : Fin (n1 + 1) → SC.G | complete_boundary_face SC I})
    → Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  -- the predicates are given explicitly so that the decidability instances of
  -- `handshake_1` can be resolved before unification determines them
  apply handshake_1 (is_face SC) (complete_boundary_face SC) (complete_simplex SC n1)
    (simplex SC n1) (complete_simplex SC SC.n) (simplex SC SC.n)
  apply @complete_child_uniq SC n1 hn1
  apply @incomplete_childs SC n1 hn1
  apply @parent_count SC n1 hn1
  {
    intro I
    rfl
  }
  exact fun _ h1 ↦ h1.1
  exact fun _ _ h1 ↦ h1.2.1
}
section induction_step
variable (SC : SpernerCube)
variable {n1 : ℕ}
def child_map (v : Fin n1 → Fin (SC.p+1) ) : SC.G := fun i ↦
  match n1 with
  | 0 => Fin.last SC.p
  | Nat.succ _ => if i.1 + 1 = SC.n then Fin.last SC.p else v (Fin.ofNat _ i.1)
lemma child_map_last (v : Fin n1 → Fin (SC.p +1 ))
    : ∀ j, j.1 + 1 = SC.n → child_map SC v j = SC.p := by {
  intro j hj
  unfold child_map
  cases n1
  rfl
  simp only [hj, ↓reduceIte, Fin.val_last]
}
lemma child_map_applied [NeZero SC.n] {hn1 : n1 + 1 = SC.n} (v : Fin n1 → Fin (SC.p + 1))
    : ∀ (i : Fin n1), child_map SC v (Fin.ofNat _ i.1) = v i := by {
  intro i
  dsimp only [child_map]
  cases n1
  exact Fin.elim0 i
  rename_i n2
  simp only [Nat.succ_eq_add_one]
  have h5 : i.1 + 1 < SC.n := by omega
  have h2 : i.1 < SC.n := by omega
  have h3 := Fin.val_cast_of_lt h2
  rw [Fin.ofNat_eq_cast, h3]
  have h6 : i.1 + 1 ≠ SC.n := by omega
  simp only [h6, ↓reduceIte, Fin.ofNat_eq_cast, Fin.cast_val_eq_self]
}
lemma child_map_inj {hn1 : n1 + 1 = SC.n }: Function.Injective (@child_map SC n1) := by {
  intro v1 v2 h1
  ext i
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  rw [← child_map_applied SC (hn1 := hn1) v1]
  rw [← child_map_applied SC (hn1 := hn1) v2]
  rw [h1]
}
lemma child_map_surj_on {hn1 : n1 + 1 = SC.n} w
    (h1 : ∀ j, j.1 + 1 = SC.n → w j = SC.p)
    : ∃ v, @child_map SC n1 v = w := by {
  have h0 : NeZero SC.n := by {
    rw [← hn1]
    exact instNeZeroNatHAdd_1
  }
  let v2 : Fin n1 → Fin (SC.p +1) := fun i ↦ w (Fin.ofNat _ i.1)
  use v2
  apply funext
  intro i
  unfold child_map
  cases n1
  {
    simp only
    have h2 := h1 0
    simp only [Fin.val_zero, zero_add] at h2 hn1
    have h3 : i = 0 := by {
      have h4 := i.2
      simp only [← hn1] at h4
      ext
      simp only [Fin.val_zero]
      exact Nat.lt_one_iff.mp h4
    }
    rw [h3]
    exact Fin.eq_of_val_eq (id (Eq.symm (h2 hn1)))
  }
  {
    rename_i n2
    have h2 := h1 i
    by_cases h3 : i.1 +1 = SC.n
    {
      simp only [h3, ↓reduceIte]
      exact Eq.symm (Fin.eq_of_val_eq (h1 i h3))
    }
    simp only [h3, ↓reduceIte, Nat.succ_eq_add_one]
    unfold v2
    congr
    simp only [Fin.ofNat_eq_cast]
    rw [Fin.val_cast_of_lt]
    exact Fin.cast_val_eq_self i
    have h4 := i.2
    simp only [← hn1] at h3 h4
    omega
  }
}
abbrev child_cube {hn1 : n1 + 1 = SC.n}: SpernerCube where
  n := n1
  p := SC.p
  RL := fun v ↦ SC.RL (child_map SC v)
  rl_proper := by {
    intro v
    have h0 : NeZero SC.n := by {
      rw [← hn1]
      exact instNeZeroNatHAdd_1
    }
    have h1 := child_map_last SC v
    have h2 := SC.rl_proper (child_map SC v)
    apply And.intro
    {
      have h3 := (h2.2 (Fin.ofNat _ n1)).2
      have h4 : n1 < SC.n := by omega
      simp only [Fin.ofNat_eq_cast] at h3
      rw [Fin.val_cast_of_lt h4] at h3
      apply h3
      apply child_map_last
      rw [Fin.val_cast_of_lt h4]
      exact hn1
    }
    intro i
    have h3 := h2.2 (Fin.ofNat _ i.1)
    rw [child_map_applied] at h3
    have h4 : (Fin.ofNat SC.n i.1).1 = i.1 := by {
      apply Fin.val_cast_of_lt
      omega
    }
    rwa [h4] at h3
    exact hn1
  }
end induction_step
lemma induction_start (SC : SpernerCube) (h0 : 0 = SC.n)
    : Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  use 0
  simp only [mul_zero, zero_add]
  rw [←Fintype.existsUnique_iff_card_one]
  let b : SC.G := fun _ ↦ 0
  let a : Fin (SC.n + 1) → SC.G := fun _ ↦ b
  use a
  simp only
  have h1 (x : Fin (SC.n+1)) : x = 0 := by {
    ext
    simp only [Fin.val_zero]
    rw [← Nat.lt_one_iff]
    apply Fin.val_lt_of_le x
    rw [←h0]
  }
  have hf (j : Fin SC.n) : False := by {
    apply Fin.elim0
    rwa [h0]
  }
  apply And.intro
  apply And.intro
  apply And.intro
  {
    intro x1 x2 _
    rw [h1 x1, h1 x2]
  }
  {
    intro i hi j
    exact False.elim ( hf j )
  }
  {
    ext i
    simp only [← h0]
    simp only [Set.mem_range, nonpos_iff_eq_zero, Set.ofPred_eq_eq_singleton, Set.mem_singleton_iff]
    have h3 : ∀ c, SC.RL (a c) = 0 := by {
      intro c
      have h2 := (SC.rl_proper (a c)).1
      simp only [← h0] at h2
      omega
    }
    apply Iff.intro
    {
      intro h2
      cases h2
      rename_i c hc
      rw [h3 c] at hc
      exact (Eq.symm hc)
    }
    {
      intro hi0
      use 0
      rw [hi0]
      exact h3 0
    }
  }
  {
    intro a2 h2
    funext i
    apply funext
    intro j
    exact False.elim ( hf j )
  }
}
theorem strong_cubical_sperner (k: ℕ ) : ∀ (SC : SpernerCube), k = SC.n →
    Odd (Finset.card { I | complete_simplex SC SC.n I}) := by {
  induction' k with k hind
  {
    intro SC hk
    exact induction_start SC hk
  }
  {
    intro SC1 hk1
    apply @odd_of_boundary_faces SC1 k hk1
    let SC2 := @child_cube SC1 k hk1
    have hnz : NeZero SC1.n := by {
      rw [← hk1]
      exact instNeZeroNatHAdd_1
    }
    have h2 : Odd (Finset.card { I | complete_simplex SC2 SC2.n I}) :=
      hind SC2 rfl
    apply Eq.mpr _ h2
    apply congrArg
    let f1 : SC2.G → SC1.G := child_map SC1
    let f2 : (Fin (k+1)→ SC2.G) → (Fin (k+1)→ SC1.G) := fun a ↦ fun b ↦ f1 (a b)
    have hf1inj : Function.Injective f1 := by {
      apply child_map_inj SC1
      rw [← hk1]
    }
    symm
    have hcomp I : complete_boundary_face SC1 (f2 I) ↔ complete_simplex SC2 SC2.n I := by {
      unfold complete_boundary_face complete_simplex
      have h_last j k: j.1 + 1 = SC1.n → f2 I k j = SC1.p := by {
        apply child_map_last
      }
      have h_bf : simplex SC1 k (f2 I) ↔ is_boundary_face SC1 (f2 I) ∧ simplex SC1 k (f2 I):= by {
        simp only [iff_and_self]
        intro hs
        apply @case_B_boundary SC1 k hk1
        exact hs
        use (Fin.ofNat _ k)
        intro i
        ext
        apply h_last
        simp [← hk1]
      }
      rw [← and_assoc, ←h_bf]
      apply and_congr
      apply and_congr
      {
        apply Iff.intro
        {
          intro h4 i1 i2 h5
          exact h4 (congrArg f1 h5)
        }
        {
          intro h4 i1 i2 h5
          apply h4
          apply hf1inj h5
        }
      }
      {
        apply forall₂_congr
        intro i hi1
        apply Iff.intro
        {
          intro h4 j
          have h6 k : (f2 I k (Fin.ofNat _ j.1)) = (I k j) := by {
            unfold f2
            apply child_map_applied
            rw [← hk1]
          }
          have h7 := h4 (Fin.ofNat _ j.1)
          rw [h6, h6, h6, h6] at h7
          exact h7
        }
        {
          intro h4 j
          by_cases h5 : j.1 + 1 = SC1.n
          {
            rw [h_last, h_last, h_last, h_last]
            simp only [le_refl, le_add_iff_nonneg_right, zero_le,
              and_self]
            repeat' exact h5
          }
          {
            have h7 : j.1 < SC2.n := by {
              show j.1 < k
              have h6 := j.2
              simp only [← hk1] at h5 h6
              omega
            }
            have hn02 : NeZero SC2.n := by {
              exact NeZero.of_gt hi1
            }
            let j2 : Fin SC2.n := (Fin.ofNat _ j.1)
            have h8 : j = (Fin.ofNat _ j2.1) := by {
              unfold j2
              simp only [Fin.ofNat_eq_cast,]
              rw [Fin.val_cast_of_lt]
              exact Eq.symm (Fin.cast_val_eq_self j)
              exact h7
            }
            have h6 k : (f2 I k j) = (I k j2) := by {
              unfold f2
              rw [h8]
              apply child_map_applied
              exact hk1
            }
            rw [h6, h6, h6, h6]
            exact h4 j2
          }
        }
      }
      exact Eq.congr_right rfl
    }
    apply Finset.card_nbij f2
    {
      intro I hI
      have hI' : complete_simplex SC2 SC2.n I :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hI)).2
      exact Finset.mem_coe.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcomp I).mpr hI'⟩)
    }
    {
      intro I1 h41 I2 h42 h5
      funext i
      apply hf1inj
      exact congrFun h5 i
    }
    {
      simp only [Finset.coe_filter, Finset.mem_univ, true_and]
      intro J
      simp only [Set.mem_ofPred_eq, Set.mem_image]
      intro h3
      have h4 : ∃ I, f2 I = J := by {
        suffices h6 : ∀ i, ∃ ii, f1 ii = J i by {
          obtain ⟨I, h5⟩  := Classical.axiomOfChoice h6
          use I
          funext i
          exact h5 i
        }
        intro i
        have h5 := @child_map_surj_on SC1 k hk1
        apply h5
        exact @complete_boundary_face_last SC1 k hk1 J h3 i
      }
      obtain ⟨I, h4⟩ := h4
      use I
      simp only [h4, and_true]
      exact Set.mem_ofPred.mpr ((hcomp I).mp (h4 ▸ h3))
    }
  }

}
theorem weaker_cubical_sperner SC : ∃ I, complete_simplex SC SC.n I := by {
  have h1 := strong_cubical_sperner SC.n SC rfl
  obtain ⟨k1, hk1⟩ := h1
  have h2 : 0 < 2 * k1 + 1 := by omega
  rw [←hk1, Finset.card_pos] at h2
  obtain ⟨I, hI1⟩ := h2
  use I
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hI1
  exact hI1
}
end
section
variable {n : ℕ}
def unit_cube := { v : Fin n → ℝ | 0 ≤ v ∧ v ≤ 1 }
noncomputable def rl_point {f : @unit_cube n → @unit_cube n} (x : @unit_cube n) : ℕ :=
  match (Finset.min { i | (f x).1 i < x.1 i ∨ x.1 i = 1}) with
    | some k => k.1
    | none => n
lemma reduced_label_props_1 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧ ∀ k,
    (@rl_point n f x = k.1 → (f x).1 k < x.1 k ∨ x.1 k = 1)
    ∧ ((f x).1 k < x.1 k ∨ x.1 k = 1 → @rl_point n f x ≤ k.1) := by {
  let s : Finset (Fin n) := {i | (f x).1 i < x.1 i ∨ x.1 i = 1}
  let minval := Finset.min s
  let rlp := match minval with
    | some k => k.1
    | none => n
  by_cases he : s = ∅
  {
    have h1 : @rl_point n f x = n := by {
      show rlp = n
      unfold rlp minval
      rw [he]
      simp only [Finset.min_empty]
    }
    rw [h1]
    simp only [le_refl, true_and]
    intro k
    have h2 : n ≠ k.1 := by omega
    simp only [h2, IsEmpty.forall_iff, true_and]
    intro h3
    have h4 : k ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact h3
    }
    rw [he] at h4
    simp only [Finset.notMem_empty] at h4
  }
  have hne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr he
  obtain ⟨m, hm⟩ := Finset.min_of_nonempty hne
  have h1 : @rl_point n f x = m.1 := by {
    show rlp = m.1
    unfold rlp minval
    rw [hm]
  }
  rw [h1]
  simp only [Fin.is_le', Fin.val_fin_le, true_and]
  intro k1
  apply And.intro
  {
    intro h2
    suffices h3 : k1 ∈ s by {
      unfold s at h3
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h3
      exact h3
    }
    apply Finset.mem_of_min
    rw [hm]
    simp only [WithTop.coe_eq_coe]
    ext
    exact h2
  }
  {
    intro h2
    have h3 : k1 ∈ s := by {
      unfold s
      simp only [Finset.mem_filter, Finset.mem_univ, h2, and_self]
    }
    exact Finset.min_le_of_eq h3 hm
  }
}
lemma reduced_label_props_2 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n)
    : @rl_point n f x ≤ n ∧
    ∀ k, (x.1 k = 0 → @rl_point n f x ≠ k.1) ∧ (x.1 k = 1 → @rl_point n f x ≤ k.1):= by {
  have h1 := reduced_label_props_1 f x
  apply And.intro h1.1
  intro k
  apply And.intro
  {
    intro h2 h3
    have h4 := (h1.2 k).1 h3
    rw [h2] at h4
    simp only [zero_ne_one, or_false] at h4
    contrapose! h4
    exact (f x).2.1 k
  }
  {
    intro h2
    apply (h1.2 k).2
    exact Or.inr h2
  }
}
lemma reduced_label_props_3 (f : @unit_cube n → @unit_cube n) (x : @unit_cube n) (k : Fin n)
    : (@rl_point n f x = k → (f x).1 k ≤ x.1 k) ∧ (@rl_point n f x > k → (f x).1 k ≥ x.1 k) := by {
  have h1 := (reduced_label_props_1 f x).2 k
  apply And.intro
  {
    intro h2
    cases h1.1 h2
    (expose_names; exact le_of_lt h)
    rename_i h3
    rw [h3]
    exact (f x).2.2 k
  }
  {
    contrapose!
    intro h2
    apply h1.2
    exact Or.inl h2
  }
}
noncomputable def discrete_map (p : ℕ ) (v : Fin n → Fin (p+1)) : @unit_cube n :=
  ⟨ fun i ↦ ((v i).1 : ℝ ) / p , by {
    unfold unit_cube
    simp only [Set.mem_ofPred_eq]
    rw [Pi.le_def, Pi.le_def, ←forall_and]
    intro i
    simp only [Pi.zero_apply, Pi.one_apply]
    apply And.intro
    exact div_nonneg (Nat.cast_nonneg' ↑(v i)) (Nat.cast_nonneg' p)
    apply div_le_one_of_le₀ ?_ (Nat.cast_nonneg' p)
    simp only [Nat.cast_le]
    exact Fin.is_le (v i)
  }⟩
noncomputable def sperner_cube_of_function (f : @unit_cube n → @unit_cube n)
  (p : ℕ ) {ppos : 0 < p} : SpernerCube where
  n := n
  p := p
  RL := fun v ↦ @rl_point _ f (discrete_map p v)
  rl_proper := by {
    intro v
    let x := discrete_map p v
    have h1 := reduced_label_props_2 f x
    apply And.intro h1.1
    intro k
    apply And.intro
    {
      intro h2
      apply (h1.2 k).1
      unfold x discrete_map
      simp only [div_eq_zero_iff, Nat.cast_eq_zero, Fin.val_eq_zero_iff]
      exact Or.inl h2
    }
    {
      intro h2
      apply (h1.2 k).2
      unfold x discrete_map
      simp only [h2]
      refine (div_eq_one_iff_eq ?_).mpr rfl
      simp only [ne_eq, Nat.cast_eq_zero]
      omega
    }
  }
lemma dist_discrete_map p (ppos: 0 < p) (v1 v2 : Fin n → Fin (p+1))
    (h1 : ∀ k, (v1 k).1 ≤ (v2 k).1 + 1 ∧ (v2 k).1 ≤ (v1 k).1 + 1) :
    dist (discrete_map p v1) (discrete_map p v2) ≤ 1 / p := by {
  let x1 := (discrete_map p v1).1
  let x2 := (discrete_map p v2).1
  show dist x1 x2 ≤ 1 / p
  refine (dist_pi_le_iff ?_).mpr ?_
  simp only [one_div, inv_nonneg, Nat.cast_nonneg]
  intro k
  have hx1 : x1 k = (v1 k).1 / p := by {rfl}
  have hx2 : x2 k = (v2 k).1 / p := by {rfl}
  rw [hx1, hx2]
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1k := (h1 k).1
  have h2k := (h1 k).2
  apply And.intro
  repeat {
    rw [sub_le_iff_le_add', ← add_div]
    have ppos2 : 0 < (p : ℝ) := Nat.cast_pos'.mpr ppos
    rwa [div_le_div_iff_of_pos_right ppos2, ←Nat.cast_add_one, Nat.cast_le]
  }
}
lemma nearby_points (f : @unit_cube n → @unit_cube n) (p0:ℕ):
    ∃ x0 : @unit_cube n, ∀ k, (f x0).1 k ≥ x0.1 k ∧
    ∃ xk : @unit_cube n, dist x0 xk ≤ 1 / ↑(p0 +1) ∧ (f xk).1 k ≤ xk.1 k := by {
  let p := p0 + 1
  have ppos : 0 < p := by omega
  let SC := @sperner_cube_of_function n f p ppos
  obtain ⟨I, h3⟩ := weaker_cubical_sperner SC
  have h4 j : j ≤ n → ∃ i, SC.RL (I i) = j := by {
    intro h4
    exact h3.2.symm.subset h4
  }
  obtain ⟨i0, hi0⟩ := h4 n (Nat.le_refl n)
  let x0 := discrete_map SC.p (I i0)
  use x0
  intro k
  apply And.intro
  {
    apply (reduced_label_props_3 f x0 k).2
    have h6 : @rl_point _ f x0 = n := by exact hi0
    rw [h6]
    simp only [gt_iff_lt, Fin.is_lt]
  }
  obtain ⟨ik, hik⟩ := h4 k.1 k.is_le'
  let xk := discrete_map SC.p (I ik)
  use xk
  apply And.intro _ $ (reduced_label_props_3 f xk k).1 hik
  unfold x0 xk
  apply dist_discrete_map p ppos
  have h5 := le_add_one_of_simplex SC I h3.1
  intro k
  exact ⟨h5 i0 ik k, h5 ik i0 k⟩
}
theorem fixed_point_unit_cube (f : C(@unit_cube n, @unit_cube n)) : ∃ x, f x = x := by {
  obtain ⟨x0s, hx0⟩ := Classical.axiomOfChoice (nearby_points f)
  have hc1 : ∃ xx : @unit_cube n, ∃ (φ:ℕ → ℕ ), StrictMono φ ∧
      Filter.Tendsto (x0s ∘ φ ) Filter.atTop (nhds xx) := by {
    have hc1 : IsCompact (@unit_cube n) := isCompact_Icc
    let x0 : ℕ → Fin n → ℝ := fun i ↦ (x0s i).1
    have h2 : ∀ i, x0 i ∈ unit_cube := fun i ↦ (x0s i).2
    obtain ⟨a, ⟨ha, ⟨φ,h3⟩ ⟩ ⟩ := hc1.isSeqCompact h2
    use ⟨a, ha⟩
    use φ
    exact And.intro h3.1 $ tendsto_subtype_rng.mpr h3.2
  }
  obtain ⟨xxx, ⟨φ, h2⟩ ⟩ := hc1
  let y0 := x0s ∘ φ
  let g : Fin n → @unit_cube n → ℝ := fun k x ↦ x.1 k
  have hc2 k : Continuous (g k) := by {
    exact (continuous_apply k).comp continuous_subtype_val
  }
  have h3 k : xxx.1 k ≤ (f xxx).1 k := by {
    show g k xxx ≤ g k (f xxx)
    have h6 :=  (hc2 k).seqContinuous h2.2
    have h7 := (hc2 k).seqContinuous $ f.2.seqContinuous h2.2
    apply le_of_tendsto_of_tendsto' h6 h7
    exact fun i ↦ (hx0 (φ i) k).1
  }
  have h4 k : (f xxx).1 k ≤ xxx.1 k := by {
    show g k (f xxx) ≤ g k xxx
    have h5 n:= (hx0 (φ n) k).2
    obtain ⟨yk, h6⟩ := Classical.axiomOfChoice h5
    have h4 : Filter.Tendsto yk Filter.atTop (nhds xxx) := by {
      apply tendsto_of_tendsto_of_dist h2.2
      have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h7 _
      {
        intro i
        apply le_trans (h6 i).1
        simp only [Nat.cast_add, Nat.cast_one, one_div]
        apply inv_anti₀ (Nat.cast_add_one_pos i)
        simp only [add_le_add_iff_right, Nat.cast_le, h2.1.le_apply]
      }
      exact fun _ ↦ dist_nonneg
    }
    have h7 := (hc2 k).seqContinuous h4
    have h8 := (hc2 k).seqContinuous $ f.2.seqContinuous h4
    apply le_of_tendsto_of_tendsto' h8 h7
    exact fun i ↦ (h6 i).2
  }
  use xxx
  ext k
  apply le_antisymm (h4 k) (h3 k)
}
end
section
lemma homeo_unit_ball {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s)
    (hni : (interior s).Nonempty):
    Nonempty (s ≃ₜ Metric.closedBall (0: V) 1) := by {
  have h1 := exists_homeomorph_image_interior_closure_frontier_eq_unitBall hcvx hni
  have h2 : Bornology.IsBounded s := IsCompact.isBounded hcmpct
  cases (h1 h2)
  rename_i e he
  have h4 := closure_eq_iff_isClosed.mpr (IsCompact.isClosed hcmpct)
  have e2 := Homeomorph.image e s
  rw [h4] at he
  rw [he.2.1] at e2
  exact Nonempty.intro e2
}
theorem homeo_of_finrank_eq {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
    (hreq : Module.finrank ℝ V = Module.finrank ℝ W) :
    Nonempty (Metric.closedBall (0: V) 1 ≃ₜ Metric.closedBall (0: W) 1) := by {
  have L := ContinuousLinearEquiv.ofFinrankEq hreq
  let pL := L ⁻¹' (Metric.closedBall (0:W) 1)
  have hpL : pL = L.toHomeomorph ⁻¹' (Metric.closedBall (0:W) 1) := rfl
  have h4 : Convex ℝ pL := Convex.linear_preimage (convex_closedBall 0 1) L.toLinearMap
  have h5 : IsCompact pL := by {
    rw [hpL,Homeomorph.isCompact_preimage]
    exact isCompact_closedBall 0 1
  }
  have h6 : (interior pL).Nonempty := by {
    rw [hpL, ← Homeomorph.preimage_interior]
    refine (Function.Surjective.nonempty_preimage ?_).mpr ?_
    exact Homeomorph.surjective L.toHomeomorph
    use 0
    rw [interior_closedBall]
    {simp only [Metric.mem_ball, dist_self, zero_lt_one]}
    {exact Ne.symm (zero_ne_one' ℝ)}
  }
  have e1 : pL ≃ₜ Metric.closedBall (0:W) 1 := by {
    rw [hpL]
    exact L.toHomeomorph.sets hpL
  }
  have h7 := homeo_unit_ball _ h4 h5 h6
  cases h7
  rename_i e2
  apply Nonempty.intro
  exact e2.symm.trans e1
}
lemma unit_cube_homeo_unit_ball {n}
    : Nonempty (Set.Icc (0 : Fin n → ℝ) 1 ≃ₜ Metric.closedBall (0 : Fin n → ℝ) 1 ) := by
  apply homeo_unit_ball _ (convex_Icc 0 1) isCompact_Icc
  have h1 : Set.Icc (0 : Fin n → ℝ) 1 = Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1) := by
    ext x; simp [Set.mem_Icc, Pi.le_def]
  rw [h1, interior_pi_set Set.finite_univ]
  exact Set.univ_pi_nonempty_iff.mpr fun _ => by
    rw [interior_Icc]; exact ⟨1/2, by norm_num, by norm_num⟩
lemma homeo_unit_cube_of_convex_compact {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s: Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : s.Nonempty)
    : ∃ k, Nonempty (s ≃ₜ Set.Icc (0 : Fin k → ℝ) 1) := by {
  have := hne.coe_sort
  let W := affineSpan ℝ s
  obtain ⟨ps, hps⟩ := hne
  let pss : W := ⟨ps, mem_affineSpan ℝ hps⟩
  let g2 := AffineIsometryEquiv.constVSub ℝ pss
  let g1 : W → V := fun x ↦ x.1
  let s2 := g1 ⁻¹' s
  let s3 := g2.symm ⁻¹' s2
  have h32 : Convex ℝ s3 := by {
    exact hcvx.affine_preimage
      ((affineSpan ℝ s).subtype.comp
      (AffineIsometryEquiv.constVSub ℝ pss).symm.toAffineMap)
  }
  have h34 : (interior s3).Nonempty := by {
    refine (Convex.interior_nonempty_iff_affineSpan_eq_top h32).mpr ?_
    unfold s3
    rw [←AffineIsometryEquiv.coe_toAffineEquiv]
    rw [← AffineSubspace.comap_span]
    rw [affineSpan_coe_preimage_eq_top]
    rfl
  }
  let g3 := g1.comp g2.symm
  have h4 : Topology.IsEmbedding g3 := by {
    apply Topology.IsEmbedding.subtypeVal.comp g2.symm.toHomeomorph.isEmbedding
  }
  have h5 : Set.MapsTo g3 s3 s := by {
    intro w h1
    unfold s3 s2 at h1
    rwa [Set.mem_preimage, Set.mem_preimage] at h1
  }
  have h6 : Function.Surjective (Set.MapsTo.restrict g3 s3 s h5) := by {
    refine (Set.MapsTo.restrict_surjective_iff h5).mpr ?_
    refine Set.SurjOn.comp_right ?_ ?_
    exact AffineIsometryEquiv.surjective g2.symm
    intro v h1
    refine (Set.mem_image g1 (g1 ⁻¹' s) v).mpr ?_
    have h11 : v ∈ affineSpan ℝ s := mem_affineSpan ℝ h1
    use ⟨v, h11⟩
    simp only [Set.mem_preimage]
    apply And.intro h1 rfl
  }
  let e1 := (h4.restrict h5).toHomeomorphOfSurjective h6
  have h31 : IsCompact s3 := by {
    have h51 : _ → IsCompact Set.univ := (Homeomorph.isCompact_image e1).mp
    simp only [Set.image_univ, EquivLike.range_eq_univ] at h51
    apply isCompact_iff_isCompact_univ.mpr
    apply h51 $ isCompact_iff_isCompact_univ.mp hcmpct
  }
  obtain ⟨e2⟩ := homeo_unit_ball s3 h32 h31 h34
  let k := Module.finrank ℝ W.direction
  obtain ⟨e3⟩ := @unit_cube_homeo_unit_ball k
  have h2 : k = Module.finrank ℝ (Fin k → ℝ) := (Module.finrank_fin_fun ℝ).symm
  obtain ⟨e4⟩ := homeo_of_finrank_eq h2
  let e5 := (e1.symm.trans e2).trans (e4.trans e3.symm)
  use k
  exact Nonempty.intro e5
}
end
section
theorem brouwer_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    : ∀ (s : Set V), Convex ℝ s → IsCompact s → Set.Nonempty s →
    ∀ (f : C(s, s)), ∃ x, f x = x := by {
  intro s hcvx hcmpct hne f
  obtain ⟨k, ⟨e⟩ ⟩ := homeo_unit_cube_of_convex_compact s hcvx hcmpct hne
  let g := (toContinuousMap e).comp (f.comp (toContinuousMap e.symm))
  obtain ⟨y, hy⟩ := @fixed_point_unit_cube k g
  use (toContinuousMap e.symm) y
  have h1 : e.symm (e (f (e.symm y))) = e.symm y := congrArg e.symm hy
  rwa [e.symm_apply_apply] at h1
}
end
section
open Filter
def closedGraph {X Y} [TopologicalSpace X] [TopologicalSpace Y] (f : X → Set Y) : Prop :=
    IsClosed { z : X × Y | z.2 ∈ f z.1}
def convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
  (x : V) (a : Fin k → ℝ) (y: Fin k → V) : Prop :=
  (∀ i, 0 ≤ a i) ∧ ∑ i, a i = 1 ∧ x = ∑ i, a i • y i
lemma mem_of_convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
  (x : V) {a : Fin k → ℝ} {y: Fin k → V} (h0 : convex_comb x a y)
  s (h1 : Convex ℝ s) (h2 : ∀ i, y i ∈ s): x ∈ s := by {
  unfold convex_comb at h0
  rw [h0.2.2]
  apply Convex.sum_mem h1 (fun i _ ↦ h0.1 i) h0.2.1 fun i a ↦ h2 i
}
lemma sub_ICC_of_convex_comb {V : Type*} {k: ℕ} [AddCommGroup V] [Module ℝ V]
    (x : V) {a : Fin k → ℝ} {y: Fin k → V} (h0 : convex_comb x a y)
    : a ∈ Set.Icc 0 1 := by {
  simp only [Set.mem_Icc]
  apply And.intro h0.1
  have h2 := h0.1
  have h1 := h0.2.1
  intro i
  simp only [Pi.one_apply]
  rw [←h1]
  apply Finset.single_le_sum (fun i a ↦ h2 i)
  simp only [Finset.mem_univ]
}
lemma caratheodory_1 {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) k (h1 : k = Module.finrank ℝ V) {x} (h2 : x ∈ convexHull ℝ s)
    : ∃ (z : Fin (k+1)→ V), ∃ a, Set.range z ⊆ s ∧ convex_comb x a z := by {
  obtain ⟨I ,hI,z1,α, h3⟩  := eq_pos_convex_span_of_mem_convexHull h2
  have h4 : hI.card ≤ k + 1 := by {
    apply le_trans $ AffineIndependent.card_le_finrank_succ h3.2.1
    rw [h1,add_le_add_iff_right]
    exact Submodule.finrank_le (vectorSpan ℝ (Set.range z1))
  }
  let g1 := hI.equivFin
  let g2 : Fin (hI.card) → Fin (k+1) := fun i ↦ Fin.ofNat _ i.1
  let g3 := g2 ∘ g1
  have hg3 : Function.Injective g3 := by {
    unfold g3
    refine (Equiv.injective_comp g1 g2).mpr ?_
    intro i1 i2 h5
    unfold g2 at h5
    simp only [Fin.ofNat_eq_cast] at h5
    rw [←Fin.val_eq_val] at h5 ⊢
    rwa [Fin.val_cast_of_lt, Fin.val_cast_of_lt] at h5 <;> omega
  }
  have hsne : s.Nonempty := convexHull_nonempty_iff.mp (Set.nonempty_of_mem h2)
  obtain ⟨sdef, hsdef⟩ := hsne
  let β := Function.extend g3 α (fun _ ↦ 0)
  let z2 := Function.extend g3 z1 (fun _ ↦ sdef)
  have h5 : Set.range z2 ⊆ s := by {
    intro y hy
    obtain ⟨i1, hi1⟩ := hy
    rw [← hi1]
    unfold z2
    by_cases h5 : ∃ i2, g3 i2 = i1
    {
      apply h3.1
      obtain ⟨i2, hi2⟩ := h5
      use i2
      rw [←hi2,Function.Injective.extend_apply hg3]
    }
    rwa [Function.extend_apply' _ _ _ h5]
  }
  use z2, β
  have h6 : ∑ i, β i = 1 := by {
    rw [←h3.2.2.2.1]
    symm
    apply Fintype.sum_of_injective g3 hg3
    exact fun i a ↦ Function.extend_apply' α (fun x ↦ 0) i a
    exact fun i ↦ Eq.symm (Function.Injective.extend_apply hg3 α (fun x ↦ 0) i)
  }
  have h7 : x = ∑ i, β i • z2 i := by {
    rw [←h3.2.2.2.2]
    apply Fintype.sum_of_injective g3 hg3
    intro i h7
    simp only [smul_eq_zero]
    exact Or.inl $ Function.extend_apply' α (fun x ↦ 0) i h7
    intro i
    unfold β z2
    rw [Function.Injective.extend_apply hg3,Function.Injective.extend_apply hg3]
  }
  have h9 i : 0 ≤ β i := by {
    unfold β
    have h12 : 0 ≤ α := fun i ↦ le_of_lt (h3.2.2.1 i)
    apply Function.extend_nonneg h12
    rfl
  }
  apply And.intro h5
  apply And.intro h9 (And.intro h6 h7)
}
lemma set_valued_map_approx_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcmpct : IsCompact s) (hcvx : Convex ℝ s) (hne : s.Nonempty) (f : s → Set V)
    (h1 : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty)
    k (hk : k = Module.finrank ℝ V) (eps : ℝ ) (heps : 0 < eps)
    : ∃ a : s, ∃ (y : Fin (k+1)→ s), ∃ z, ∃ α, convex_comb a.1 α z
    ∧ ∀ i, dist a (y i) < eps ∧ (z i ) ∈ f (y i)  := by {
  let eb (x : s) := Metric.ball x eps
  let G : s → Set V := fun x ↦ convexHull ℝ {z | ∃ y, dist x y < eps ∧ z ∈ f y}
  have hG1 : ∀ x, Convex ℝ (G x) := by {
    intro x
    exact convex_convexHull ℝ {z | ∃ y, dist x y < eps ∧ z ∈ f y}
  }
  have : CompactSpace ↑s := isCompact_iff_compactSpace.mp hcmpct
  have h2 := exists_continuous_forall_mem_convex_of_local_const hG1
  have h3 : ∃ g : C(s, V), ∀ x, g x ∈ G x := by {
    apply h2
    intro x
    obtain ⟨z, hz⟩ := (h1 x).2.2
    use z
    apply Metric.eventually_nhds_iff.mpr
    use eps
    apply And.intro heps
    intro y h3
    apply subset_convexHull
    use x
  }
  obtain ⟨g, hg⟩ := h3
  have h6 : ∀ x, g x ∈ s := by {
      intro x
      suffices h6 : G x ⊆ s  by {exact h6 (hg x)}
      unfold G
      apply convexHull_min _ hcvx
      intro z h5
      obtain ⟨y, hy⟩ := h5
      apply (h1 y).1 hy.2
    }
  have h5 : ∃ x, g x = x := by {
    let g2 : s → s := fun x ↦ ⟨g x, h6 x⟩
    have h7 : Continuous g2 := Continuous.subtype_mk g.continuous h6
    let g3 : C(s,s) := ⟨g2, h7⟩
    have brouwer_fpt := brouwer_fixed_point s hcvx hcmpct hne g3
    obtain ⟨x, hx⟩ := brouwer_fpt
    use x
    nth_rewrite 2 [←hx]
    rfl
  }
  obtain ⟨a, ha⟩ := h5
  have h5 : a.1 ∈ G a := by {
    rw [←ha]
    exact hg a
  }
  obtain ⟨z, ⟨α, h7⟩ ⟩ := caratheodory_1 _ k hk h5
  use a
  have h8 i : ∃ y, dist a y < eps ∧ (z i) ∈ f y := by {
    apply h7.1
    use i
  }
  obtain ⟨y, hy⟩ := Classical.axiomOfChoice h8
  use y, z, α
  tauto
}
theorem kakutani_fixed_point {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (s : Set V) (hcvx : Convex ℝ s) (hcmpct : IsCompact s) (hne : Set.Nonempty s)
    (f : s → Set V) (hcg : closedGraph f)
    (h1 : ∀ x, f x ⊆ s ∧ Convex ℝ (f x) ∧ (f x).Nonempty)
    : ∃ x : s, x.1 ∈ f x := by {
  let k := Module.finrank ℝ V
  have h2 := set_valued_map_approx_fixed_point s hcmpct hcvx hne f h1 k rfl
  have h31 (i : ℕ) : 0 < (1:ℝ )/(i+1) := Nat.one_div_pos_of_nat
  have h3 (i : ℕ) := h2 ((1:ℝ )/(i + 1)) (h31 i)
  have h5 i := Prod.exists'.mpr (Prod.exists'.mpr (Prod.exists'.mpr (h3 i)))
  obtain ⟨B,h6⟩ := Classical.axiomOfChoice h5
  clear h2 h3 h5
  let Btype := ((↑s × (Fin (k + 1) → ↑s)) × (Fin (k + 1) → V)) × (Fin (k + 1) → ℝ)
  let sB : Set Btype := (Set.univ ×ˢ {x | ∀ i, x i ∈ s}) ×ˢ (Set.Icc 0 1)
  have hBc : IsCompact sB := by {
    have : CompactSpace ↑s := isCompact_iff_compactSpace.mp hcmpct
    apply IsCompact.prod
    apply IsCompact.prod
    {
      apply isCompact_univ_iff.mpr
      apply instCompactSpaceProd
    }
    exact isCompact_pi_infinite fun i ↦ hcmpct
    exact isCompact_Icc
  }
  have h4 i : B i ∈ sB := by {
    unfold sB
    apply And.intro
    apply And.intro trivial
    intro i2
    apply (h1 ((B i).1.1.2 i2)).1
    exact ((h6 i).2 i2).2
    exact sub_ICC_of_convex_comb _ (h6 i).1
  }
  obtain ⟨B0, hB0, φ, h3⟩ := hBc.isSeqCompact h4
  let A := B ∘ φ
  have hA2 : Tendsto A atTop (nhds B0) := h3.2
  let x i := (A i).1.1.1
  let y j i := (A i).1.1.2 j
  let z j i := (A i).1.2 j
  let α j i := (A i).2 j
  let xxx := B0.1.1.1
  have ha2 j : Tendsto (α j) atTop (nhds (B0.2 j)) := by {
    exact (continuous_apply j).seqContinuous (Tendsto.snd_nhds hA2)
  }
  have hz2 j : Tendsto (z j) atTop (nhds (B0.1.2 j)) := by {
    exact (continuous_apply j).seqContinuous (Tendsto.fst_nhds hA2).snd_nhds
  }
  have hx2 : Tendsto x atTop (nhds xxx) :=  (Tendsto.fst_nhds hA2).fst_nhds.fst_nhds
  have hy2 j: Tendsto (y j) atTop (nhds xxx) := by {
    have h8 i : dist (x i) (y j i) < 1 / (↑(φ i) + 1) := ((h6 (φ i)).2 j).1
    have h7 := @tendsto_one_div_add_atTop_nhds_zero_nat ℝ _ _ _ _
    apply tendsto_of_tendsto_of_dist hx2
    apply squeeze_zero (fun _ ↦ dist_nonneg) _ h7
    intro i
    apply le_trans (le_of_lt (h8 i))
    simp only [one_div]
    apply inv_anti₀ (Nat.cast_add_one_pos i)
    simp only [add_le_add_iff_right, Nat.cast_le]
    exact h3.1.le_apply
  }
  have h8 j : B0.1.2 j ∈ f (xxx) := by {
    let yzj i := (y j i, z j i)
    have h10 i: yzj i ∈ {x | x.2 ∈ f x.1} := ((h6 (φ i)).2 j).2
    have h11 : Tendsto yzj atTop (nhds (xxx, B0.1.2 j))
        := Tendsto.prodMk_nhds (hy2 j) (hz2 j)
    exact hcg.isSeqClosed h10 h11
  }
  have h9 : convex_comb xxx.1 B0.2 B0.1.2 := by {
    apply And.intro
    {
      intro j
      apply ge_of_tendsto' (ha2 j)
      exact fun i ↦ (h6 (φ i)).1.1 j
    }
    apply And.intro
    {
      have h12 := tendsto_finsetSum Finset.univ (fun i _ ↦ ha2 i)
      have h11 i : ∑ c, α c i = 1 := (h6 (φ i)).1.2.1
      simp only [h11, tendsto_const_nhds_iff] at h12
      exact h12.symm
    }
    have h11 i : x i = ∑ j, α j i • z j i := (h6 (φ i)).1.2.2
    have h12 j := Tendsto.smul (ha2 j) (hz2 j)
    have h13 := tendsto_finsetSum Finset.univ (fun i _ ↦ h12 i)
    simp only [← h11] at h13
    have h14 : Tendsto (fun i ↦ (x i).1) atTop (nhds xxx.1) := by {
      apply continuous_subtype_val.seqContinuous hx2
    }
    apply tendsto_nhds_unique h14 h13
  }
  use xxx
  apply mem_of_convex_comb xxx.1 h9 _ (h1 xxx).2.1 h8
}
end
end Topology617
namespace Game617
open Finset
open scoped Classical
noncomputable section
section
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
theorem equilibrium (S : Set V) (co : Convex ℝ S) (cp : IsCompact S) (ne : S.Nonempty)
    (f : V → V → ℝ) (ct : Continuous (fun p : V × V => f p.1 p.2))
    (aff : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a+b=1 →
      f x (a • y + b • z) = a * f x y + b * f x z) :
    ∃ x ∈ S, ∀ y ∈ S, f x y ≤ f x x := by
  let F : S → Set V := fun x => {y | y ∈ S ∧ ∀ z ∈ S, f x z ≤ f x y}
  have cl : Topology617.closedGraph F := by
    have eq : {p : S × V | p.2 ∈ F p.1} =
        {p : S × V | p.2 ∈ S} ∩ (⋂ z ∈ S, {p : S × V | f p.1 z ≤ f p.1 p.2}) := by
      ext p
      simp [F]
    rw [Topology617.closedGraph,eq]
    refine (cp.isClosed.preimage continuous_snd).inter (isClosed_iInter fun i =>
      isClosed_iInter fun _ => isClosed_le ?_ ?_)
    · exact ct.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_const)
    · exact ct.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  have map (x : S) : F x ⊆ S ∧ Convex ℝ (F x) ∧ (F x).Nonempty := by
    refine ⟨fun y hy => hy.1,?_,?_⟩
    · intro y hy z hz a b ha hb hab
      refine ⟨co hy.1 hz.1 ha hb hab,?_⟩
      intro i hi
      rw [aff _ x.property _ hy.1 _ hz.1 a b ha hb hab]
      linarith only [congrArg (· * f x i) hab,
        mul_le_mul_of_nonneg_left (hy.2 i hi) ha,mul_le_mul_of_nonneg_left (hz.2 i hi) hb]
    · have g : Continuous (f x) := ct.comp (continuous_const.prodMk continuous_id)
      obtain ⟨y,hy,m⟩ := cp.exists_isMaxOn ne g.continuousOn
      exact ⟨y,hy,fun _ hi => m hi⟩
  obtain ⟨x,hx⟩ := Topology617.kakutani_fixed_point S co cp ne F cl map
  exact ⟨x,x.property,hx.2⟩
end
section
variable {U D T : Type} [NormedAddCommGroup U] [NormedSpace ℝ U] [FiniteDimensional ℝ U] [NormedAddCommGroup D] [NormedSpace ℝ D] [FiniteDimensional ℝ D] [NormedAddCommGroup T] [NormedSpace ℝ T] [FiniteDimensional ℝ T]
theorem saddle_point (X : Set U) (Y : Set D) (Z : Set T)
    (cx : Convex ℝ X) (cy : Convex ℝ Y) (cz : Convex ℝ Z)
    (kx : IsCompact X) (ky : IsCompact Y) (kz : IsCompact Z)
    (nx : X.Nonempty) (ny : Y.Nonempty) (nz : Z.Nonempty)
    (f : U → D → T → ℝ) (h : D → T → T → ℝ)
    (cf : Continuous (fun p : U × D × T => f p.1 p.2.1 p.2.2))
    (ch : Continuous (fun p : D × T × T => h p.1 p.2.1 p.2.2))
    (af : ∀ u v y t (a b : ℝ), a+b=1 → f (a • u + b • v) y t = a*f u y t+b*f v y t)
    (bf : ∀ u y w t (a b : ℝ), a+b=1 → f u (a • y + b • w) t = a*f u y t+b*f u w t)
    (ah : ∀ y t v w (a b : ℝ), a+b=1 → h y t (a • v + b • w) = a*h y t v+b*h y t w) :
    ∃ u ∈ X, ∃ y ∈ Y, ∃ t ∈ Z,
      (∀ v ∈ X, f v y t ≤ f u y t) ∧
      (∀ d ∈ Y, f u y t ≤ f u d t) ∧
      (∀ z ∈ Z, h y t z ≤ h y t t) := by
  let S := X ×ˢ (Y ×ˢ Z)
  let g := fun (p q : U × D × T) =>
    f q.1 p.2.1 p.2.2 - f p.1 q.2.1 p.2.2 + h p.2.1 p.2.2 q.2.2
  have ct : Continuous (fun p : (U × D × T) × (U × D × T) => g p.1 p.2) := by
    have a : Continuous (fun p : (U × D × T) × (U × D × T) => (p.2.1,p.1.2)) := by fun_prop
    have b : Continuous (fun p : (U × D × T) × (U × D × T) => (p.1.1,p.2.2.1,p.1.2.2)) :=
      by fun_prop
    have c : Continuous (fun p : (U × D × T) × (U × D × T) => (p.1.2.1,p.1.2.2,p.2.2.2)) :=
      by fun_prop
    exact ((cf.comp a).sub (cf.comp b)).add (ch.comp c)
  have aff (p : U × D × T) (_ : p ∈ S) (q : U × D × T) (_ : q ∈ S)
      (r : U × D × T) (_ : r ∈ S) (a b : ℝ) (_ : 0 ≤ a) (_ : 0 ≤ b) (e : a+b=1) :
      g p (a • q+b • r) = a*g p q+b*g p r := by
    simp only [g,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd]
    rw [af _ _ _ _ _ _ e,bf _ _ _ _ _ _ e,ah _ _ _ _ _ _ e]
    ring
  obtain ⟨⟨u,y,t⟩,⟨hu,hy,ht⟩,opt⟩ := equilibrium S (cx.prod (cy.prod cz))
    (kx.prod (ky.prod kz)) (nx.prod (ny.prod nz)) g ct aff
  refine ⟨u,hu,y,hy,t,ht,?_,?_,?_⟩
  · intro v hv
    have p := opt (v,y,t) ⟨hv,hy,ht⟩
    dsimp only [g] at p
    linarith
  · intro d hd
    have p := opt (u,d,t) ⟨hu,hd,ht⟩
    dsimp only [g] at p
    linarith
  · intro z hz
    simpa [g] using opt (u,y,z) ⟨hu,hy,hz⟩
end
abbrev Moment (I : Type) := I → I → ℝ
variable {I : Type} {Q R : Moment I} {w y t r : I → ℝ}
def pureM (x : I → ℝ) : Moment I := fun i j => x i*x j
def LinearTest (f : Moment I → ℝ) :=
  ∀ (P Q : Moment I) (a b : ℝ), f (a • P + b • Q) = a * f P + b * f Q
def Gram (Q : Moment I) :=
  ∀ f : Moment I →ₗ[ℝ] ℝ, (∀ x, 0 ≤ f (pureM x)) → 0 ≤ f Q
namespace Gram
lemma check (h : Gram Q) (f : Moment I → ℝ) (lin : LinearTest f)
    (pos : ∀ x, 0 ≤ f (pureM x)) : 0 ≤ f Q := by
  let g : Moment I →ₗ[ℝ] ℝ := {
    toFun := f
    map_add' := fun x y => by simpa using lin x y 1 1
    map_smul' := fun a x => by simpa using lin x 0 a 0 }
  exact h g pos
lemma zero : Gram (0 : Moment I) := fun f _ => by rw [map_zero]
lemma pure (x : I → ℝ) : Gram (pureM x) := fun _ p => p x
lemma combo (h : Gram Q) (g : Gram R) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Gram (a • Q + b • R) := by
  intro f p
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (h _ p)) (mul_nonneg hb (g _ p))
lemma diag (h : Gram Q) (i : I) : 0 ≤ Q i i := h.check (fun M => M i i)
  (fun _ _ _ _ => rfl) (fun _ => mul_self_nonneg _)
lemma bound (h : Gram Q) (i j : I) : |Q i j| ≤ Q i i + Q j j := by
  have p := h.check (fun M => M i i + M j j + 2*M i j)
    (by intro A B a b; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (fun x => by unfold pureM; linarith only [sq_nonneg (x i+x j)])
  have q := h.check (fun M => M i i + M j j - 2*M i j)
    (by intro A B a b; simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring)
    (fun x => by unfold pureM; linarith only [sq_nonneg (x i-x j)])
  exact abs_le.mpr ⟨by linarith,by linarith⟩
lemma closed [Fintype I] : IsClosed {Q : Moment I | Gram Q} := by
  have e : {Q : Moment I | Gram Q} =
      ⋂ f : Moment I →ₗ[ℝ] ℝ, ⋂ _ : ∀ x, 0 ≤ f (pureM x), {Q | 0 ≤ f Q} := by
    ext Q
    simp [Gram]
  rw [e]
  exact isClosed_iInter fun f => isClosed_iInter fun _ =>
    isClosed_le continuous_const f.continuous_of_finiteDimensional
end Gram
variable [Fintype I]
def volume (w : I → ℝ) (Q : Moment I) := ∑ i, w i * Q i i
def domain (w : I → ℝ) (M : ℝ) : Set (Moment I) := {Q | Gram Q ∧ volume w Q ≤ M}
lemma volume_linear (w : I → ℝ) : LinearTest (volume w) := by
  intro A B a b
  unfold volume
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by simp [mul_add,mul_left_comm]
lemma volume_cont (w : I → ℝ) : Continuous (volume w) := by
  unfold volume
  fun_prop
lemma volume_nonneg (pw : ∀ i, 0 < w i) (h : Gram Q) : 0 ≤ volume w Q :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (h.diag i)
lemma volume_pure (w y : I → ℝ) : volume w (pureM y) = ∑ i, w i * (y i)^2 := by
  simp [volume,pureM,pow_two]
lemma domain_convex (w : I → ℝ) (M : ℝ) : Convex ℝ (domain w M) := by
  intro P hP Q hQ a b ha hb hab
  refine ⟨hP.1.combo hQ.1 ha hb,?_⟩
  rw [volume_linear w]
  linarith only [congrArg (· * M) hab,mul_le_mul_of_nonneg_left hP.2 ha,
    mul_le_mul_of_nonneg_left hQ.2 hb]
lemma domain_zero (w : I → ℝ) {M : ℝ} (h : 0 ≤ M) : (0 : Moment I) ∈ domain w M :=
  ⟨Gram.zero,by simpa [volume]⟩
lemma domain_compact (pw : ∀ i, 0 < w i) (M : ℝ) : IsCompact (domain w M) := by
  let B := fun i j => M/w i + M/w j
  refine (isCompact_Icc (a:=-B) (b:=B)).of_isClosed_subset
    (Gram.closed.inter (isClosed_le (volume_cont w) continuous_const)) ?_
  intro Q hQ
  have j (i : I) : Q i i ≤ M/w i := by
    rw [le_div_iff₀ (pw i),mul_comm]
    exact (single_le_sum (f:=fun k => w k*Q k k)
      (fun k _ => mul_nonneg (pw k).le (hQ.1.diag k)) (mem_univ i)).trans hQ.2
  have b (i k : I) : -B i k ≤ Q i k ∧ Q i k ≤ B i k :=
    abs_le.mp ((hQ.1.bound i k).trans (add_le_add (j i) (j k)))
  exact ⟨fun i k => (b i k).1,fun i k => (b i k).2⟩
lemma domain_raise (pw : ∀ i, 0 < w i) {M : ℝ} (h : Gram Q) (c : volume w Q < M)
    (x : I → ℝ) :
    ∃ a : ℝ, 0 < a ∧ Q + a • pureM x ∈ domain w M := by
  have p := volume_nonneg pw (Gram.pure x)
  let a := (M-volume w Q)/(volume w (pureM x)+1)
  have pa : 0 < a := div_pos (sub_pos.mpr c) (by linarith)
  have y : a*(volume w (pureM x)+1) = M-volume w Q :=
    div_mul_cancel₀ _ (by linarith)
  refine ⟨a,pa,?_⟩
  rw [← one_smul ℝ Q]
  refine ⟨h.combo (Gram.pure x) zero_le_one pa.le,?_⟩
  rw [volume_linear w]
  linarith only [y,pa]
def spend (w y : I → ℝ) := ∑ i, w i * y i
def fees (w : I → ℝ) (M : ℝ) : Set (I → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ spend w y ≤ M}
lemma spend_combo (w y t : I → ℝ) (a b : ℝ) :
    spend w (a • y + b • t) = a*spend w y + b*spend w t := by
  unfold spend
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mul_add,mul_left_comm]
lemma spend_nn (pw : ∀ i, 0 < w i) (ny : ∀ i, 0 ≤ y i) : 0 ≤ spend w y :=
  sum_nonneg fun i _ => mul_nonneg (pw i).le (ny i)
lemma fees_convex (w : I → ℝ) (M : ℝ) : Convex ℝ (fees w M) := by
  intro y p t q a b ha hb e
  refine ⟨fun i => add_nonneg (mul_nonneg ha (p.1 i)) (mul_nonneg hb (q.1 i)),?_⟩
  rw [spend_combo]
  linarith only [mul_le_mul_of_nonneg_left p.2 ha,mul_le_mul_of_nonneg_left q.2 hb,
    congrArg (· * M) e]
lemma fees_zero (w : I → ℝ) {M : ℝ} (h : 0 ≤ M) : (0 : I → ℝ) ∈ fees w M :=
  ⟨fun _ => le_rfl,by simpa [spend]⟩
lemma fees_compact (pw : ∀ i, 0 < w i) (M : ℝ) : IsCompact (fees w M) := by
  have e : fees w M = Set.Ici 0 ∩ {y | spend w y ≤ M} := rfl
  rw [e]
  refine (isCompact_Icc (a:= (0 : I → ℝ)) (b:=fun i => M / w i)).of_isClosed_subset
    (isClosed_Ici.inter (isClosed_le (by unfold spend; fun_prop) continuous_const)) ?_
  intro y h
  refine ⟨h.1,fun i => ?_⟩
  rw [le_div_iff₀ (pw i),mul_comm]
  exact (single_le_sum (f:=fun k => w k*y k)
    (fun k _ => mul_nonneg (pw k).le (h.1 k)) (mem_univ i)).trans h.2
lemma fees_raise (pw : ∀ i, 0 < w i) {M : ℝ} (p : ∀ i, 0 ≤ y i) (c : spend w y < M)
    (t : I → ℝ) (nt : ∀ i, 0 ≤ t i) :
    ∃ a : ℝ, 0 < a ∧ y + a • t ∈ fees w M := by
  have nn := spend_nn pw nt
  let a := (M-spend w y)/(spend w t+1)
  have pa : 0 < a := div_pos (sub_pos.mpr c) (by linarith)
  have j : a*(spend w t+1) = M-spend w y := div_mul_cancel₀ _ (by linarith)
  refine ⟨a,pa,fun i => add_nonneg (p i) (mul_nonneg pa.le (nt i)),?_⟩
  rw [← one_smul ℝ y,spend_combo]
  linarith only [j,pa]
omit [Fintype I] in
lemma box_best (E : Finset I) (w y : I → ℝ) {M : ℝ} (by' : y ∈ Set.Icc 0 (fun _ => M))
    (best : ∀ x ∈ Set.Icc 0 (fun _ => M), (∑ i ∈ E, w i*x i) ≤ ∑ i ∈ E, w i*y i)
    {i : I} (hi : i ∈ E) :
    w i * M ≤ w i * y i ∧ 0 ≤ w i*y i := by
  have h (a : ℝ) (na : 0 ≤ a) (ua : a ≤ M) : w i * a ≤ w i * y i := by
    let x := fun j => if j=i then a else y j
    have low (j : I) : 0 ≤ x j := by unfold x; split; exact na; exact by'.1 _
    have high (j : I) : x j ≤ M := by unfold x; split; exact ua; exact by'.2 _
    have eq (j : I) : w j*x j = (if j=i then w i*a - w i*y i else 0) + w j*y j := by
      by_cases e : j=i <;> simp [x,e]
    have s := best x ⟨low,high⟩
    simp only [eq,sum_add_distrib,sum_ite_eq',if_pos hi] at s
    linarith
  have nm := (by'.1 i).trans (by'.2 i)
  exact ⟨h M nm le_rfl,by simpa using h 0 le_rfl nm⟩
structure Tester (I : Type) where
  diag : (I → ℝ) → I → Moment I → ℝ
  pair : (I → ℝ) → I × I → Moment I → ℝ
  cdiag : ∀ i, Continuous (fun p : (I → ℝ) × Moment I => diag p.1 i p.2)
  cpair : ∀ i, Continuous (fun p : (I → ℝ) × Moment I => pair p.1 i p.2)
  lin : ∀ t i, LinearTest (pair t i)
namespace Tester
variable (S : Tester I) {E : Finset (I × I)} {θ : ℝ} {u : I × I → ℝ} {c : I → ℝ}
def price (r : I → ℝ) (e : I × I) := 1-r e.1-r e.2
def value (S : Tester I) (r t : I → ℝ) (p : (I → ℝ) × Moment I) (e : I × I) :=
  price r e - p.1 e.1 - p.1 e.2 - S.pair t e p.2
def payoff (S : Tester I) (E : Finset (I × I)) (w r : I → ℝ) (u : I × I → ℝ)
    (p : (I → ℝ) × Moment I) (t : I → ℝ) : ℝ :=
  spend w p.1 + volume w p.2 + ∑ e ∈ E, S.value r t p e * u e
def coeff (S : Tester I) (r : I → ℝ) (θ : ℝ) (p : (I → ℝ) × Moment I) (t : I → ℝ) (i : I) :=
  θ - (2*S.diag t i p.2 + r i + p.1 i)
omit [Fintype I] in
lemma pair_zero (t : I → ℝ) (e : I × I) : S.pair t e 0 = 0 := by
  simpa using S.lin t e 0 0 0 0
lemma payoff_left (E : Finset (I × I)) (w r : I → ℝ) (u v : I × I → ℝ)
    (p : (I → ℝ) × Moment I) (t : I → ℝ) (a b : ℝ) (h : a+b=1) :
    S.payoff E w r (a • u+b • v) p t =
      a*S.payoff E w r u p t + b*S.payoff E w r v p t := by
  have q : ∑ e ∈ E, S.value r t p e * (a • u+b • v) e =
      a*(∑ e ∈ E, S.value r t p e * u e) + b*(∑ e ∈ E, S.value r t p e * v e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun e _ => by simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  unfold payoff
  rw [q]
  linarith only [congrArg (· * (spend w p.1 + volume w p.2)) h]
lemma payoff_right (E : Finset (I × I)) (w r : I → ℝ) (u : I × I → ℝ)
    (p q : (I → ℝ) × Moment I) (t : I → ℝ) (a b : ℝ) (h : a+b=1) :
    S.payoff E w r u (a • p+b • q) t =
      a*S.payoff E w r u p t + b*S.payoff E w r u q t := by
  have j : ∑ e ∈ E, S.value r t (a • p+b • q) e * u e =
      a*(∑ e ∈ E, S.value r t p e * u e) + b*(∑ e ∈ E, S.value r t q e * u e) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun e _ => ?_
    simp only [value,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,
      Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    rw [S.lin t e]
    linarith only [congrArg (· * (price r e * u e)) h]
  unfold payoff
  rw [j,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_fst,Prod.smul_snd,Prod.smul_snd,
    spend_combo,volume_linear w]
  ring
def ceiling (w : I → ℝ) := (∑ i, w i)+1
def Chooses (S : Tester I) (E : Finset (I × I)) (r : I → ℝ) (θ : ℝ)
    (c t : I → ℝ) (Q : Moment I) : Prop :=
  ∀ i : I, (0 < t i → ∃ j, r i = r j ∧
    (∀ a, (i,a) ∈ E → (j,a) ∈ E) ∧ (∀ a, (a,i) ∈ E → (a,j) ∈ E) ∧
    2*S.diag t j Q+r j+c j ≤ θ) ∧
    (t i < 1 → θ ≤ 2*S.diag t i Q+r i+c i)
structure Equil (S : Tester I) (E : Finset (I × I)) (w r : I → ℝ) (θ : ℝ)
    (u : I × I → ℝ) (c t : I → ℝ) (Q : Moment I) : Prop where
  pw : ∀ i, 0 < w i
  nr : ∀ i, 0 ≤ r i
  box : u ∈ Set.Icc 0 (fun _ => ceiling w)
  fe : c ∈ fees w (ceiling w)
  gr : Q ∈ domain w (ceiling w)
  cube : t ∈ Set.Icc 0 (fun _ => 1)
  primal : ∀ v ∈ Set.Icc 0 (fun _ => ceiling w),
      S.payoff E w r v (c,Q) t ≤ S.payoff E w r u (c,Q) t
  dual : ∀ d ∈ fees w (ceiling w), ∀ R ∈ domain w (ceiling w),
      S.payoff E w r u (c,Q) t ≤ S.payoff E w r u (d,R) t
  threshold : S.Chooses E r θ c t Q
lemma ceiling_pos (pw : ∀ i, 0 < w i) : 0 < ceiling w := by
  unfold ceiling
  exact add_pos_of_nonneg_of_pos (sum_nonneg fun i _ => (pw i).le) zero_lt_one
variable {S}
lemma Equil.lower (h : S.Equil E w r θ u c t Q) :
    spend w c + volume w Q ≤ S.payoff E w r u (c,Q) t := by
  have p := h.primal 0 ⟨le_rfl,fun _ => (ceiling_pos h.pw).le⟩
  simpa [payoff] using p
lemma Equil.upper (h : S.Equil E w r θ u c t Q) :
    S.payoff E w r u (c,Q) t ≤ (∑ i, w i) - ∑ e ∈ E, u e := by
  have a : (fun _ : I => (1:ℝ)) ∈ fees w (ceiling w) := by
    refine ⟨fun _ => zero_le_one,?_⟩
    simp [spend,ceiling]
  apply (h.dual _ a _ (domain_zero w (ceiling_pos h.pw).le)).trans
  have e : spend w (fun _ => 1) + volume w 0 = ∑ i, w i := by simp [spend,volume]
  rw [payoff,e,sub_eq_add_neg,← sum_neg_distrib,add_le_add_iff_left]
  refine sum_le_sum fun e he => ?_
  simp only [value,price,S.pair_zero]
  have n : 0 ≤ u e := h.box.1 e
  linarith only [mul_nonneg (h.nr e.1) n,mul_nonneg (h.nr e.2) n]
lemma Equil.interior (h : S.Equil E w r θ u c t Q) :
    spend w c < ceiling w ∧ volume w Q < ceiling w ∧ (∑ e ∈ E, u e) < ceiling w := by
  have n : 0 ≤ ∑ e ∈ E, u e := sum_nonneg fun e _ => h.box.1 e
  have a := spend_nn h.pw h.fe.1
  have b := volume_nonneg h.pw h.gr.1
  have y := h.lower.trans h.upper
  unfold ceiling
  exact ⟨by linarith,by linarith,by linarith⟩
lemma Equil.bounds (h : S.Equil E w r θ u c t Q) (e : I × I) (he : e ∈ E) :
    price r e ≤ S.pair t e Q + c e.1 + c e.2 := by
  have v (x : I × I → ℝ) (hx : x ∈ Set.Icc 0 (fun _ => ceiling w)) :
      ∑ i ∈ E, S.value r t (c,Q) i*x i ≤ ∑ i ∈ E, S.value r t (c,Q) i*u i := by
    have a := h.primal x hx
    rwa [payoff,payoff,add_le_add_iff_left] at a
  have a := (box_best E _ _ h.box v he).1
  have l : u e < ceiling w :=
    (single_le_sum (f:=u) (fun i _ => h.box.1 i) he).trans_lt h.interior.2.2
  have b : S.value r t (c,Q) e ≤ 0 :=
    nonpos_of_mul_nonpos_left (by linarith only [a]) (sub_pos.mpr l)
  simp only [value] at b
  linarith only [b]
lemma Equil.value_bound (h : S.Equil E w r θ u c t Q) :
    spend w c + volume w Q ≤ ∑ e ∈ E, price r e * u e := by
  apply h.lower.trans
  have z := (ceiling_pos h.pw).le
  simpa [payoff,spend,volume,value,S.pair_zero] using h.dual _ (fees_zero w z) _ (domain_zero w z)
lemma Equil.charge (h : S.Equil E w r θ u c t Q) {x : I → ℝ} (nx : ∀ i, 0 ≤ x i) :
    ∑ e ∈ E, u e*(x e.1 + x e.2) ≤ spend w x := by
  obtain ⟨a,pa,ok⟩ := fees_raise h.pw h.fe.1 h.interior.1 x nx
  have y := h.dual _ ok _ h.gr
  have g : spend w (c+a • x) = spend w c + a*spend w x := by
    simpa using spend_combo w c x 1 a
  have q : (∑ e ∈ E, S.value r t (c+a • x,Q) e * u e) =
      (∑ e ∈ E, S.value r t (c,Q) e*u e) - a*∑ e ∈ E, u e*(x e.1+x e.2) := by
    rw [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by simp only [value,Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  simp only [payoff,g,q] at y
  apply le_of_mul_le_mul_left _ pa
  linarith only [y]
lemma Equil.test (h : S.Equil E w r θ u c t Q) (x : I → ℝ) :
    ∑ e ∈ E, u e*S.pair t e (pureM x) ≤ volume w (pureM x) := by
  obtain ⟨a,pa,ok⟩ := domain_raise h.pw h.gr.1 h.interior.2.1 x
  have y := h.dual _ h.fe _ ok
  have g : volume w (Q+a • pureM x) = volume w Q+a*volume w (pureM x) := by
    simpa using volume_linear w Q (pureM x) 1 a
  have q : (∑ e ∈ E, S.value r t (c,Q+a • pureM x) e * u e) =
      (∑ e ∈ E, S.value r t (c,Q) e*u e) - a*∑ e ∈ E, u e*S.pair t e (pureM x) := by
    rw [mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun e _ => ?_
    have l : S.pair t e (Q+a • pureM x) = S.pair t e Q+a*S.pair t e (pureM x) := by
      simpa using S.lin t e Q (pureM x) 1 a
    simp only [value,l]
    ring
  simp only [payoff,g,q] at y
  apply le_of_mul_le_mul_left _ pa
  linarith only [y]
end Tester
end
end Game617
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a s : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I}
def root (b s : ℝ) := 1 / (b+Real.sqrt (b*(b-s)))
lemma root_pos (hb : 0 < b) (s : ℝ) : 0 < b+Real.sqrt (b*(b-s)) := by positivity
lemma identity (hb : 0 < b) (u : s ≤ b) :
    2*root b s - s*(root b s)^2 = 1/b := by
  have h := root_pos hb s
  have e := Real.sq_sqrt (mul_nonneg hb.le (sub_nonneg.mpr u))
  unfold root
  field_simp
  linarith only [e]
def square (w t : I → ℝ) := ∑ i, w i * (t i)^2
def dot (w t x : I → ℝ) := ∑ i, w i * t i * x i
def width (σ : ℝ) (w t : I → ℝ) := max σ (square w t)
def coeff (σ : ℝ) (w t : I → ℝ) := root (width σ w t) (square w t)
def adjust (σ : ℝ) (w t x : I → ℝ) :=
  fun i => x i - coeff σ w t * t i * dot w t x
lemma positive (hs : 0 < σ) (w t : I → ℝ) : 0 < width σ w t :=
  lt_of_lt_of_le hs (le_max_left ..)
lemma square_le (σ : ℝ) (w t : I → ℝ) : square w t ≤ width σ w t := le_max_right ..
lemma normalized (hs : 0 < σ) (w t : I → ℝ) :
    2*coeff σ w t - square w t*(coeff σ w t)^2 = 1/width σ w t :=
  identity (positive hs _ _) (square_le ..)
lemma dot_comm (w x y : I → ℝ) : dot w x y = dot w y x :=
  sum_congr rfl fun i hi => by ring
lemma self_dot (w x : I → ℝ) : dot w x x = square w x :=
  sum_congr rfl fun i hi => by ring
lemma right (σ : ℝ) (w t x y : I → ℝ) :
    dot w x (adjust σ w t y) =
      dot w x y - coeff σ w t * dot w t y * dot w t x := by
  simp only [dot,adjust]
  rw [mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun i hi => by ring
lemma symmetry (σ : ℝ) (w t x y : I → ℝ) :
    dot w (adjust σ w t x) y = dot w x (adjust σ w t y) := by
  rw [dot_comm,right,right,dot_comm w y x]
  ring
lemma square_adjust (hs : 0 < σ) (w t x : I → ℝ) :
    square w (adjust σ w t x) = square w x - (dot w t x)^2 / width σ w t := by
  rw [← self_dot,right,dot_comm,right,right,self_dot,self_dot]
  have h := normalized hs w t
  simp only [div_eq_mul_inv] at *
  linarith only [congrArg (· * (dot w t x)^2) h]
lemma inner_width (hs : 0 < σ) (w t x : I → ℝ) :
    (dot w t (adjust σ w t x))^2 =
      (width σ w t-square w t)*((dot w t x)^2/width σ w t) := by
  have h := normalized hs w t
  have q : (width σ w t) * (width σ w t)⁻¹ = 1 := mul_inv_cancel₀ (positive hs _ _).ne'
  rw [right,self_dot]
  simp only [div_eq_mul_inv] at *
  linarith only [congrArg (· * (square w t*(dot w t x)^2)) h,congrArg (· * (dot w t x)^2) q]
def quad (v : I → ℝ) (Q : Moment I) := ∑ i, ∑ j, v i * v j * Q i j
lemma quad_linear (v : I → ℝ) : LinearTest (quad v) := by
  intro A B a b
  unfold quad
  simp only [mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
lemma quad_pure (v x : I → ℝ) : quad v (pureM x) = (∑ i, v i*x i)^2 := by
  rw [pow_two,sum_mul]
  unfold quad pureM
  exact sum_congr rfl fun i hi => by
    rw [mul_sum]; exact sum_congr rfl fun j hj => by ring
def vec (σ : ℝ) (w t : I → ℝ) (i j : I) :=
  (if j=i then 1 else 0) - coeff σ w t * t i * (w j*t j)
lemma vec_sum (σ : ℝ) (w t x : I → ℝ) (i : I) :
    ∑ j, vec σ w t i j*x j = adjust σ w t x i := by
  simp only [vec,sub_mul,ite_mul,one_mul,zero_mul,sum_sub_distrib,sum_ite_eq',mem_univ,
    ite_true,adjust,dot,mul_sum,mul_assoc]
lemma vec_cont (hs : 0 < σ) (w : I → ℝ) (i j : I) :
    Continuous (fun t => vec σ w t i j) := by
  have d : Continuous (fun t => square w t) := by unfold square; fun_prop
  have e : Continuous (fun t => width σ w t) := by unfold width; fun_prop
  have u : Continuous (fun t => coeff σ w t) := by
    unfold coeff root
    exact continuous_const.div (by fun_prop) (fun t => (root_pos (positive hs _ _) _).ne')
  unfold vec
  fun_prop
def testing (hs : 0 < σ) (w : I → ℝ) : Tester I where
  diag t i := quad (vec σ w t i)
  pair t e := quad (vec σ w t e.1 + vec σ w t e.2)
  lin _ _ := quad_linear _
  cdiag i := by
    unfold quad
    have c (j : I) : Continuous (fun p : (I → ℝ) × Moment I => vec σ w p.1 i j) :=
      (vec_cont hs w i j).comp continuous_fst
    fun_prop
  cpair e := by
    simp only [quad,Pi.add_apply]
    have c (i j : I) : Continuous (fun p : (I → ℝ) × Moment I => vec σ w p.1 i j) :=
      (vec_cont hs w i j).comp continuous_fst
    fun_prop
lemma diag_on (hs : 0 < σ) (w t : I → ℝ) (i : I) (x : I → ℝ) :
    (testing hs w).diag t i (pureM x) = (adjust σ w t x i)^2 := by
  simp only [testing,quad_pure,vec_sum]
lemma pair_on (hs : 0 < σ) (w t : I → ℝ) (e : I × I) (x : I → ℝ) :
    (testing hs w).pair t e (pureM x) =
      (adjust σ w t x e.1+adjust σ w t x e.2)^2 := by
  simp only [testing,quad_pure,Pi.add_apply,add_mul,sum_add_distrib,vec_sum]
lemma diag_linear (hs : 0 < σ) (w t : I → ℝ) (i : I) :
    LinearTest ((testing hs w).diag t i) := quad_linear _
lemma diag_pos (hs : 0 < σ) (w t : I → ℝ) (h : Gram Q) (i : I) :
    0 ≤ (testing hs w).diag t i Q :=
  h.check _ (diag_linear hs w t i) fun x => by rw [diag_on]; exact sq_nonneg _
lemma pair_le (hs : 0 < σ) (w t : I → ℝ) (h : Gram Q) (e : I × I) :
    (testing hs w).pair t e Q ≤ 2*(testing hs w).diag t e.1 Q +
      2*(testing hs w).diag t e.2 Q := by
  apply sub_nonneg.mp
  apply h.check (fun Q => 2*(testing hs w).diag t e.1 Q + 2*(testing hs w).diag t e.2 Q -
      (testing hs w).pair t e Q)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t e.1,diag_linear hs w t e.2,(testing hs w).lin t e]
    ring
  intro x
  rw [diag_on,diag_on,pair_on]
  linarith only [sq_nonneg (adjust σ w t x e.1-adjust σ w t x e.2)]
variable {E : Finset (I × I)} {u v : I × I → ℝ} {r c : I → ℝ} {θ : ℝ}
lemma primal {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (p : I → ℝ) (integ : ∀ y : I → ℝ, (∑ i, p i*y i) = ∑ e ∈ E, v e*(y e.1+y e.2))
    (null : ∀ e ∈ E, u e = 0 → v e = 0) :
    (∑ i, (p i)^2/w i) - (∑ i, p i*t i)^2/width σ w t ≤ ∑ e ∈ E, (v e)^2/u e := by
  let x := fun i => p i / w i
  let z := adjust σ w t x
  let y := adjust σ w t z
  have dx (y : I → ℝ) : dot w x y = ∑ i, p i*y i :=
    sum_congr rfl fun i _ => by unfold x; have := h.pw i; field_simp
  have nx : square w x = ∑ i, (p i)^2/w i := by
    exact sum_congr rfl fun i _ => by unfold x; have := h.pw i; field_simp
  have cost : square w z = ∑ i, p i*y i := by
    rw [← dx,← self_dot]
    exact symmetry σ w t x z
  have le := h.test z
  rw [volume_pure] at le
  simp only [pair_on] at le
  have b : 2*(∑ e ∈ E, v e*(y e.1+y e.2)) ≤
      ∑ e ∈ E, (v e)^2/u e + ∑ e ∈ E, u e*(y e.1+y e.2)^2 := by
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro e he
    have nu : 0 ≤ u e := h.box.1 _
    rcases nu.eq_or_lt with a|a
    · rw [null _ he a.symm,← a]; simp
    field_simp
    linarith only [sq_nonneg (v e-u e*(y e.1+y e.2))]
  rw [← integ,← cost] at b
  change (∑ e ∈ E, u e*(y e.1+y e.2)^2) ≤ square w z at le
  rw [← nx,← dx,dot_comm,← square_adjust hs]
  change square w z ≤ _
  linarith only [le,b]
variable {C H L : Finset I} {f κ d : ℝ}
def vol (w : I → ℝ) (C : Finset I) (Q : Moment I) := ∑ i ∈ C, w i * Q i i
omit [Fintype I] in
lemma vol_linear (w : I → ℝ) (C : Finset I) : LinearTest (vol w C) := by
  intro A B a b
  unfold vol
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by simp [mul_add,mul_left_comm]
def focused (C : Finset I) (x : I → ℝ) := ∀ i ∉ C, x i = 0
lemma focus {σ : ℝ} (ht : focused C t) (hx : focused C x) (w : I → ℝ) :
    focused C (adjust σ w t x) := by
  intro j hj
  simp [adjust,ht _ hj,hx _ hj]
lemma dot_cut (w x : I → ℝ) (hy : focused C y) :
    dot w x y = ∑ i ∈ C, w i*x i*y i := by
  exact (sum_subset (subset_univ C) fun i _ hi => by rw [hy i hi,mul_zero]).symm
lemma square_cut (w : I → ℝ) (hy : focused C y) :
    square w y = ∑ i ∈ C, w i*(y i)^2 := by
  exact (sum_subset (subset_univ C) fun i _ hi => by rw [hy i hi]; ring).symm
omit [Fintype I] in
lemma weighted_Cauchy (pw : ∀ i, 0 < w i) (y : I → ℝ) (H : Finset I) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have p := fun (i : I) (_ : i ∈ H) => pw i
  have q := (div_le_iff₀ (sum_pos p ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) p)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i _ => by have := pw i; field_simp
lemma linear_square (pw : ∀ i, 0 < w i) (x : I → ℝ)
    (h : focused C y) (pk : 0 < κ) (d : ℝ) :
    2*d * dot w x y ≤ d^2 * vol w C (pureM x)/κ + κ*square w y := by
  rw [dot_cut w x h,square_cut w h,vol,mul_sum,mul_sum,sum_div,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  unfold pureM
  field_simp
  linarith only [mul_nonneg (pw i).le (sq_nonneg (d*x i-κ*y i))]
lemma vector_bound (_hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (x : I → ℝ) :
    (∑ j ∈ H, w j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      d*((adjust σ w t x i)^2+vol w C (pureM x)/κ) := by
  let y := adjust σ w t x
  let v := fun j => if j ∈ H then y i + y j else 0
  have vh : focused H v := fun _ e => if_neg e
  have vC : focused C v := fun j e => vh _ (fun z => e (h z))
  have vi (j : I) (hj : j ∈ H) : v j = y i + y j := if_pos hj
  have weight : (∑ j ∈ H, w j*(y i+y j)^2) = square w v := by
    rw [square_cut w vh]
    exact sum_congr rfl fun j hj => by rw [vi j hj]
  have e : square w v = y i*(∑ j ∈ H, w j*v j) + dot w x (adjust σ w t v) := by
    rw [← symmetry,show adjust σ w t x = y from rfl,dot_cut w y vh,mul_sum,
      ← sum_add_distrib,square_cut w vh]
    exact sum_congr rfl fun j hj => by rw [vi j hj]; ring
  have q := linear_square pw x (focus (σ:=σ) ht vC w) pk d
  change (∑ j ∈ H, w j*(y i+y j)^2) ≤ d*((y i)^2+_)
  rw [weight]
  apply le_of_mul_le_mul_left _ pd
  rw [mul_div_assoc] at q
  linarith only [q,bound v vh,sq_nonneg (d*y i - ∑ j ∈ H, w j*v j),
    congrArg (fun z => 2*d*z) e]
lemma gram_bound (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (pd : 0 < d)
    (bound : ∀ v, focused H v →
      (∑ j ∈ H, w j*v j)^2 + κ * square w (adjust σ w t v) ≤ d * square w v)
    (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      d * ((testing hs w).diag t i Q + vol w C Q / κ) := by
  apply sub_nonneg.mp
  apply hq.check (fun Q => d * ((testing hs w).diag t i Q + vol w C Q / κ) -
      ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, w j * (testing hs w).pair t (i,j) (a • A + b • B) =
        a*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, w j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs w).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,vol_linear w C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact vector_bound hs pw ht h pk pd bound i x
lemma plain (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (i : I) (hq : Gram Q) :
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      ((∑ j ∈ H, w j)+κ) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  have n : 0 ≤ ∑ j ∈ H, w j := sum_nonneg fun j _ => (pw j).le
  refine gram_bound hs pw ht h pk (by positivity) ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  rw [square_adjust hs]
  linarith only [e,mul_nonneg pk.le (div_nonneg (sq_nonneg (dot w t v)) (positive hs w t).le)]
lemma sharp (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : H ⊆ C) (pk : 0 < κ) (cap : width σ w t ≤ b) (ku : κ ≤ b)
    (on : ∀ j ∈ H, t j = 1) (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, w j
    ∑ j ∈ H, w j * (testing hs w).pair t (i,j) Q ≤
      (f+κ*(1-f/b)) * ((testing hs w).diag t i Q + vol w C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (pw j).le
  have pb := pk.trans_le ku
  have m := sub_nonneg.mpr ((div_le_one pb).mpr ku)
  have d : 0 < f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b) = κ + (1-κ/b)*f by ring]
    exact add_pos_of_pos_of_nonneg pk (mul_nonneg m n)
  refine gram_bound hs pw ht h pk d ?_ i hq
  intro v hv
  have e := weighted_Cauchy pw v H
  rw [← square_cut w hv] at e
  have j : dot w t v = ∑ i ∈ H, w i*v i := by
    rw [dot_cut w t hv]
    exact sum_congr rfl fun j hj => by simp [on j hj]
  have y := div_le_div_of_nonneg_left (sq_nonneg (dot w t v)) (positive hs _ _) cap
  rw [square_adjust hs]
  rw [← j] at e ⊢
  change _ ≤ f * square w v at e
  have z := mul_le_mul_of_nonneg_left e m
  simp only [div_eq_mul_inv] at z y ⊢
  linarith only [z,mul_le_mul_of_nonneg_left y pk.le]
lemma off (hs : 0 < σ) (w : I → ℝ) (h : Gram Q) (i : I) (ti : t i = 0) :
    (testing hs w).diag t i Q ≤ Q i i := by
  apply sub_nonneg.mp
  apply h.check (fun R => R i i - (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [diag_linear hs w t i]
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul]; ring
  intro x
  simp only [diag_on,adjust,ti,mul_zero,zero_mul,sub_zero,pureM,pow_two,sub_self,le_refl]
lemma control (hs : 0 < σ) (_pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) :
    ∑ i ∈ C, w i * (testing hs w).diag t i Q ≤ vol w C Q := by
  apply sub_nonneg.mp
  apply h.check (fun R => vol w C R - ∑ i ∈ C, w i * (testing hs w).diag t i R)
  · intro A B a b
    dsimp only
    rw [vol_linear w C]
    have e : ∑ j ∈ C, w j * (testing hs w).diag t j (a • A+b • B) =
        a*(∑ j ∈ C, w j * (testing hs w).diag t j A)+
        b*(∑ j ∈ C, w j * (testing hs w).diag t j B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [diag_linear hs w t j]; ring
    rw [e]; ring
  intro x
  simp only [diag_on,vol,pureM,← pow_two,sub_nonneg]
  have a : square w (adjust σ w t x) ≤ square w x := by
    rw [square_adjust hs]
    exact sub_le_self _ (div_nonneg (sq_nonneg _) (positive hs _ _).le)
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rwa [e,add_le_add_iff_left] at a
lemma split (hs : 0 < σ) (pw : ∀ i, 0 < w i) (ht : focused C t)
    (h : Gram Q) (s : Disjoint L C) :
    (∑ i ∈ L, w i * (testing hs w).diag t i Q) + vol w C Q ≤ volume w Q := by
  have a : vol w (L∪C) Q ≤ volume w Q := sum_le_sum_of_subset_of_nonneg
    (subset_univ _) (fun i _ _ => mul_nonneg (pw i).le (h.diag i))
  apply le_trans _ a
  unfold vol
  rw [sum_union s]
  exact add_le_add_left (sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left
    (off hs w h i (ht _ (disjoint_left.mp s hi))) (pw i).le)) _
lemma unaltered (σ : ℝ) (w : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    adjust σ w t x = x := by
  have e : dot w t x = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rcases dis i with a|a <;> simp [a]
  funext i; simp [adjust,e]
lemma outside_test {hs : 0 < σ} (h : (testing hs w).Equil E w r θ u c t Q)
    (x : I → ℝ) (dis : ∀ i, t i=0 ∨ x i=0) :
    ∑ e ∈ E, u e*(x e.1+x e.2)^2 ≤ square w x := by
  have q := h.test x
  simp only [pair_on,unaltered σ w dis,volume_pure] at q
  exact q
def norm (hs : 0 < σ) (w t c : I → ℝ) (Q : Moment I) :=
  fun i => (testing hs w).diag t i Q + c i
def budget (w c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q + ∑ j ∈ C, w j * c j
variable {hs : 0 < σ}
lemma norm_nn (h : (testing hs w).Equil E w r θ u c t Q) (i : I) :
    0 ≤ norm hs w t c Q i :=
  add_nonneg (diag_pos hs w t h.gr.1 i) (h.fe.1 i)
lemma low (h : (testing hs w).Equil E w r θ u c t Q) (hi : t i < 1) :
    θ ≤ 2*norm hs w t c Q i + r i := by
  unfold norm
  linarith only [(h.threshold i).2 hi,h.fe.1 i]
lemma clear (h : (testing hs w).Equil E w r θ u c t Q) (lt : θ < 1/2)
    (hi : 0 < t i) (hj : 0 < t j) : (i,j) ∉ E := by
  intro e
  obtain ⟨x,_,m,_,a⟩ := (h.threshold i).1 hi
  obtain ⟨y,_,_,n,f⟩ := (h.threshold j).1 hj
  have b := h.bounds _ (n _ (m _ e))
  unfold Tester.price at b
  dsimp only at b
  have d := pair_le hs w t h.gr.1 (x,y)
  dsimp only at d
  linarith only [a,f,b,d,lt]
lemma used (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t) :
    ∑ i ∈ C, w i*norm hs w t c Q i ≤ budget w c C Q := by
  simp only [norm,budget,mul_add,sum_add_distrib]
  exact add_le_add_left (control hs h.pw ht h.gr.1) _
lemma expense (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (s : Disjoint L C) :
    (∑ i ∈ L, w i*norm hs w t c Q i)+budget w c C Q ≤
      ∑ e ∈ E, Tester.price r e * u e := by
  have a : (∑ i ∈ L∪C, w i*c i) ≤ spend w c :=
    sum_le_sum_of_subset_of_nonneg (subset_univ ..)
      (fun i _ _ => mul_nonneg (h.pw i).le (h.fe.1 i))
  rw [sum_union s] at a
  simp only [norm,budget,mul_add,sum_add_distrib]
  linarith only [a,split hs h.pw ht h.gr.1 s,h.value_bound]
lemma size (h : (testing hs w).Equil E w r θ u c t Q) (ht : focused C t)
    (sc : ∑ i ∈ C, w i ≤ b) (sb : σ ≤ b) : width σ w t ≤ b := by
  refine max_le sb ?_
  rw [square_cut w ht]
  refine le_trans (sum_le_sum ?_) sc
  intro i _
  exact mul_le_of_le_one_right (h.pw i).le (pow_le_one₀ (h.cube.1 i) (h.cube.2 i))
lemma adjust_fee (h : (testing hs w).Equil E w r θ u c t Q)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (kd : κ ≤ d) (fd : (∑ j ∈ H, w j) ≤ d)
    (bound : (∑ j ∈ H, w j*(testing hs w).pair t (i,j) Q) ≤
      d*((testing hs w).diag t i Q+vol w C Q/κ)) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      d*(norm hs w t c Q i+budget w c C Q/κ) := by
  have q (j : I) (hj : j ∈ H) :
      w j * Tester.price r (i,j) ≤ w j*(testing hs w).pair t (i,j) Q+w j*c i+w j*c j := by
    have u := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (h.pw j).le
    dsimp only at u
    linarith only [u]
  have p := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at p
  have a : (∑ j ∈ H, w j*c j) ≤ (∑ j ∈ C, w j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j _ _ => mul_nonneg (h.pw _).le (h.fe.1 _)
  have b : (∑ j ∈ C, w j*c j) ≤ d*((∑ j ∈ C, w j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j _ => mul_nonneg (h.pw _).le (h.fe.1 _))
  unfold norm budget
  rw [add_div]
  linarith only [p,bound,a,b,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]
lemma rough_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) :
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      ((∑ j ∈ H, w j)+κ)*(norm hs w t c Q i+budget w c C Q/κ) :=
  adjust_fee h miss sub pk (le_add_of_nonneg_left (sum_nonneg fun j _ => (h.pw j).le))
    (le_add_of_nonneg_right pk.le) (plain hs h.pw ht sub pk i h.gr.1)
lemma sharp_price (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (ku : κ ≤ b) (sc : (∑ i ∈ C, w i) ≤ b) (sb : σ ≤ b)
    (on : ∀ j ∈ H, t j = 1) :
    let f := ∑ j ∈ H, w j
    (∑ j ∈ H, w j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+budget w c C Q/κ) := by
  intro f
  have n : 0 ≤ f := sum_nonneg fun j _ => (h.pw j).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => (h.pw i).le)).trans sc
  have b' := pk.trans_le ku
  have u : κ ≤ f+κ*(1-f/b) := by
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr ku)))
  have z := le_add_of_nonneg_right (a:=f) (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  exact adjust_fee h miss sub pk u z (sharp hs h.pw ht sub pk (size h ht sc sb) ku on i h.gr.1)
end Projected
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
open Game617
structure Book (G : Web V) (Y C J : Finset V) (w l g : V → ℝ)
    (δ θ a : ℝ) (D : Arcs V W) : Prop where
  valid : D.Valid G Y w δ
  sub : C ⊆ Y
  sub' : J ⊆ C
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  test : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
  positive : Nonneg Y g
  large : ∀ i ∈ Y\J, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ C, w i*g i) ≤ a
  value : (∑ i ∈ Y\C, w i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  rough : ∀ i ∈ Y, ∀ H ⊆ C, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ : ℝ, 0 < κ →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ ((∑ j ∈ H, w j)+κ)*(g i + a/κ)
  sharp : ∀ i ∈ Y, ∀ H ⊆ J, (∀ j ∈ H, ¬ G.link i j) →
    ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ i ∈ C, w i) ≤ b → 1-δ ≤ b →
      (∑ j ∈ H, w j*(1-l i-l j)) ≤ denom b κ (∑ j ∈ H, w j)*(g i + a/κ)
  pair : ∀ i ∈ Y, ∀ j ∈ Y, ¬G.link i j → ∀ b : ℝ, 0 < b →
    1-l i-l j ≤ (1+b)*g i+(1+1/b)*g j
namespace Desk
def market (G : Web V) (Y : Finset V) := (Y ×ˢ Y).filter fun e => ¬ G.link e.1 e.2
def stocked (Y : Finset V) (w : V → ℝ) := fun i => if i ∈ Y then w i else 1
def rows (C : Finset V) (p : V → ℝ) (e : V × V) :=
  e.1 ∈ C ∨ (e.2 ∉ C ∧ p e.2 < p e.1)
def select (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    Arcs V (V × V) where
  E := (market G Y).filter (fun e => 0 < u e)
  fst := fun e => if rows C p e then e.2 else e.1
  snd := fun e => if rows C p e then e.1 else e.2
  wt := u
variable {u : V × V → ℝ} {i j : V} {θ : ℝ} {J : Finset V}
lemma mem {e : V × V} : e ∈ market G Y ↔ e.1 ∈ Y ∧ e.2 ∈ Y ∧ ¬ G.link e.1 e.2 := by
  simp [market,and_assoc]
lemma ready (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ) :
    (select G Y C u p).Ready G Y := by
  refine ⟨fun e he => (mem_filter.mp he).2,?_,?_,?_⟩
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split <;> assumption
  · intro e he
    obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
    simp only [select]; split
    · exact mt G.sym a
    · exact a
lemma cost (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p x : V → ℝ) (e : V × V) :
    (select G Y C u p).cost x e = x e.1 + x e.2 := by
  simp only [Arcs.cost,select]
  split
  · exact add_comm ..
  · rfl
lemma funded (nn : Nonneg (market G Y) u) (C : Finset V) (p : V → ℝ) (f : V × V → ℝ) :
    ∑ e ∈ (select G Y C u p).E, f e*u e = ∑ e ∈ market G Y, f e*u e := by
  apply sum_subset (filter_subset ..)
  intro e he a
  have zero := le_antisymm (le_of_not_gt (fun pos => a (mem_filter.mpr ⟨he,pos⟩))) (nn _ he)
  rw [zero,mul_zero]
lemma pay_eq (_nn : Nonneg (market G Y) u) (C : Finset V) (p q : V → ℝ) :
    (select G Y C u p).pay = (select G Y C u q).pay := by
  have g (x : V → ℝ) :
      ∑ i ∈ Y, (select G Y C u p).pay i*x i =
      ∑ i ∈ Y, (select G Y C u q).pay i*x i := by
    rw [Arcs.pay,Arcs.pay,(ready ..).integrate,(ready ..).integrate]
    simp only [cost]
    exact sum_congr rfl fun _ _ => rfl
  funext i
  by_cases h : i ∈ Y
  · simpa [h] using g (fun j => if i=j then 1 else 0)
  · rw [(ready ..).out h,(ready ..).out h]
lemma side (cl : Full G C) {e : V × V} (he : e ∈ (select G Y C u p).E) :
    (select G Y C u p).fst e ∉ C := by
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  simp only [select]
  by_cases h : rows C p e
  · rw [if_pos h]
    rcases h with h|h
    · exact fun m => a (cl _ h _ m)
    · exact h.1
  · rw [if_neg h]; exact (not_or.mp h).1
def priority (G : Web V) (Y C : Finset V) (u : V × V → ℝ) :=
  load G Y (select G Y C u 0).pay
lemma heavy (nn : Nonneg (market G Y) u) (C : Finset V)
    (e : V × V) :
    let D := select G Y C u (priority G Y C u)
    D.snd e ∉ C → load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e) := by
  intro D
  have h : load G Y D.pay = priority G Y C u := by
    unfold D priority
    rw [pay_eq nn C _ 0]
  rw [h]
  simp only [D,select]
  by_cases b : rows C (priority G Y C u) e
  · rw [if_pos b,if_pos b]
    unfold rows at b
    intro a
    exact ((b.resolve_left a).2).le
  · rw [if_neg b,if_neg b]
    unfold rows at b
    intro a
    exact le_of_not_gt (fun h => b (.inr ⟨a,h⟩))
lemma stocked_here {i : V} (h : i ∈ Y) (w : V → ℝ) : stocked Y w i = w i :=
  if_pos h
lemma integrate (G : Web V) (Y C : Finset V) (u : V × V → ℝ) (p : V → ℝ)
    (v : V × V → ℝ) (x : V → ℝ) :
    (∑ i ∈ Y, (select G Y C u p).both v i*x i) =
       ∑ e ∈ (select G Y C u p).E, v e*(x e.1+x e.2) := by
  simp only [(ready ..).integrate,cost]
lemma payoff (nn : Nonneg (market G Y) u) (C : Finset V) (p l : V → ℝ) :
    (∑ e ∈ market G Y, Tester.price (stocked Y l) e*u e) =
    (select G Y C u p).total - ∑ i ∈ Y, (select G Y C u p).pay i*l i := by
  rw [← funded nn C p,Arcs.pay,integrate,Arcs.total,← sum_sub_distrib]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨a,b,k⟩ := mem.mp (mem_filter.mp he).1
  rw [Tester.price,stocked_here a,stocked_here b]
  change _ = u e - u e*(l e.1+l e.2)
  ring
variable [Fintype V]
variable {Q : Moment V} {c : V → ℝ} {hs : 0 < 1-δ}
structure Play (G : Web V) (Y C J : Finset V) (w l : V → ℝ) (hs : 0 < 1-δ) (θ : ℝ)
    (u : V × V → ℝ) (c t : V → ℝ) (Q : Moment V) : Prop where
  game : (Projected.testing hs (stocked Y w)).Equil (market G Y) (stocked Y w)
    (stocked Y l) θ u c t Q
  level : θ < 1/2
  sup : C = Y.filter (fun i => 0 < t i)
  top : J = Y.filter (fun i => t i = 1)
namespace Play
variable (h : Play G Y C J w l hs θ u c t Q)
include h
lemma sub : C ⊆ Y := h.sup.symm ▸ filter_subset ..
lemma top_sub : J ⊆ C := by
  rw [h.sup,h.top]
  exact fun i hi => mem_filter.mpr ⟨(mem_filter.mp hi).1,
    (mem_filter.mp hi).2.symm ▸ zero_lt_one⟩
lemma nonneg : Nonneg (market G Y) u := fun e _ => h.game.box.1 e
lemma full : Full G C := by
  rw [h.sup]
  intro i hi j hj
  obtain ⟨a,b⟩ := mem_filter.mp hi
  obtain ⟨d,e⟩ := mem_filter.mp hj
  by_contra f
  exact Projected.clear h.game h.level b e (mem.mpr ⟨a,d,f⟩)
lemma focus : Projected.focused C t := by
  intro i hi
  apply le_antisymm _ (h.game.cube.1 i)
  apply le_of_not_gt
  intro e
  by_cases y : i ∈ Y
  · exact hi (by rw [h.sup]; exact mem_filter.mpr ⟨y,e⟩)
  obtain ⟨j,u,_,_,a⟩ := (h.game.threshold i).1 e
  rw [← u,stocked,if_neg y] at a
  linarith only [a,h.level,h.game.fe.1 j,Projected.diag_pos hs (stocked Y w) t h.game.gr.1 j]
lemma pay (p : V → ℝ) (i : V) (hi : i ∈ Y) : (select G Y C u p).pay i ≤ w i := by
  let v := fun j => if i=j then (1:ℝ) else 0
  have n (j : V) : 0 ≤ v j := by unfold v; split <;> norm_num
  have a := h.game.charge n
  have eq : (∑ e ∈ market G Y, u e*(v e.1+v e.2)) =
     ∑ j ∈ Y, (select G Y C u p).pay j*v j := by
    rw [Arcs.pay,integrate]
    change _ = ∑ e ∈ (select G Y C u p).E, u e*(v e.1+v e.2)
    simp only [mul_comm (u _)]
    exact (funded h.nonneg C p (fun e => v e.1+v e.2)).symm
  rw [eq] at a
  simpa [Game617.spend,v,hi,stocked] using a
lemma test (p v : V → ℝ) (off : ∀ i ∈ C, v i = 0) :
    (∑ e ∈ (select G Y C u p).E, (select G Y C u p).wt e*((select G Y C u p).cost v e)^2)
      ≤ ∑ i ∈ Y, w i*(v i)^2 := by
  let x := fun i => if i ∈ Y then v i else 0
  have dis (i : V) : t i = 0 ∨ x i = 0 := by
    by_cases e : i ∈ C
    · right; simp [x,h.sub e,off i e]
    · exact .inl (h.focus _ e)
  have a := Projected.outside_test h.game x dis
  have r : Projected.square (stocked Y w) x = ∑ i ∈ Y, w i * (v i)^2 := by
    unfold Projected.square
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [x,hi])]
    exact sum_congr rfl fun i hi => by simp [stocked,x,hi]
  rw [r] at a
  apply le_trans _ a
  simp only [cost]
  have b := funded h.nonneg C p (fun e => (x e.1+x e.2)^2)
  apply le_of_eq
  simp only [mul_comm (u _)]
  rw [← b]
  refine sum_congr rfl fun e he => ?_
  obtain ⟨l,r,a⟩ := mem.mp (mem_filter.mp he).1
  change u e * _ = _
  simp only [x,if_pos l,if_pos r,mul_comm (u e)]
lemma primal (p : V → ℝ) (v : V × V → ℝ) :
    let D := select G Y C u p
    normCost Y w (D.both v) - (∑ i ∈ Y, D.both v i*t i)^2/
      Projected.width (1-δ) (stocked Y w) t ≤ normCost D.E D.wt v := by
  intro D
  let z := fun e => if e ∈ D.E then v e else 0
  let b := D.both v
  have bz (i : V) (out : i ∉ Y) : b i = 0 :=
    (ready G Y C u p).no_load ((ready G Y C u p).out out) _
  have e (x : V → ℝ) :
      (∑ i, b i*x i) = ∑ e ∈ market G Y, z e*(x e.1+x e.2) := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    unfold b D
    rw [integrate]
    simp only [z,D,select,ite_mul,zero_mul]
    rw [sum_filter]
    exact sum_congr rfl fun e he => by simp [he]
  have z0 (e : V × V) (he : e ∈ market G Y) (hu : u e = 0) : z e = 0 := by
    simp [z,D,select,hu]
  have t₁ : (∑ i, (b i)^2/stocked Y w i) = normCost Y w b := by
    rw [← sum_subset (subset_univ Y) (fun i _ hi => by simp [bz i hi])]
    exact sum_congr rfl fun i hi => by rw [stocked_here hi]
  have t₂ : (∑ i, b i*t i) = (∑ i ∈ Y, b i*t i) :=
    (sum_subset (subset_univ Y) (fun i _ hi => by rw [bz i hi,zero_mul])).symm
  have t₃ : (∑ e ∈ market G Y, (z e)^2/u e) = normCost D.E D.wt v := by
    rw [← sum_subset (show D.E ⊆ market G Y from filter_subset ..)
      (fun e _ hi => by simp [z,hi])]
    exact sum_congr rfl fun i hi => by rw [show z i = v i from if_pos hi]; rfl
  have m := Projected.primal h.game b e z0
  rw [t₁,t₂,t₃] at m
  exact m
lemma valid (p : V → ℝ) : (select G Y C u p).Valid G Y w δ := by
  let D := select G Y C u p
  have hD : D.Ready G Y := ready ..
  refine ⟨hD,h.pay p,?_⟩
  intro v nv
  let s := gather D.E D.snd v
  have ns : Nonneg Y s := fun i _ => gather_nn D.snd nv i
  have nn : 0 ≤ ∑ i ∈ Y, D.both v i * t i :=
    sum_nonneg fun i _ => mul_nonneg (Arcs.both_nn nv _) (h.game.cube.1 _)
  have bound : (∑ i ∈ Y, D.both v i * t i) ≤ ∑ i ∈ C, s i := by
    rw [← sum_sdiff h.sub]
    rw [sum_eq_zero (s:=Y\C) (fun i hi => by rw [h.focus i (mem_sdiff.mp hi).2,mul_zero]),zero_add]
    refine sum_le_sum fun i hi => ?_
    have g : gather D.E D.fst v i = 0 := by
      exact sum_eq_zero fun e he => if_neg (fun (eq : D.fst e = i) => side (p:=p) (u:=u) h.full he (eq.symm ▸ hi))
    rw [Arcs.both,Pi.add_apply,g,zero_add]
    exact mul_le_of_le_one_right (ns i (h.sub hi)) (h.game.cube.2 _)
  have ineq : (∑ i ∈ Y, D.both v i*t i)^2 ≤ sq G Y s := by
    apply (pow_le_pow_left₀ nn bound 2).trans
    rw [sq_split G h.sub,sq_full h.full]
    exact le_add_of_nonneg_left (add_nonneg (rect_nn G (ns.mono sdiff_subset)
      (ns.mono sdiff_subset)) (mul_nonneg (by norm_num)
        (rect_nn G (ns.mono h.sub) (ns.mono sdiff_subset))))
  have part : (1-δ)*((∑ i ∈ Y, D.both v i*t i)^2/Projected.width (1-δ) (stocked Y w) t)
      ≤ sq G Y s := by
    apply le_trans _ ineq
    rw [← mul_div_assoc,div_le_iff₀ (Projected.positive hs _ _),mul_comm]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (sq_nonneg _)
  change (1-δ)*normCost Y w (D.both v) ≤ (1-δ)*normCost D.E D.wt v + sq G Y s
  have q := h.primal p v
  dsimp only at q
  unfold D at *
  linarith only [part,mul_le_mul_of_nonneg_left q hs.le]
lemma pair (hi : i ∈ Y) (hj : j ∈ Y) (miss : ¬G.link i j) (b : ℝ) (pb : 0 < b) :
    let g := Projected.norm hs (stocked Y w) t c Q
    1-l i-l j ≤ (1+b)*g i + (1+1/b)*g j := by
  intro g
  let S := Projected.testing hs (stocked Y w)
  have u : S.pair t (i,j) Q ≤ (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q := by
    apply sub_nonneg.mp
    apply h.game.gr.1.check (fun Q =>
      (1+b)*S.diag t i Q + (1+1/b)*S.diag t j Q-S.pair t (i,j) Q)
    · intro A B a d
      dsimp only [S]
      rw [Projected.diag_linear hs _ t i,Projected.diag_linear hs _ t j,
        (Projected.testing hs _).lin t (i,j)]
      ring
    intro x
    simp only [S,Projected.pair_on,Projected.diag_on]
    field_simp
    linarith only [sq_nonneg (b*Projected.adjust (1-δ) (stocked Y w) t x i -
      Projected.adjust (1-δ) (stocked Y w) t x j)]
  have v := h.game.bounds (i,j) (mem.mpr ⟨hi,hj,miss⟩)
  simp only [Tester.price,stocked_here hi,stocked_here hj] at v
  unfold g Projected.norm
  unfold S at u
  simp only [div_eq_mul_inv] at u ⊢
  linarith only [v,u,mul_nonneg pb.le (h.game.fe.1 i),
    mul_nonneg (inv_pos.mpr pb).le (h.game.fe.1 j)]
lemma book :
    Book G Y C J w l (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.budget (stocked Y w) c C Q) (select G Y C u (priority G Y C u)) := by
  let g := Projected.norm hs (stocked Y w) t c Q
  have eq (H : Finset V) (s : H ⊆ Y) (x : V → ℝ) :
      ∑ i ∈ H, stocked Y w i*x i = ∑ i ∈ H, w i*x i :=
    sum_congr rfl fun i hi => by rw [stocked_here (s hi)]
  have sz (H : Finset V) (s : H ⊆ Y) : ∑ i ∈ H, stocked Y w i = ∑ i ∈ H, w i :=
    sum_congr rfl fun i hi => stocked_here (s hi) _
  have same (H : Finset V) (s : H ⊆ Y) (i : V) (hi : i ∈ Y) :
      (∑ j ∈ H, stocked Y w j * Tester.price (stocked Y l) (i,j)) =
        ∑ j ∈ H, w j*(1-l i-l j) :=
    sum_congr rfl fun j hj => by simp only [Tester.price,stocked_here hi,stocked_here (s hj)]
  refine ⟨h.valid _,h.sub,h.top_sub,h.full,fun e he => side h.full he,fun e _ => heavy h.nonneg C e,
    h.test _,fun i _ => Projected.norm_nn h.game i,?_,?_,?_,?_,?_,fun i hi j hj => h.pair hi hj⟩
  · intro i hi
    have ti : t i < 1 := by
      apply lt_of_le_of_ne (h.game.cube.2 i)
      intro top
      exact (mem_sdiff.mp hi).2 (by rw [h.top]; exact mem_filter.mpr ⟨(mem_sdiff.mp hi).1,top⟩)
    have r := Projected.low h.game ti
    rwa [stocked_here (mem_sdiff.mp hi).1] at r
  · rw [← eq C h.sub]; exact Projected.used h.game h.focus
  · rw [← eq (Y\C) sdiff_subset,← payoff h.nonneg]
    exact Projected.expense h.game h.focus (disjoint_left.mpr fun _ hi => (mem_sdiff.mp hi).2)
  · intro i hi H sub miss κ pk
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (sub hj),miss j hj⟩
    have r := Projected.rough_price h.game h.focus m sub pk
    rwa [same _ (sub.trans h.sub) i hi,sz _ (sub.trans h.sub)] at r
  · intro i hi H sub miss κ b pk ku ge ub
    have s := sub.trans h.top_sub
    have m : ∀ j ∈ H, (i,j) ∈ market G Y :=
      fun j hj => mem.mpr ⟨hi,h.sub (s hj),miss j hj⟩
    have on (j : V) (hj : j ∈ H) : t j=1 := by
      have a := sub hj
      rw [h.top] at a
      exact (mem_filter.mp a).2
    rw [← sz _ h.sub] at ge
    have r := Projected.sharp_price h.game h.focus m s pk ku ge ub on
    dsimp only at r
    rw [same _ (s.trans h.sub) i hi,sz _ (s.trans h.sub)] at r
    exact r
end Play
end Desk
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Arcs
def ordered (D : Arcs V W) (G : Web V) (R : W → W → Prop) : Web (V ⊕ W) where
  link
    | .inl x, .inl y => G.link x y
    | .inl x, .inr i => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inl x => G.link (D.fst i) x ∨ G.link (D.snd i) x
    | .inr i, .inr j => G.link (D.fst i) (D.fst j) ∨ (R j i ∧ G.link (D.fst i) (D.snd j)) ∨
        (R i j ∧ G.link (D.snd i) (D.fst j))
  diag x := by cases x with
    | inl a => exact G.diag a
    | inr i => exact Or.inl (G.diag _)
  sym := by
    intro x y h
    cases x <;> cases y
    · exact G.sym h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl (G.sym h)
      · exact .inr (.inr ⟨h.1,G.sym h.2⟩)
      · exact .inr (.inl ⟨h.1,G.sym h.2⟩)
def Early (R : W → W → Prop) := ∀ S : Finset W, S.Nonempty → ∃ i ∈ S, ∀ j ∈ S, R i j
variable {R : W → W → Prop}
lemma Ready.ordered_cap (early : Early R) (h : D.Ready G (row G X x)) (hx : x ∈ X)
    (cap : Cap G X (a+1)) :
    Cap (D.ordered G R) ((X \ row G X x).disjSum D.E) a := by
  intro I sub ind
  let Y := row G X x
  have sy : Y ⊆ X := row_sub ..
  have lf (v : V) (hv : v ∈ I.toLeft) : v ∈ X \ Y :=
    inl_mem_disjSum.mp (sub (mem_toLeft.mp hv))
  have rt (e : W) (he : e ∈ I.toRight) : e ∈ D.E :=
    inr_mem_disjSum.mp (sub (mem_toRight.mp he))
  have avoid (i : W) (hi : i ∈ I.toRight) (v : V) (hv : v ∈ I.toLeft) :
      ¬ G.link (D.fst i) v ∧ ¬ G.link (D.snd i) v :=
    not_or.mp (ind _ (mem_toRight.mp hi) _ (mem_toLeft.mp hv) (by simp))
  have both (i : W) (hi : i ∈ I.toRight) (j : W) (hj : j ∈ I.toRight)
      (ne : i ≠ j) : ¬G.link (D.fst i) (D.fst j) ∧ (R i j → ¬G.link (D.snd i) (D.fst j)) := by
    have t := ind _ (mem_toRight.mp hi) _ (mem_toRight.mp hj) (by simp [ne])
    exact ⟨fun e => t (.inl e),fun r e => t (.inr (.inr ⟨r,e⟩))⟩
  have inj : Set.InjOn D.fst (I.toRight : Set W) := by
    intro i hi j hj eq
    by_contra ne
    exact (both i hi j hj ne).1 (by rw [eq]; exact G.diag _)
  let F := I.toRight.image D.fst
  have ss : F ⊆ Y := by
    intro y hy
    obtain ⟨e,he,rfl⟩ := mem_image.mp hy
    exact h.left e (rt e he)
  let J := I.toLeft ∪ F
  have dis : Disjoint I.toLeft F := disjoint_left.mpr fun v hv hm =>
    (mem_sdiff.mp (lf v hv)).2 (ss hm)
  have size : J.card = I.card := by
    rw [show J = _ from rfl,card_union_of_disjoint dis,show F = _ from rfl,
      card_image_of_injOn inj,card_toLeft_add_card_toRight]
  have sj : J ⊆ X := union_subset (fun v hv => (mem_sdiff.mp (lf v hv)).1) (ss.trans sy)
  have extra : ∃ y ∈ Y, ∀ v ∈ J, ¬G.link y v := by
    by_cases ne : I.toRight.Nonempty
    · obtain ⟨e,he,first⟩ := early _ ne
      refine ⟨D.snd e,h.right _ (rt e he),?_⟩
      intro v hv
      rcases mem_union.mp hv with m|m
      · exact (avoid _ he _ m).2
      obtain ⟨i,hi,rfl⟩ := mem_image.mp m
      by_cases eq : e=i
      · subst i; exact mt G.sym (h.gap _ (rt e he))
      · exact (both e he i hi eq).2 (first _ hi)
    · refine ⟨x,row_mem G hx,fun v hv => ?_⟩
      rcases mem_union.mp hv with m|m
      · have e := mem_sdiff.mp (lf v m)
        exact fun t => e.2 (mem_filter.mpr ⟨e.1,t⟩)
      obtain ⟨i,hi,_⟩ := mem_image.mp m
      exact (ne ⟨i,hi⟩).elim
  obtain ⟨y,hy,plus⟩ := extra
  have absent : y ∉ J := fun m => plus y m (G.diag _)
  have bill := cap (insert y J) (insert_subset_iff.mpr ⟨sy hy,sj⟩)
  rw [card_insert_of_notMem absent,size] at bill
  apply Nat.le_of_succ_le_succ
  apply bill
  intro p hp q hq ne
  rcases mem_insert.mp hp with rfl|p'
  · exact plus _ ((mem_insert.mp hq).resolve_left ne.symm)
  rcases mem_insert.mp hq with rfl|q'
  · exact mt G.sym (plus _ p')
  rcases mem_union.mp p' with pp|pp <;> rcases mem_union.mp q' with qq|qq
  · exact ind _ (mem_toLeft.mp pp) _ (mem_toLeft.mp qq) (by simp [ne])
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    exact mt G.sym (avoid _ hj _ pp).1
  · obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (avoid _ hi _ qq).1
  · obtain ⟨j,hj,rfl⟩ := mem_image.mp qq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp pp
    exact (both i hi j hj (fun e => ne (congrArg D.fst e))).1
def inside (D : Arcs V W) (G : Web V) (R : W → W → Prop) (u : W → ℝ) :=
  ∑ i ∈ D.E, ∑ j ∈ D.E, u i * u j * (D.ordered G R).hit (.inr i) (.inr j)
lemma ordered_sq (R : W → W → Prop) (D : Arcs V W) (G : Web V) (Z : Finset V) (f : V ⊕ W → ℝ) :
    sq (D.ordered G R) (Z.disjSum D.E) f =
      sq G Z (f ∘ Sum.inl) + 2 * D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) +
        D.inside G R (f ∘ Sum.inr) := by
  simp only [sq,rect,sum_disjSum,sum_add_distrib,Function.comp_apply]
  have h : ∑ i ∈ Z, ∑ j ∈ D.E,
      f (.inl i) * f (.inr j) * (D.ordered G R).hit (.inl i) (.inr j) =
      D.cross G Z (f ∘ Sum.inr) (f ∘ Sum.inl) := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [mul_comm (f _),(D.ordered G R).flip]
    rfl
  rw [h]
  unfold inside cross
  have b (x y : V) : (D.ordered G R).hit (.inl x) (.inl y) = G.hit x y := rfl
  have j (x : W) (y : V) : (D.ordered G R).hit (.inr x) (.inl y) =
      (D.attach G).hit (.inr x) (.inl y) := rfl
  simp only [b,j,Function.comp_apply]
  ring
lemma ordered_hit_le (D : Arcs V W) (G : Web V) (R : W → W → Prop) (x y : V ⊕ W) :
    (D.ordered G R).hit x y ≤ (D.attach G).hit x y := by
  by_cases h : (D.ordered G R).link x y
  · rw [Web.on h]; apply le_of_eq; symm; apply Web.on
    cases x <;> cases y
    · exact h
    · exact h
    · exact h
    · rcases h with h|h|h
      · exact .inl h
      · exact .inr (.inl h.2)
      · exact .inr (.inr h.2)
  rw [Web.off h]
  exact Web.nn ..
lemma ordered_le (D : Arcs V W) (G : Web V) (R : W → W → Prop)
    {S : Finset (V ⊕ W)} {v : V ⊕ W → ℝ} (nn : Nonneg S v) :
    sq (D.ordered G R) S v ≤ sq (D.attach G) S v :=
  sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_left
    (D.ordered_hit_le G R i j) (mul_nonneg (nn _ hi) (nn _ hj))
lemma Valid.ordered_step (h : D.Valid G (row G X x) w δ)
    (s : System G X w l δ (a+1)) (hx : x ∈ X) (early : Early R) :
    System (D.ordered G R) ((X\row G X x).disjSum D.E) (D.newW w) (D.newL l) δ a := by
  have p := h.step s hx
  exact ⟨p.pos,p.len,h.ordered_cap early hx s.cap,
    fun v nv => (D.ordered_le G R nv).trans (p.pal _ nv)⟩
lemma pair_count (D : Arcs V W) (G : Web V) {i j : W}
    (a : ¬R j i) :
    (D.ordered G R).hit (.inr i) (.inr j) ≤
      G.hit (D.fst i) (D.fst j) + G.hit (D.snd i) (D.fst j) := by
  have l := G.nn (D.fst i) (D.fst j)
  have r := G.nn (D.snd i) (D.fst j)
  by_cases e : (D.ordered G R).link (.inr i) (.inr j)
  · rw [Web.on e]
    rcases e with e|e|e
    · rw [Web.on e]; linarith
    · exact (a e.1).elim
    · rw [Web.on e.2]; linarith
  rw [Web.off e]
  exact add_nonneg l r
lemma inside_pair [LinearOrder W] (D : Arcs V W) (G : Web V) (i j : W) :
    (D.ordered G (· ≤ ·)).hit (.inr i) (.inr j) +
    (D.ordered G (· ≥ ·)).hit (.inr i) (.inr j) ≤
      2*G.hit (D.fst i) (D.fst j) + G.hit (D.fst i) (D.snd j) +
      G.hit (D.snd i) (D.fst j) := by
  rcases lt_trichotomy i j with l|e|l
  · have a := D.pair_count (R:=(· ≤ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≥ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
  · subst j; simp only [Web.self]; linarith only [G.nn (D.fst i) (D.snd i),G.nn (D.snd i) (D.fst i)]
  · have a := D.pair_count (R:=(· ≥ ·)) (i:=i) (j:=j) G l.not_ge
    have b := D.pair_count (R:=(· ≤ ·)) (i:=j) (j:=i) G l.not_ge
    rw [Web.flip,G.flip (D.fst j),G.flip (D.snd j)] at b
    linarith
lemma Ready.average [LinearOrder W] (h : D.Ready G Y) :
    D.inside G (· ≤ ·) D.wt + D.inside G (· ≥ ·) D.wt ≤
    2*(sq G Y D.pay - rect G Y Y (gather D.E D.snd D.wt) D.pay) := by
  let p := gather D.E D.fst D.wt
  let s := gather D.E D.snd D.wt
  have red : 2*(sq G Y D.pay - rect G Y Y s D.pay) =
      2*rect G Y Y p p + rect G Y Y p s + rect G Y Y s p := by
    change 2*(rect G Y Y (p+s) D.pay - _) = _
    rw [rect_add,show D.pay = p+s from rfl,rect_sym G Y Y p (p+s),rect_add,rect_sym G Y Y s p]
    ring
  have rect_eq {f g : W → V} (ff : ∀ e ∈ D.E, f e ∈ Y) (gg : ∀ e ∈ D.E, g e ∈ Y) :
      rect G Y Y (gather D.E f D.wt) (gather D.E g D.wt) =
        ∑ e ∈ D.E, ∑ j ∈ D.E, D.wt e * D.wt j * G.hit (f e) (g j) := by
    rw [rect_load,gather_sum ff]
    apply sum_congr rfl
    intro i _
    rw [load,gather_sum gg,mul_sum]
    simp only [mul_assoc]
  unfold s p at red
  rw [red,rect_eq h.left h.left,rect_eq h.left h.right,rect_eq h.right h.left]
  simp only [inside,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj => ?_
  have t := mul_le_mul_of_nonneg_left (D.inside_pair G i j)
    (mul_nonneg (h.pos.nn i hi) (h.pos.nn j hj))
  linarith only [t]
lemma Ready.save_order [Fintype W] (h : D.Ready G Y) :
    ∃ R, Early R ∧ D.inside G R D.wt + rect G Y Y (gather D.E D.snd D.wt) D.pay ≤
      sq G Y D.pay := by
  let : LinearOrder W := LinearOrder.lift' (Fintype.equivFin W) (Fintype.equivFin W).injective
  have pair := h.average
  by_cases e : D.inside G (· ≤ ·) D.wt ≤ D.inside G (· ≥ ·) D.wt
  · exact ⟨(· ≤ ·),fun S n => ⟨S.min' n,min'_mem _ _,fun _ m => min'_le _ _ m⟩,by linarith⟩
  exact ⟨(· ≥ ·),fun S n => ⟨S.max' n,max'_mem _ _,fun _ m => le_max' _ _ m⟩,by linarith⟩
def margin (D : Arcs V W) (Y : Finset V) (w f : V → ℝ) :=
  ∑ i ∈ Y, (w i-D.pay i)*f i
def surplus (G : Web V) (X : Finset V) (w : V → ℝ) (z : ℝ) :=
  fun i => load G X w i - (1+z)
def gone (G : Web V) (Y : Finset V) (v : V → ℝ) := (∑ i ∈ Y, v i)^2 - sq G Y v
def returned (D : Arcs V W) (G : Web V) (Y : Finset V) :=
  rect G Y Y (gather D.E D.snd D.wt) D.pay
lemma Valid.ordered_drop (h : D.Valid G Y w δ) (sub : Y ⊆ X)
    (nw : Nonneg X w) (a : ℕ)
    {z : ℝ} (n : (∑ i ∈ Y, w i) = 1+z)
    (save : D.inside G R D.wt + D.returned G Y ≤ sq G Y D.pay) :
    energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
      2*D.total + z^2 - 4*D.total^2 + D.returned G Y + gone G Y (w-D.pay) +
      2*D.margin Y w (surplus G X w z) ≤ energy G X w (a+1) := by
  let t := w-D.pay
  have nt : (∑ i ∈ Y, t i) = (1+z)-2*D.total := by
    simp only [t,Pi.sub_apply,sum_sub_distrib,h.paid,n]
  have m : (1+z-2*D.total)*(1+z)+D.margin Y w (surplus G X w z) = rect G Y X t w := by
    rw [← nt,rect_load,sum_mul,margin,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by simp only [surplus,t,Pi.sub_apply]; ring
  rw [rect_right G sub] at m
  have e : rect G Y Y t w = rect G Y Y t t + rect G Y Y t D.pay := by
    rw [rect_sym,rect_sym G Y Y t D.pay]
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have d : rect G Y (X\Y) w w = rect G Y (X\Y) t w +
      rect G Y (X\Y) D.pay w := by
    rw [← rect_add,show t + D.pay = w from sub_add_cancel ..]
  have v := sq_add G Y t D.pay
  rw [show t + D.pay = w from sub_add_cancel ..] at v
  have k : gone G Y (w-D.pay) = ((1+z)-2*D.total)^2 - sq G Y t := by rw [← nt]; rfl
  have p := h.cross_le h.pos.nn (nw.mono (sdiff_subset (t:=Y)))
  unfold energy
  rw [ordered_sq,new_total D sub,n,sq_split G sub,Nat.cast_add,Nat.cast_one]
  have c : D.newW w ∘ Sum.inl = w := rfl
  have l : D.newW w ∘ Sum.inr = D.wt := rfl
  rw [c,l]
  change D.cross G (X\Y) D.wt w ≤ rect G Y (X\Y) D.pay w at p
  change rect G Y Y t w = sq G Y t + rect G Y Y t D.pay at e
  linarith only [e,m,d,v,k,p,save]
structure Pattern (D : Arcs V W) (G : Web V) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) : Prop
    extends D.Valid G Y w δ where
  sub : C ⊆ Y
  cl : Full G C
  side : ∀ e ∈ D.E, D.fst e ∉ C
  heavy : ∀ e ∈ D.E, D.snd e ∉ C →
    load G Y D.pay (D.fst e) ≤ load G Y D.pay (D.snd e)
  outer : ∀ v : V → ℝ, (∀ i ∈ C, v i = 0) →
    (∑ e ∈ D.E, D.wt e*(D.cost v e)^2) ≤ ∑ i ∈ Y, w i*(v i)^2
lemma Pattern.of_book (h : Book G Y C J w l g δ θ A₀ D) : D.Pattern G Y C w δ :=
  ⟨h.valid,h.sub,h.cl,h.side,h.heavy,h.test⟩
lemma Valid.margin_nn (h : D.Valid G Y w δ) (nf : Nonneg Y f) : 0 ≤ D.margin Y w f :=
  sum_nonneg fun _ hi => mul_nonneg (h.residual _ hi) (nf _ hi)
lemma Pattern.scale (h : D.Pattern G Y C w δ) (d : δ ≤ 1)
    {s : ℝ} (ps : 0 < s) (us : s ≤ 1) : (D.scale s).Pattern G Y C w δ := by
  refine ⟨h.scale_of d ps us,h.sub,h.cl,h.side,?_,?_⟩
  · intro e he hs
    have a (i : V) : load G Y (D.scale s).pay i = s*load G Y D.pay i := by
      simp only [load,scale_pay,mul_sum,mul_assoc]
    rw [a,a]
    exact mul_le_mul_of_nonneg_left (h.heavy e he hs) ps.le
  · intro v on
    apply le_trans _ (h.outer v on)
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_left (h.pos.nn _ hi) us) (sq_nonneg _)
def away (D : Arcs V W) (C : Finset V) (e : W) :=
  if D.snd e ∈ C then 0 else D.wt e
def innerMass (D : Arcs V W) (C : Finset V) := ∑ e ∈ D.E, D.away C e
def inLoad (D : Arcs V W) (C : Finset V) := D.both (D.away C)
lemma Ready.away_bounds (h : D.Ready G Y) (C : Finset V) :
    Nonneg D.E (D.away C) ∧ ∀ e ∈ D.E, D.away C e ≤ D.wt e := by
  constructor <;> intro e he <;> unfold away <;> split
  · exact le_rfl
  · exact h.pos.nn e he
  · exact h.pos.nn e he
  · exact le_rfl
lemma Ready.inner_bounds (h : D.Ready G Y) (C : Finset V) :
    0 ≤ D.innerMass C ∧ D.innerMass C ≤ D.total :=
  ⟨(h.away_bounds C).1.sum,sum_le_sum (h.away_bounds C).2⟩
lemma Ready.in_bounds (h : D.Ready G Y) (C : Finset V) (i : V) :
    0 ≤ D.inLoad C i ∧ D.inLoad C i ≤ D.pay i := by
  obtain ⟨a,b⟩ := h.away_bounds C
  have g (f : W → V) : gather D.E f (D.away C) i ≤ gather D.E f D.wt i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact b _ he
    · exact le_rfl
  exact ⟨both_nn a i,add_le_add (g _) (g _)⟩
lemma Pattern.in_off (h : D.Pattern G Y C w δ) (i : V) (hi : i ∈ C) :
    D.inLoad C i = 0 := by
  unfold inLoad both
  rw [Pi.add_apply]
  have a : gather D.E D.fst (D.away C) i = 0 :=
    sum_eq_zero fun j hj => by simp only [ite_eq_right_iff]; exact fun (e : D.fst j = i) => (h.side _ hj (e.symm ▸ hi)).elim
  have b : gather D.E D.snd (D.away C) i = 0 := by
    apply sum_eq_zero
    intro j _
    split
    · next e => simp [away,e,hi]
    · rfl
  rw [a,b,add_zero]
lemma Pattern.count (h : D.Pattern G Y C w δ) :
    D.total + 3*D.innerMass C ≤ ∑ i ∈ Y\C, w i := by
  let v := fun i => if i ∈ C then (0:ℝ) else 1
  have q := h.outer v (fun i hi => if_pos hi)
  rw [← sum_sdiff h.sub] at q
  have a : ∑ i ∈ C, w i*(v i)^2 = 0 :=
    sum_eq_zero fun i hi => by simp [v,hi]
  have b : ∑ i ∈ Y\C, w i*(v i)^2 = ∑ i ∈ Y\C, w i :=
    sum_congr rfl fun i hi => by simp [v,(mem_sdiff.mp hi).2]
  rw [a,b,add_zero] at q
  apply le_trans _ q
  rw [total,innerMass,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  unfold cost away v
  split_ifs with e j
  all_goals first | exact (h.side _ hi ‹_›).elim | norm_num <;> linarith
def unused (D : Arcs V W) (C : Finset V) (w : V → ℝ) (i : V) :=
  min (D.inLoad C i) (w i-D.pay i)
lemma Pattern.unused_nn (h : D.Pattern G Y C w δ) : Nonneg Y (D.unused C w) :=
  fun i hi => le_min (h.in_bounds C i).1 (h.residual i hi)
lemma Pattern.unused_total (h : D.Pattern G Y C w δ) :
    D.innerMass C ≤ ∑ i ∈ Y\C, D.unused C w i := by
  let S := (Y\C).filter (fun i => w i-D.pay i ≤ D.inLoad C i)
  let v := fun i => if i ∈ S then (1:ℝ) else 0
  let u := fun i => 1-v i
  have on (i : V) (hi : i ∈ C) : v i = 0 :=
    if_neg (fun e => (mem_sdiff.mp (mem_filter.mp e).1).2 hi)
  have eq (i : V) (hi : i ∈ Y) : D.unused C w i =
      w i*(v i)^2 - D.pay i*v i + D.inLoad C i*u i := by
    by_cases b : i ∈ C
    · have k := sub_nonneg.mpr (h.le i hi)
      simp [unused,h.in_off i b,min_eq_left k,u,on i b]
    by_cases e : w i-D.pay i ≤ D.inLoad C i
    · have a : i ∈ S := mem_filter.mpr ⟨mem_sdiff.mpr ⟨hi,b⟩,e⟩
      simp [unused,u,v,a,min_eq_right e]
    · have a : i ∉ S := fun m => e (mem_filter.mp m).2
      simp [unused,u,v,a,min_eq_left (le_of_not_ge e)]
  have y : (∑ i ∈ Y\C, D.unused C w i) = ∑ i ∈ Y, D.unused C w i := by
    rw [← sum_sdiff h.sub]
    have a : (∑ i ∈ C, D.unused C w i) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      simp only [unused,h.in_off i hi,min_eq_left (sub_nonneg.mpr (h.le i (h.sub hi)))]
    rw [a,add_zero]
  rw [y,sum_congr rfl eq,sum_add_distrib,sum_sub_distrib,Arcs.pay,inLoad,h.integrate,h.integrate]
  apply le_trans _ (add_le_add (sub_le_sub (h.outer v on) le_rfl) le_rfl)
  rw [← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have j : D.cost u i = 2-D.cost v i := by unfold cost u; ring
  rw [j]
  have g : D.cost v i = 0 ∨ D.cost v i = 1 ∨ D.cost v i = 2 := by
    unfold cost v
    split_ifs <;> norm_num
  obtain ⟨n,m⟩ := h.away_bounds C
  rcases g with a|a|a <;> rw [a] <;> linarith only [n i hi,m i hi]
lemma Pattern.in_clique (h : D.Pattern G Y C w δ) :
    ∑ i ∈ C, D.pay i = D.total-D.innerMass C := by
  let v := fun i => if i ∈ C then (1:ℝ) else 0
  have e : ∑ i ∈ Y, D.pay i*v i = ∑ i ∈ C, D.pay i := by
    rw [← sum_sdiff h.sub]
    have a : ∑ i ∈ Y\C, D.pay i*v i = 0 :=
      sum_eq_zero fun i hi => by simp [v,(mem_sdiff.mp hi).2]
    rw [a,zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,pay,h.integrate,total,innerMass,← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  simp only [cost,v,if_neg (h.side i hi),away]
  split <;> ring
lemma Pattern.collect (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  have j (i : V) (hi : i ∈ C) : D.total-D.innerMass C ≤ load G Y D.pay i := by
    rw [← h.in_clique]
    calc
      _ = ∑ z ∈ C, D.pay z * G.hit i z :=
        sum_congr rfl fun z hz => by rw [Web.on (h.cl _ hi _ hz),mul_one]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg h.sub
        fun z _ _ => mul_nonneg (h.pay_nn _) (G.nn _ _)
  rw [returned,rect_load,rect_load,gather_sum h.right,inLoad,h.integrate,
    pow_two,show (D.total-D.innerMass C)*(D.total-D.innerMass C) =
      (∑ e ∈ D.E, (D.wt e-D.away C e)*(D.total-D.innerMass C)) by
        rw [← sum_mul,sum_sub_distrib]; rfl,
    mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp only [away,if_pos e,mul_zero,sub_zero,zero_mul,add_zero]
    exact mul_le_mul_of_nonneg_left (j _ e) (h.pos.nn i hi)
  simp only [away,if_neg e,sub_self,zero_mul,zero_add,cost]
  linarith only [mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)]
lemma gone_rows (G : Web V) (Y : Finset V) (v : V → ℝ) :
    gone G Y v = ∑ i ∈ Y, ∑ j ∈ Y, v i*v j*(1-G.hit i j) := by
  simp only [gone, pow_two, sq, rect,mul_sub,mul_one,sum_sub_distrib,← mul_sum,← sum_mul]
lemma gone_mono (G : Web V) (nv : Nonneg Y v) (h : ∀ i ∈ Y, v i ≤ w i) :
    gone G Y v ≤ gone G Y w := by
  rw [gone_rows,gone_rows]
  refine sum_le_sum fun i hi => sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_right (mul_le_mul (h _ hi) (h _ hj) (nv _ hj)
      ((nv _ hi).trans (h _ hi))) (sub_nonneg.mpr (G.ub _ _))
lemma Pattern.recovery (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + 1/2*D.innerMass C^2 ≤
      D.returned G Y + 1/2*gone G Y (w-D.pay) := by
  have a : D.innerMass C ≤ ∑ i ∈ Y, D.unused C w i :=
    h.unused_total.trans (sum_le_sum_of_subset_of_nonneg sdiff_subset
      (fun i hi _ => h.unused_nn _ hi))
  have b := pow_le_pow_left₀ (h.inner_bounds C).1 a 2
  have e := gone_mono G h.unused_nn (w := w-D.pay) (fun i _ => min_le_right ..)
  have f : sq G Y (D.unused C w) ≤ rect G Y Y (D.inLoad C) D.pay := by
    refine sum_le_sum fun i hi => sum_le_sum fun j hj => mul_le_mul_of_nonneg_right
      (mul_le_mul (min_le_left ..) ((min_le_left ..).trans (h.in_bounds C j).2)
        (h.unused_nn _ hj) (h.in_bounds C i).1) (G.nn _ _)
  unfold gone at *
  linarith only [b,e,f,h.collect]
lemma Pattern.recovery' (h : D.Pattern G Y C w δ) :
    1/3*D.total^2 ≤ D.returned G Y + gone G Y (w-D.pay) := by
  have e : 0 ≤ gone G Y (w-D.pay) :=
    sub_nonneg.mpr (sq_upper G h.residual)
  linarith only [e,h.recovery,sq_nonneg (2*D.total-3*D.innerMass C)]
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
namespace Initial
variable {K : SimpleGraph V}
def Density (G : Web V) (w : V → ℝ) (δ : ℝ) :=
  ∀ P, sq G P w ≤ (∑ i ∈ P, w i)^2 - 2*(1-δ)*((∑ i ∈ P, w i)-1)
end Initial
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
def Box (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ v : V → ℝ, Nonneg X v → (∀ i ∈ X, v i ≤ w i) →
    sq G X v ≤ (∑ i ∈ X, l i*v i)^2 - 2*(1-δ)*((∑ i ∈ X, l i*v i)-1)
lemma Box.mono (h : Box G X w l δ) (s : ∀ i ∈ X, v i ≤ w i) : Box G X v l δ :=
  fun f nf uf => h f nf (fun i hi => (uf i hi).trans (s _ hi))
namespace Arcs
lemma both_mono (D : Arcs V W) {u v : W → ℝ} (uv : ∀ i ∈ D.E, u i ≤ v i) (i : V) :
    D.both u i ≤ D.both v i := by
  have a (f : W → V) : gather D.E f u i ≤ gather D.E f v i := by
    refine sum_le_sum fun e he => ?_
    split
    · exact uv _ he
    · exact le_rfl
  exact add_le_add (a _) (a _)
lemma Valid.box (h : D.Valid G Y w δ) (pal : Box G X w l δ) (s : Y ⊆ X)
    (R : W → W → Prop) :
    Box (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro f nf uf
  apply le_trans (ordered_le D G R nf)
  let v := f ∘ Sum.inl
  let u := f ∘ Sum.inr
  let g := fun i => if i ∈ Y then D.both u i else v i
  have nv : Nonneg (X\Y) v := fun i hi => nf _ (inl_mem_disjSum.mpr hi)
  have nu : Nonneg D.E u := fun i hi => nf _ (inr_mem_disjSum.mpr hi)
  have g₁ (i : V) (hi : i ∈ X\Y) : g i = v i := if_neg (mem_sdiff.mp hi).2
  have g₂ (i : V) (hi : i ∈ Y) : g i = D.both u i := if_pos hi
  have b := pal g (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ i a]; exact both_nn nu _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact nv _ eq) (by
    intro i hi
    by_cases a : i ∈ Y
    · rw [g₂ _ a]; apply le_trans _ (h.le i a); exact both_mono D (fun e he => uf _ (inr_mem_disjSum.mpr he)) _
    · have eq := mem_sdiff.mpr ⟨hi,a⟩
      rw [g₁ _ eq]; exact uf _ (inl_mem_disjSum.mpr eq))
  rw [sq_split G s,sq,sq,rect_eq_of_agree G g₁ g₁,
    rect_eq_of_agree G g₂ g₂,rect_eq_of_agree G g₂ g₁] at b
  have ll : ∑ x ∈ X, l x * g x = ∑ i ∈ (X\Y).disjSum D.E, D.newL l i * f i := by
    rw [← sum_sdiff s,sum_disjSum]
    congr 1
    · apply sum_congr rfl; intro i hi; rw [g₁ i hi]; rfl
    · calc
        _ = ∑ i ∈ Y, D.both u i * l i :=
          sum_congr rfl fun i hi => by rw [g₂ i hi,mul_comm]
        _ = _ := by rw [h.integrate]; exact sum_congr rfl fun _ _ => mul_comm ..
  rw [ll] at b
  rw [attach_sq]
  have c := h.cross_le nu nv
  have p := h.inside_le nu
  have e : 0 ≤ sq G Y (gather D.E D.snd u) :=
    rect_nn G (fun i _ => gather_nn _ nu i) (fun i _ => gather_nn _ nu i)
  unfold sq at *
  dsimp only [v,u] at *
  linarith only [b,c,p,e]
end Arcs
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Loss
variable {z k A E τ T : ℝ} {i : V} {φ : V → ℝ}
lemma empty (G : Web V) (pw : Positive Y w) (δ : ℝ) :
    (Arcs.empty V).Pattern G Y ∅ w δ := by
  refine ⟨Arcs.empty_valid G pw.nn δ,empty_subset _,by simp [Full],
    by simp [Arcs.empty],by simp [Arcs.empty],?_⟩
  intro v _
  simp only [Arcs.empty,sum_empty]
  exact sum_nonneg fun i hi => mul_nonneg (pw.nn _ hi) (sq_nonneg _)
end Loss
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Upper
variable {q z m : ℝ}
theorem arranged [Fintype W] (h : System G X w l δ (a+1)) (v : D.Pattern G Y C w δ)
    (sub : Y ⊆ X) (n : (∑ i ∈ Y, w i) = 1+z) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    ∃ R, Arcs.Early R ∧
      energy (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) a +
        2*D.total+z^2-11/3*D.total^2 ≤ energy G X w (a+1) := by
  obtain ⟨R,er,s⟩ := v.save_order
  have k := v.ordered_drop sub h.pos.nn a n (R:=R) s
  have t : 0 ≤ D.margin Y w (Arcs.surplus G X w z) :=
    v.margin_nn fun i hi => sub_nonneg.mpr (mi _ (sub hi))
  exact ⟨R,er,by linarith only [k,t,v.recovery']⟩
end Upper
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong
variable {c k z T Q F b : ℝ} {h s : V → ℝ}
structure Sample (G : Web V) (Y C : Finset V) (w l h : V → ℝ) (c k T : ℝ) : Prop where
  pos : Positive Y w
  len : ∀ i ∈ Y, 1 ≤ l i
  sub : C ⊆ Y
  cl : Full G C
  mass : (∑ i ∈ C, w i) = c
  other : (∑ i ∈ Y\C, w i) = k
  low : Nonneg (Y\C) h
  high : ∀ i ∈ Y\C, h i ≤ 1
  up : lengthCost Y w l ≤ T
def weighted (w h : V → ℝ) (x : V) := w x * h x
def probe (C : Finset V) (w h : V → ℝ) (x : V) :=
  if x ∈ C then w x else weighted w h x
def fee (G : Web V) (Y C : Finset V) (w h : V → ℝ) :=
  ∑ i ∈ Y\C, weighted w h i * holes G C w i
namespace Sample
lemma inside (i : V) (hi : i ∈ C) : probe C w h i = w i := if_pos hi
lemma outside (i : V) (hi : i ∈ Y\C) : probe C w h i = weighted w h i :=
  if_neg (mem_sdiff.mp hi).2
variable (m : Sample G Y C w l h c k T)
include m
lemma wn : Nonneg (Y\C) (weighted w h) :=
  fun i hi => mul_nonneg (m.pos.nn i (mem_sdiff.mp hi).1) (m.low i hi)
lemma pn : Nonneg Y (probe C w h) := by
  intro i hi
  by_cases g : i ∈ C
  · rw [inside _ g]; exact m.pos.nn _ hi
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact m.wn i t
lemma pu (i : V) (hi : i ∈ Y) : probe C w h i ≤ w i := by
  by_cases g : i ∈ C
  · rw [inside _ g]
  have t := mem_sdiff.mpr ⟨hi,g⟩
  rw [outside _ t]
  exact mul_le_of_le_one_right (m.pos.nn i hi) (m.high _ t)
lemma weight : (∑ i ∈ Y, l i * probe C w h i) =
    c + (∑ i ∈ Y\C, weighted w h i) + lengthCost C w l + extra (Y\C) w l h := by
  have a : (∑ i ∈ C, l i * probe C w h i) = c + lengthCost C w l := by
    rw [← m.mass,lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [inside _ hi]; ring
  have b : (∑ i ∈ Y\C, l i * probe C w h i) =
      (∑ i ∈ Y\C, weighted w h i) + extra (Y\C) w l h := by
    rw [extra,← sum_add_distrib]
    exact sum_congr rfl fun i hi => by rw [outside _ hi]; unfold weighted; ring
  rw [← sum_sdiff m.sub,a,b]
  ring
lemma norm : normCost Y w (probe C w h) = c + ∑ i ∈ Y\C, w i*(h i)^2 := by
  rw [normCost,← sum_sdiff m.sub,add_comm,← m.mass]
  congr 1
  · refine sum_congr rfl fun i hi => ?_
    rw [inside _ hi]; have := m.pos i (m.sub hi); field_simp
  · refine sum_congr rfl fun i hi => ?_
    rw [outside _ hi]; unfold weighted; have := m.pos i (mem_sdiff.mp hi).1; field_simp
lemma form : sq G Y (probe C w h) =
    sq G (Y\C) (weighted w h) + 2*(c * (∑ i ∈ Y\C, weighted w h i) - fee G Y C w h) + c^2 := by
  rw [sq_split G m.sub,sq_full m.cl,sum_congr rfl (inside (w:=w) (h:=h) (C:=C)),m.mass]
  rw [sq,sq,rect_sym G C,Arcs.rect_eq_of_agree G
      (outside (w:=w) (h:=h) (C:=C) (Y:=Y)) (outside (w:=w) (h:=h) (C:=C) (Y:=Y)),
    Arcs.rect_eq_of_agree G (outside (w:=w) (h:=h) (C:=C) (Y:=Y))
      (inside (w:=w) (h:=h) (C:=C)),rect_load G (Y\C) C,mul_sum _ _ c,fee,← sum_sub_distrib]
  congr 3
  refine sum_congr rfl fun i hi => ?_
  rw [show load G C w i = c - holes G C w i by linarith only [holes_add G C w i,m.mass]]
  ring
lemma bounds : (∑ i ∈ Y\C, weighted w h i) ≤ k ∧
    0 ≤ lengthCost C w l ∧ 0 ≤ extra (Y\C) w l h ∧
    lengthCost C w l + extra (Y\C) w l h ≤ T ∧
    (∑ i ∈ Y\C, weighted w h i)^2 ≤ k * ∑ i ∈ Y\C, w i * (h i)^2 := by
  have p := m.pos.mono (sdiff_subset (s:=Y) (t:=C))
  have a (i : V) (hi : i ∈ Y\C) : 0 ≤ w i*(l i-1) :=
    mul_nonneg (p.nn _ hi) (sub_nonneg.mpr (m.len _ (mem_sdiff.mp hi).1))
  refine ⟨?_,len_nonneg (m.pos.nn.mono m.sub) (fun _ hi => m.len _ (m.sub hi)),
    sum_nonneg fun i hi => mul_nonneg (a i hi) (m.low _ hi),?_,?_⟩
  · rw [← m.other]
    exact sum_le_sum fun i hi => mul_le_of_le_one_right (p.nn _ hi) (m.high _ hi)
  · apply le_trans _ m.up
    have u : lengthCost Y w l = lengthCost C w l + lengthCost (Y\C) w l := by
      rw [add_comm]; exact (sum_sdiff m.sub).symm
    rw [u]
    exact add_le_add le_rfl (sum_le_sum fun i hi => mul_le_of_le_one_right (a i hi) (m.high _ hi))
  · rw [← m.other]
    rcases (Y\C).eq_empty_or_nonempty with e|ne
    · simp [e]
    have l := (div_le_iff₀ (sum_pos p ne)).mp (sq_sum_div_le_sum_sq_div (Y\C) (weighted w h) p)
    rw [mul_comm]
    apply l.trans_eq
    congr 1
    exact sum_congr rfl fun i hi => by unfold weighted; have := p i hi; field_simp
omit m in
lemma charge {a e j t : ℝ} (na : a ≤ k) (ne : 0 ≤ e) (nj : 0 ≤ j) (u : e+j ≤ t) :
    (c+a+e+j)^2 ≤ (c+a)^2+(2*c+t)*e+2*a*e+(2*(c+k)+t)*j := by
  linarith only [mul_le_mul_of_nonneg_right u (add_nonneg ne nj),
    mul_le_mul_of_nonneg_right na nj]
def sqFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*k)*x-δ*(2*(c+k)+T)*t)
end Sample
def Free (G : Web V) (X : Finset V) :=
  ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
def Prize (G : Web V) (X : Finset V) (s : V → ℝ) (Q : ℝ) :=
  ∀ I ⊆ X, Free G I → (∑ i ∈ I, (s i)^2) ≤ Q
theorem Prize.quad (h : Prize G X s Q) (nw : Nonneg X w) :
    2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w := by
  induction X using Finset.strongInductionOn generalizing w with
  | _ X ih =>
    by_cases free : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬G.link x y
    · have n := h X (by rfl) free
      have q : sq G X w = ∑ i ∈ X, (w i)^2 := by
        apply sum_congr rfl
        intro i hi
        rw [sum_eq_single_of_mem i hi,G.self,mul_one,pow_two]
        intro j hj ne
        rw [Web.off (free i hi j hj ne.symm),mul_zero]
      rw [q]
      apply le_trans (sub_le_sub le_rfl n)
      rw [mul_sum,← sum_sub_distrib]
      exact sum_le_sum fun i _ => by linarith only [sq_nonneg (s i - w i)]
    push Not at free
    obtain ⟨i,hi,j,hj,ne,l⟩ := free
    suffices ∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.link x y →
        load G X w y-s y ≤ load G X w x-s x →
        2*(∑ i ∈ X, w i*s i) - Q ≤ sq G X w by
      rcases le_total (load G X w i-s i) (load G X w j-s j) with a|a
      · exact this j hj i hi ne.symm (G.sym l) a
      · exact this i hi j hj ne l a
    intro x hx y hy ne l less
    let u := transferOne x y (w x)
    have e : (w+u) x = 0 := by simp [u,transferOne,ne.symm]
    have hn : Nonneg (X.erase x) (w+u) := by
      intro i h
      obtain ⟨n,a⟩ := mem_erase.mp h
      simp only [Pi.add_apply,u,transferOne,if_neg n.symm,sub_zero]
      exact add_nonneg (nw _ a) (by split; exact nw _ hx; exact le_rfl)
    have p := ih _ (erase_ssubset hx) (fun I sub => h I (sub.trans (erase_subset ..))) hn
    rw [sq_erase G hx e,sum_erase_eq_sub hx,e,zero_mul,sub_zero] at p
    simp only [Pi.add_apply,add_mul] at p
    rw [sum_add_distrib,sq_add,rect_sym] at p
    unfold u at p
    rw [shift_sq hx hy l,shift_rect G hx hy,shift_total hx hy] at p
    linarith only [p,mul_le_mul_of_nonneg_left less (nw _ hx)]
def cover (G : Web V) (X I : Finset V) :=
  X.filter fun j => ∃ i ∈ I, G.link i j
def Wide (G : Web V) (X : Finset V) (w : V → ℝ) (b : ℝ) :=
  ∀ I ⊆ X, Free G I → (I.card:ℝ)*b ≤ ∑ j ∈ cover G X I, w j
lemma cover_sub (G : Web V) (X I : Finset V) : cover G X I ⊆ X := filter_subset ..
lemma cap_rest {I : Finset V} (cap : Cap G X a) (s : I ⊆ X) (n : Free G I) :
    Cap G (X\cover G X I) (a-I.card) := by
  intro J t g
  have cross (i : V) (hi : i ∈ I) (j : V) (hj : j ∈ J) : ¬ G.link i j :=
    fun e => (mem_sdiff.mp (t hj)).2 (mem_filter.mpr ⟨(mem_sdiff.mp (t hj)).1,i,hi,e⟩)
  have d : Disjoint I J := disjoint_left.mpr fun i hi hj => cross i hi i hj (G.diag i)
  have m := cap (I ∪ J) (union_subset s (t.trans sdiff_subset)) (by
    intro x hx y hy ne
    rcases mem_union.mp hx with xI|xJ <;> rcases mem_union.mp hy with yI|yJ
    · exact n _ xI _ yI ne
    · exact cross _ xI _ yJ
    · exact fun e => cross _ yI _ xJ (G.sym e)
    · exact g _ xJ _ yJ ne)
  rw [card_union_of_disjoint d] at m
  omega
lemma cover_bound {I : Finset V} (G : Web V) (sub : C ⊆ X) (pw : Nonneg X w) :
    (∑ j ∈ cover G X I, w j) ≤ (∑ i ∈ C, w i) + ∑ i ∈ I, load G (X\C) w i := by
  simp only [cover,sum_filter, load]
  rw [← sum_sdiff sub,sum_comm (s:=I),add_comm]
  refine add_le_add (sum_le_sum fun j hj => ?_) (sum_le_sum fun j hj => ?_)
  · split
    · exact le_rfl
    exact pw j (sub hj)
  · have nn : ∀ i ∈ I, 0 ≤ w j * G.hit i j :=
      fun i _ => mul_nonneg (pw _ (mem_sdiff.mp hj).1) (G.nn _ _)
    split
    · rename_i e
      obtain ⟨i,hi,y⟩ := e
      simpa only [Web.on y,mul_one] using single_le_sum nn hi
    exact sum_nonneg nn
variable {I : Finset V}
lemma load_cut (G : Web V) (sub : C ⊆ X) (w : V → ℝ) (x : V) :
    load G (X\C) w x + load G C w x = load G X w x := sum_sdiff sub
lemma Wide.sum (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) :
    (∑ i ∈ I, (b-load G (X\C) w i)) ≤ ∑ j ∈ C, w j := by
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul]
  linarith only [m I sub h,cover_bound (I:=I) G s pw]
lemma Wide.capped (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X)
    (sub : I ⊆ X) (h : Free G I) (ub : ∀ i ∈ I, t i ≤ max 0 (b-load G (X\C) w i)) :
    (∑ i ∈ I, t i) ≤ ∑ j ∈ C, w j := by
  let J := I.filter fun i => 0 ≤ b-load G (X\C) w i
  have j : J ⊆ I := filter_subset ..
  have d := m.sum pw s (j.trans sub) (fun x hx y hy => h x (j hx) y (j hy))
  apply le_trans (sum_le_sum ub)
  have u : (∑ i ∈ I, max 0 (b-load G (X\C) w i)) = ∑ i ∈ J, (b-load G (X\C) w i) := by
    rw [show J = _ from rfl,sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split
    · exact max_eq_right (by assumption)
    exact max_eq_left (le_of_not_ge (by assumption))
  rwa [u]
def net (G : Web V) (X C : Finset V) (w : V → ℝ) (b : ℝ) (i : V) :=
  max 0 (b - load G (X\C) w i)
lemma net_eq (G : Web V) (w : V → ℝ) (s : C ⊆ X) (wt : (∑ j ∈ C,w j) = c)
    (b z : ℝ) (i : V) :
    net G X C w b i = max 0 (c-z+(b-1)-holes G C w i-Arcs.surplus G X w z i) := by
  unfold net Arcs.surplus
  congr 1
  linarith only [wt,holes_add G C w i,load_cut G s w i]
lemma Wide.pair (m : Wide G X w b) (pw : Nonneg X w) (s : C ⊆ X) (cl : Full G C)
    (wt : (∑ i ∈ C,w i) = c) (ix : x ∈ X) (z : ℝ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) :
    holes G C w x * (c+2*(b-1)-2*z-holes G C w x-Arcs.surplus G X w z x) ≤
      ∑ i ∈ C,w i * Arcs.surplus G X w z i := by
  have y : ∀ i ∈ C, load G C w i = c := by
    intro i hi
    rw [← wt,load]
    exact sum_congr rfl fun j hj => by rw [Web.on (cl i hi j hj),mul_one]
  have nn (i : V) (hi : i ∈ C) : 0 ≤ Arcs.surplus G X w z i := by
    exact sub_nonneg.mpr (mi _ (s hi))
  unfold holes
  rw [sum_mul]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (show missed G C x ⊆ C from filter_subset ..)
    (fun i hi _ => mul_nonneg (pw i (s hi)) (nn i hi)))
  refine sum_le_sum fun i hi => ?_
  obtain ⟨ic,n⟩ := mem_filter.mp hi
  have ne : x ≠ i := fun e => n (e ▸ G.diag x)
  have u : Free G {x,i} := by
    intro j hj k hk nk
    simp only [mem_insert,mem_singleton] at hj hk
    rcases hj with rfl|rfl <;> rcases hk with rfl|rfl
    · exact (nk rfl).elim
    · exact n
    · exact fun h => n (G.sym h)
    · exact (nk rfl).elim
  have p := m.sum pw s (insert_subset ix (singleton_subset_iff.mpr (s ic))) u
  rw [sum_insert (by simpa using ne),sum_singleton,wt] at p
  refine mul_le_mul_of_nonneg_left ?_ (pw _ (s ic))
  unfold Arcs.surplus
  change c + 2*(b-1) - 2*z - holes G C w x - _ ≤ _
  linarith only [load_cut G s w x,load_cut G s w i,y i ic,p,holes_add G C w x,wt]
lemma box_subset (p : Box G X w l δ) (s : Y ⊆ X) (pw : Nonneg X w) :
    Box G Y w l δ := by
  intro v nv uv
  let u := fun i => if i ∈ Y then v i else 0
  have e (i : V) (hi : i ∈ Y) : u i = v i := if_pos hi
  have n (i : V) (hi : i ∈ X\Y) : u i = 0 := if_neg (mem_sdiff.mp hi).2
  have t := p u (fun i hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl)
    (fun i hi => by unfold u; split; exact uv _ ‹_›; exact pw _ hi)
  have a : sq G (X\Y) u = 0 := by
    rw [sq,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have d : rect G Y (X\Y) u u = 0 := by
    rw [rect_sym,rect_load]; exact sum_eq_zero fun i hi => by rw [n i hi,zero_mul]
  have r : ∑ i ∈ X, l i * u i = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff s,sum_eq_zero (s:=X\Y) (fun i hi => by rw [n i hi,mul_zero]),zero_add]
    exact sum_congr rfl fun i hi => by rw [e i hi]
  rw [r,sq_split G s,a,d,zero_add,mul_zero,zero_add,sq,Arcs.rect_eq_of_agree G e e] at t
  exact t
lemma drop_set (pw : Nonneg X w) (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (sub : Y ⊆ X)
    {u : ℕ} (le : u ≤ a) :
    energy G (X\Y) w (a-u) + (u:ℝ) - (1-z)*(∑ i ∈ Y,w i) ≤ energy G X w a := by
  have j : (1+z)*(∑ i ∈ Y,w i) ≤ rect G Y X w w := by
    rw [mul_sum,rect_load]
    exact sum_le_sum fun i hi => by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (mi _ (sub hi)) (pw _ (sub hi))
  rw [rect_right G sub] at j
  rw [energy,energy,sq_split G sub,Nat.cast_sub le,← sum_sdiff sub]
  unfold sq
  linarith only [j,rect_nn G (pw.mono sub) (pw.mono (sdiff_subset (t:=Y)))]
lemma empty_cap (cap : Cap G Y 0) : Y = ∅ := by
  by_contra! h
  obtain ⟨i,hi⟩ := h
  simpa using cap {i} (singleton_subset_iff.mpr hi) (by simp)
end Strong
end
end Packet617
namespace Game617
open Finset
open scoped Classical
noncomputable section
namespace Projected
variable {I : Type} [Fintype I] {σ b a d f κ : ℝ} {w t x y : I → ℝ} {Q : Moment I} {i j : I} {C H : Finset I}
def piece (w t : I → ℝ) := fun i => w i * t i
def spread (w t : I → ℝ) (C : Finset I) :=
  ∑ i ∈ C, w i * t i * (1-t i)
def fraction (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) (Q : Moment I) :=
  vol w C Q - ∑ i ∈ C, w i * (1-t i) * (testing hs w).diag t i Q
def portion (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :=
  fraction hs w t C Q + ∑ i ∈ C, piece w t i * c i
lemma spread_sum (ht : focused C t) (w : I → ℝ) :
    square w t + spread w t C = ∑ i ∈ C, piece w t i := by
  rw [square_cut w ht,spread,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by unfold piece; ring
lemma max_range (ht : focused C t) (w : I → ℝ) :
    width σ w t + spread w t C = max (σ+spread w t C) (∑ i ∈ C, piece w t i) := by
  rw [width,max_add,spread_sum ht]
lemma signed_add {x y v A B S : ℝ} (ev : 0 ≤ v) (ea : 0 ≤ A) (eb : 0 ≤ B)
    (es : 0 ≤ S) (a : x^2 ≤ v*A) (b : y^2 ≤ B*S) :
    (x-y)^2 ≤ (v+B)*(A+S) := by
  by_contra! n
  have c : v*S+B*A < -2*x*y := by linarith only [n,a,b]
  have d := pow_lt_pow_left₀ c (by positivity) (by decide : 2 ≠ 0)
  linarith only [d,mul_le_mul a b (sq_nonneg _) (mul_nonneg ev ea),sq_nonneg (v*S-B*A)]
lemma two_sides {u v S A : ℝ} (pk : 0 < κ) (uk : κ ≤ b)
    (nf : 0 ≤ f) (uf : f ≤ b) (le : S ≤ A)
    (a : u^2 ≤ f*S) (e : u^2 ≤ (b-f)*(A-S)) :
    f*v^2+2*v*u+S ≤ (f+κ*(1-f/b))*(v^2+A/κ) := by
  have pb := pk.trans_le uk
  rcases uf.eq_or_lt with y|y
  · rw [y,sub_self,zero_mul] at e
    have g : u = 0 := by nlinarith only [e]
    rw [g,y,div_self pb.ne',sub_self,mul_zero,add_zero]
    have j : 0 ≤ S := nonneg_of_mul_nonneg_right ((sq_nonneg _).trans a) (by linarith)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left le pk.le,mul_le_mul_of_nonneg_right uk (j.trans le)]
  have r := sub_pos.mpr y
  field_simp
  apply le_of_mul_le_mul_left _ r
  linarith only [sq_nonneg (κ*(b-f)*v-b*u),mul_le_mul_of_nonneg_left a
    (mul_nonneg (sub_nonneg.mpr uk) r.le),mul_le_mul_of_nonneg_left e
      (show 0 ≤ f*b+κ*(b-f) from add_nonneg (mul_nonneg nf pb.le) (mul_nonneg pk.le r.le))]
lemma fraction_on (hs : 0 < σ) (ht : focused C t) (w x : I → ℝ) :
    fraction hs w t C (pureM x) =
       (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) + (dot w t x)^2 / width σ w t := by
  have a := square_adjust hs w t x
  unfold square at a
  rw [← sum_sdiff (subset_univ C),← sum_sdiff (subset_univ C)
    (f:=fun i => w i*(x i)^2)] at a
  have e : ∑ i ∈ univ\C, w i*(adjust σ w t x i)^2 = ∑ i ∈ univ\C, w i*(x i)^2 := by
    exact sum_congr rfl fun i hi => by simp [adjust,ht _ (mem_sdiff.mp hi).2]
  rw [e] at a
  have r : (∑ j ∈ C, w j*(adjust σ w t x j)^2) =
      (∑ j ∈ C, piece w t j*(adjust σ w t x j)^2) +
      (∑ j ∈ C, w j*(1-t j)*(adjust σ w t x j)^2) := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece; ring
  simp only [fraction,diag_on,vol,pureM,← pow_two]
  linarith only [a,r]
omit [Fintype I] in
lemma partial_CS (nw : ∀ i ∈ H, 0 < w i) (y : I → ℝ) :
    (∑ i ∈ H, w i*y i)^2 ≤ (∑ i ∈ H, w i) * ∑ i ∈ H, w i*(y i)^2 := by
  rcases H.eq_empty_or_nonempty with e|ne
  · simp [e]
  have q := (div_le_iff₀ (sum_pos nw ne)).mp
    (sq_sum_div_le_sum_sq_div H (fun i => w i*y i) nw)
  rw [mul_comm]
  apply q.trans_eq
  congr 1
  exact sum_congr rfl fun i hi => by have := nw i hi; field_simp
lemma fraction_pure (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (x : I → ℝ) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j*(adjust σ w t x i+adjust σ w t x j)^2) ≤
      (f+κ*(1-f/b))*((adjust σ w t x i)^2+fraction hs w t C (pureM x)/κ) := by
  intro f
  let y := adjust σ w t x
  let A := fraction hs w t C (pureM x)
  let S (U : Finset I) := ∑ j ∈ U, piece w t j*(y j)^2
  let M (U : Finset I) := ∑ j ∈ U, piece w t j * y j
  let R := (dot w t x)^2 / width σ w t
  have nr : 0 ≤ R := div_nonneg (sq_nonneg _) (positive hs _ _).le
  have nf : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have nf' : 0 ≤ ∑ j ∈ C\H, piece w t j := sum_nonneg fun j hj => (p j (mem_sdiff.mp hj).1).le
  have gap := sub_nonneg.mpr (square_le σ w t)
  have m : (width σ w t-square w t) + (∑ j ∈ C\H,piece w t j) ≤ b-f := by
    unfold f
    linarith only [ub,spread_sum ht w,sum_sdiff sub (f:=piece w t)]
  have le : f ≤ b := by linarith only [nf',m,gap]
  have eqA : R + S (C\H) = A-S H := by
    unfold A
    rw [fraction_on hs ht]
    have eq : S (C\H)+S H=S C := sum_sdiff sub
    unfold S y at eq ⊢
    unfold R
    linarith only [eq]
  have n : 0 ≤ S (C\H) := sum_nonneg fun j hj =>
    mul_nonneg (p j (mem_sdiff.mp hj).1).le (sq_nonneg _)
  have e : (M C)^2 ≤ (width σ w t-square w t)*R := by
    have k : M C = dot w t y := by
      rw [dot_comm,dot_cut w y ht]
      exact sum_congr rfl fun j _ => by unfold piece; ring
    rw [k]
    exact (inner_width hs w t x).le
  have c := partial_CS (H:=C\H) (fun j hj => p j (mem_sdiff.mp hj).1) y
  have v := (signed_add gap nr nf' n e c).trans (mul_le_mul_of_nonneg_right m (add_nonneg nr n))
  have k : M C - M (C\H) = M H := by
    have eq : M (C\H)+M H=M C := sum_sdiff sub
    linarith
  change (M C-M (C\H))^2 ≤ (b-f)*(R+S (C\H)) at v
  rw [k,eqA] at v
  have q := two_sides (v:=y i) pk uk nf le (by linarith only [eqA,n,nr] : S H ≤ A)
    (partial_CS (H:=H) (fun j hj => p j (sub hj)) y) v
  apply le_trans _ q
  unfold S f
  rw [sum_mul,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun j _ => by unfold y; ring)
lemma residual_linear (hs : 0 < σ) (w t : I → ℝ) (C : Finset I) :
    LinearTest (fraction hs w t C) := by
  intro A B a b
  simp only [fraction]
  rw [vol_linear w C]
  have q : (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i (a • A + b • B)) =
      a * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i A) +
      b * (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i B) := by
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [diag_linear hs w t i]; ring
  rw [q]
  ring
lemma fraction_gram (hs : 0 < σ) (ht : focused C t)
    (p : ∀ i ∈ C, 0 < piece w t i) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : width σ w t + spread w t C ≤ b)
    (i : I) (hq : Gram Q) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q) ≤
      (f+κ*(1-f/b))*((testing hs w).diag t i Q+fraction hs w t C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  apply sub_nonneg.mp
  apply hq.check (fun Q => d*((testing hs w).diag t i Q+fraction hs w t C Q/κ) -
      ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) Q)
  · intro A B a b
    dsimp only
    have e : ∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) (a • A+b • B) =
        a*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) A) +
        b*(∑ j ∈ H, piece w t j * (testing hs w).pair t (i,j) B) := by
      rw [mul_sum,mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [(testing hs _).lin t (i,j)]; ring
    rw [e,diag_linear hs w t i,residual_linear hs w t C]
    ring
  intro x
  simp only [diag_on,pair_on,sub_nonneg]
  exact fraction_pure hs ht p sub pk uk ub i x
variable {E : Finset (I×I)} {u : I×I → ℝ} {c r : I → ℝ} {θ : ℝ} {hs : 0 < σ}
lemma portion_eq (hs : 0 < σ) (w t c : I → ℝ) (C : Finset I) (Q : Moment I) :
    portion hs w t c C Q + (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) = budget w c C Q := by
  unfold portion fraction budget
  have a : (∑ i ∈ C,w i*(1-t i)*norm hs w t c Q i) + (∑ i ∈ C,piece w t i*c i) =
      (∑ i ∈ C,w i*(1-t i)*(testing hs w).diag t i Q) + (∑ i ∈ C, w i*c i) := by
    rw [← sum_add_distrib,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold piece norm; ring
  linarith only [a]
lemma pro_rata (h : (testing hs w).Equil E w r θ u c t Q)
    (ht : focused C t) (p : ∀ i ∈ C, 0 < piece w t i)
    (miss : ∀ j ∈ H, (i,j) ∈ E) (sub : H ⊆ C)
    (pk : 0 < κ) (uk : κ ≤ b) (ub : σ + spread w t C ≤ b)
    (uc : (∑ i ∈ C,piece w t i) ≤ b) :
    let f := ∑ j ∈ H, piece w t j
    (∑ j ∈ H, piece w t j * Tester.price r (i,j)) ≤
      (f+κ*(1-f/b))*(norm hs w t c Q i+portion hs w t c C Q/κ) := by
  intro f
  let d := f+κ*(1-f/b)
  have n : 0 ≤ f := sum_nonneg fun j hj => (p j (sub hj)).le
  have l : f ≤ b := (sum_le_sum_of_subset_of_nonneg sub (fun i hi _ => (p i hi).le)).trans uc
  have b' := pk.trans_le uk
  have kd : κ ≤ d := by
    unfold d
    rw [show f+κ*(1-f/b)=κ + f*(1-κ/b) by ring]
    exact le_add_of_nonneg_right (mul_nonneg n (sub_nonneg.mpr ((div_le_one b').mpr uk)))
  have fd : f ≤ d := le_add_of_nonneg_right (mul_nonneg pk.le
    (sub_nonneg.mpr ((div_le_one b').mpr l)))
  have ub' : width σ w t + spread w t C ≤ b := by rw [max_range ht]; exact max_le ub uc
  have bound := fraction_gram hs ht p sub pk uk ub' i h.gr.1
  have q (j : I) (hj : j ∈ H) :
      piece w t j * Tester.price r (i,j) ≤ piece w t j*(testing hs w).pair t (i,j) Q+
        piece w t j*c i+piece w t j*c j := by
    have v := mul_le_mul_of_nonneg_left (h.bounds _ (miss _ hj)) (p j (sub hj)).le
    dsimp only at v
    linarith only [v]
  have z := sum_le_sum q
  rw [sum_add_distrib,sum_add_distrib,← sum_mul] at z
  have a : (∑ j ∈ H, piece w t j*c j) ≤ (∑ j ∈ C, piece w t j*c j) :=
    sum_le_sum_of_subset_of_nonneg sub fun j hj _ => mul_nonneg (p j hj).le (h.fe.1 j)
  have v : (∑ j ∈ C,piece w t j*c j) ≤ d*((∑ j ∈ C,piece w t j*c j)/κ) := by
    rw [← mul_div_assoc,le_div_iff₀ pk,mul_comm]
    exact mul_le_mul_of_nonneg_right kd (sum_nonneg fun j hj => mul_nonneg (p j hj).le (h.fe.1 j))
  unfold norm portion
  rw [add_div]
  unfold d f at v fd
  dsimp only at bound
  unfold f
  linarith only [z,bound,a,v,mul_le_mul_of_nonneg_right fd (h.fe.1 i)]
end Projected
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
open Game617
namespace Soft
def main (w t : V → ℝ) : V → ℝ := Projected.piece w t
def rem (w t : V → ℝ) : V → ℝ := fun i => w i * (1-t i)
def part (Y : Finset V) (t : V → ℝ) := Y.filter fun i => 0 < t i
def tail (Y : Finset V) (t : V → ℝ) := Y.filter fun i => t i < 1
def variance (Y : Finset V) (w t : V → ℝ) := Projected.spread w t (part Y t)
structure Cut (Y : Finset V) (t : V → ℝ) : Prop where
  nn : ∀ i, 0 ≤ t i
  ub : ∀ i, t i ≤ 1
  off : ∀ i ∉ Y, t i = 0
lemma main_add (w t : V → ℝ) (i : V) : main w t i + rem w t i = w i := by
  unfold main Projected.piece rem; ring
lemma part_sub (Y : Finset V) (t : V → ℝ) : part Y t ⊆ Y := filter_subset ..
lemma tail_sub (Y : Finset V) (t : V → ℝ) : tail Y t ⊆ Y := filter_subset ..
namespace Cut
variable (d : Cut Y t)
include d
lemma extend (s : Y ⊆ X) : Cut X t := ⟨d.nn,d.ub,fun _ hi => d.off _ fun h => hi (s h)⟩
lemma on_part {i : V} (hi : i ∉ part Y t) : t i = 0 := by
  by_cases g : i ∈ Y
  · exact le_antisymm (le_of_not_gt (fun h => hi (mem_filter.mpr ⟨g,h⟩))) (d.nn _)
  exact d.off i g
lemma on_tail {i : V} (hi : i ∈ Y) (h : i ∉ tail Y t) : t i = 1 :=
  le_antisymm (d.ub i) (le_of_not_gt fun e => h (mem_filter.mpr ⟨hi,e⟩))
lemma main_sum (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i) = ∑ i ∈ Y,main w t i*u i := by
  rw [← sum_sdiff (part_sub Y t),sum_eq_zero (s:=Y\part Y t) (fun i hi => by
    simp [main,Projected.piece,d.on_part (mem_sdiff.mp hi).2]),zero_add]
lemma rem_sum (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,rem w t i*u i := by
  rw [← sum_sdiff (tail_sub Y t),sum_eq_zero (s:=Y\tail Y t) (fun i hi => by
    simp [rem,d.on_tail (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2]),zero_add]
lemma split (w u : V → ℝ) :
    (∑ i ∈ part Y t,main w t i*u i)+(∑ i ∈ tail Y t,rem w t i*u i) = ∑ i ∈ Y,w i*u i := by
  rw [d.main_sum,d.rem_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
lemma rest (w u : V → ℝ) :
    (∑ i ∈ tail Y t,rem w t i*u i) =
      (∑ i ∈ Y\part Y t,w i*u i)+(∑ i ∈ part Y t,rem w t i*u i) := by
  rw [d.rem_sum,← sum_sdiff (part_sub Y t)]
  congr 1
  exact sum_congr rfl fun i hi => by simp [rem,d.on_part (mem_sdiff.mp hi).2]
lemma total (w : V → ℝ) :
    (∑ i ∈ part Y t,main w t i)+(∑ i ∈ tail Y t,rem w t i) = ∑ i ∈ Y,w i := by
  simpa using d.split w (fun _ => 1)
end Cut
structure Chart (G : Web V) (Y : Finset V) (w l t g : V → ℝ) (δ θ a : ℝ)
    (D : Arcs V W) : Prop where
  pat : D.Pattern G Y (part Y t) w δ
  cut : Cut Y t
  cl : Full G (part Y t)
  positive : Nonneg Y g
  large : ∀ i ∈ tail Y t, θ ≤ 2*g i+l i
  allocated : (∑ i ∈ part Y t,main w t i*g i) ≤ a
  value : (∑ i ∈ tail Y t,rem w t i*g i) + a ≤ D.total - ∑ i ∈ Y, D.pay i*l i
  sharp : ∀ i ∈ Y, ∀ κ b : ℝ, 0 < κ → κ ≤ b → (∑ j ∈ part Y t,main w t j) ≤ b →
      1-δ+variance Y w t ≤ b →
      (∑ j ∈ missed G (part Y t) i, main w t j*(1-l i-l j)) ≤
        denom b κ (holes G (part Y t) (main w t) i)*(g i + a/κ)
lemma main_pos (p : Positive Y w) (t : V → ℝ) : Positive (part Y t) (main w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (mem_filter.mp h).2
lemma rem_pos (p : Positive Y w) (t : V → ℝ) : Positive (tail Y t) (rem w t) :=
  fun _ h => mul_pos (p _ (mem_filter.mp h).1) (sub_pos.mpr (mem_filter.mp h).2)
open Desk
lemma record [Fintype V] {u : V×V → ℝ} {c : V → ℝ} {hs : 0 < 1-δ} {Q : Moment V}
    (h : Play G Y (part Y t) J w l hs θ u c t Q) (pw : Positive Y w) :
    Chart G Y w l t (Projected.norm hs (stocked Y w) t c Q) δ θ
      (Projected.portion hs (stocked Y w) t c (part Y t) Q)
      (select G Y (part Y t) u (priority G Y (part Y t) u)) := by
  let C := part Y t
  let g := Projected.norm hs (stocked Y w) t c Q
  let A := Projected.portion hs (stocked Y w) t c C Q
  have d : Cut Y t := ⟨h.game.cube.1,h.game.cube.2,
    fun i hi => h.focus i (fun e => hi (h.sub e))⟩
  have b := h.book
  have eq (i : V) (hi : i ∈ C) : Projected.piece (stocked Y w) t i = main w t i := by
    unfold main Projected.piece; rw [stocked_here (h.sub hi)]
  have z : A + (∑ i ∈ C,rem w t i*g i) = Projected.budget (stocked Y w) c C Q := by
    rw [← Projected.portion_eq hs (stocked Y w) t]
    congr 1
    exact sum_congr rfl fun i hi => by rw [stocked_here (h.sub hi)]; rfl
  refine ⟨Arcs.Pattern.of_book b,d,b.cl,b.positive,?_,?_,?_,?_⟩
  · intro i hi
    have a := Projected.low h.game (mem_filter.mp hi).2
    rwa [stocked_here (tail_sub Y t hi)] at a
  · have y : (∑ i ∈ C,main w t i*g i) + (∑ i ∈ C,rem w t i*g i) =
        ∑ i ∈ C,w i*g i := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by rw [← add_mul,main_add]
    exact le_of_add_le_add_right (y.le.trans (b.allocated.trans z.ge))
  · rw [d.rest,add_assoc,add_comm (∑ i ∈ part Y t,rem w t i * _),z]
    exact b.value
  intro i hi κ M pk uk uc us
  let H := missed G C i
  have s : H ⊆ C := filter_subset ..
  have k : ∀ j ∈ C, 0 < Projected.piece (stocked Y w) t j :=
    fun j hj => (main_pos pw t j hj).trans_eq (eq j hj).symm
  have miss (j : V) (hj : j ∈ H) : (i,j) ∈ market G Y :=
    mem.mpr ⟨hi,h.sub (s hj),(mem_filter.mp hj).2⟩
  have v : Projected.spread (stocked Y w) t C = variance Y w t :=
    sum_congr rfl fun j hj => by rw [stocked_here (h.sub hj)]
  have r := Projected.pro_rata h.game h.focus k miss s pk uk (v.symm ▸ us)
    ((sum_congr rfl eq).le.trans uc)
  have y : (∑ j ∈ H, Projected.piece (stocked Y w) t j * Tester.price (stocked Y l) (i,j)) =
       (∑ j ∈ H, main w t j*(1-l i-l j)) := by
    refine sum_congr rfl fun j hj => ?_
    simp only [Tester.price,stocked_here hi,stocked_here (h.sub (s hj)),eq _ (s hj)]
  dsimp only at r
  rw [y,sum_congr rfl (fun j hj => eq j (s hj))] at r
  exact r
end Soft
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Soft
open Strong Game617
def copies (X : Finset V) (t : V → ℝ) := (part X t).disjSum (tail X t)
def orig : V ⊕ V → V := Sum.elim id id
def double (G : Web V) : Web (V ⊕ V) where
  link i j := G.link (orig i) (orig j)
  diag _ := G.diag _
  sym e := G.sym e
def divide (w t : V → ℝ) := Sum.elim (main w t) (rem w t)
def combine (t : V → ℝ) (v : V ⊕ V → ℝ) (i : V) :=
  (if 0 < t i then v (.inl i) else 0) + (if t i < 1 then v (.inr i) else 0)
variable {v' : V ⊕ V → ℝ} {I : Finset (V ⊕ V)} {b : ℝ}
lemma sum_fold (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    (∑ i ∈ copies X t, v i) = ∑ i ∈ X, combine t v i := by
  rw [copies,sum_disjSum]
  simp only [part,tail,sum_filter,combine,sum_add_distrib]
lemma fold_mul (t : V → ℝ) (v : V ⊕ V → ℝ) (u : V → ℝ) (i : V) :
    combine t (fun j => v j * u (orig j)) i = combine t v i * u i := by
  simp only [combine,add_mul,ite_mul,zero_mul,orig,Sum.elim_inl,Sum.elim_inr,id_eq]
lemma fold_load (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ)
    (i : V ⊕ V) :
    load (double G) (copies X t) v i = load G X (combine t v) (orig i) := by
  rw [load,sum_fold,load]
  exact sum_congr rfl fun j _ => fold_mul t v (G.hit (orig i)) j
lemma fold_sq (G : Web V) (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) :
    sq (double G) (copies X t) v = sq G X (combine t v) := by
  rw [sq,rect_load,sq,rect_load]
  simp_rw [fold_load]
  rw [sum_fold]
  exact sum_congr rfl fun i _ => fold_mul t v (load G X (combine t v)) i
lemma fold_len (X : Finset V) (t : V → ℝ) (v : V ⊕ V → ℝ) (l : V → ℝ) :
    (∑ i ∈ copies X t,(l ∘ orig) i * v i) = ∑ i ∈ X, l i*combine t v i := by
  rw [sum_fold]
  refine sum_congr rfl fun i _ => ?_
  simp only [combine,mul_add,mul_ite,mul_zero,orig,Sum.elim_inl,Sum.elim_inr,id_eq,Function.comp_apply]
lemma in_left (i : V) : Sum.inl i ∈ copies X t ↔ i ∈ X ∧ 0 < t i := by
  simp [copies,part]
lemma in_right (i : V) : Sum.inr i ∈ copies X t ↔ i ∈ X ∧ t i < 1 := by
  simp [copies,tail]
lemma orig_mem {i : V ⊕ V} (hi : i ∈ copies X t) : orig i ∈ X := by
  cases i with
  | inl j => exact ((in_left _).mp hi).1
  | inr j => exact ((in_right _).mp hi).1
lemma sub_copy (s : Y ⊆ X) (t : V → ℝ) : copies Y t ⊆ copies X t := by
  rintro (i|i) hi
  · obtain ⟨a,b⟩ := (in_left _).mp hi
    exact (in_left _).mpr ⟨s a,b⟩
  obtain ⟨a,b⟩ := (in_right _).mp hi
  exact (in_right _).mpr ⟨s a,b⟩
lemma copy_pos (p : Positive X w) (t : V → ℝ) : Positive (copies X t) (divide w t) := by
  rintro (i|i) hi
  · exact main_pos p t _ (inl_mem_disjSum.mp hi)
  exact rem_pos p t _ (inr_mem_disjSum.mp hi)
lemma combine_nn (hv : Nonneg (copies X t) v') : Nonneg X (combine t v') := by
  intro i hi
  unfold combine
  refine add_nonneg ?_ ?_
  · split
    · exact hv _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact hv _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl
lemma combine_ub (h : ∀ i ∈ copies X t, v' i ≤ divide w t i) (w' : V ⊕ V → ℝ)
    (eq : w' = divide w t) (i : V) (hi : i ∈ X) :
    combine t v' i ≤ combine t w' i := by
  subst w'
  unfold combine
  apply add_le_add
  · split
    · exact h _ ((in_left i).mpr ⟨hi,by assumption⟩)
    exact le_rfl
  split
  · exact h _ ((in_right i).mpr ⟨hi,by assumption⟩)
  exact le_rfl
lemma Cut.recombine (d : Cut X t) (w : V → ℝ) : combine t (divide w t) = w := by
  funext i
  have a : (if 0 < t i then divide w t (.inl i) else 0) = main w t i := by
    split
    · rfl
    have z : t i = 0 := le_antisymm (le_of_not_gt (by assumption)) (d.nn i)
    simp [main,Projected.piece,z]
  have b : (if t i < 1 then divide w t (.inr i) else 0) = rem w t i := by
    split
    · rfl
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt (by assumption))
    simp [rem,z]
  exact (congrArg₂ (·+·) a b).trans (main_add w t i)
lemma Cut.recover (d : Cut X t) (w : V → ℝ) (J : Finset V) :
    (∑ i ∈ copies J t, divide w t i) = ∑ i ∈ J, w i := by
  rw [sum_fold,d.recombine]
lemma Cut.copy_box (d : Cut X t) (p : Box G X w l δ) :
    Box (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv hv
  rw [fold_len,fold_sq]
  refine p _ (combine_nn nv) ?_
  intro i hi
  have k := combine_ub hv _ rfl i hi
  rwa [d.recombine] at k
lemma split_norm {x y u v : ℝ} (pu : 0 < u) (pv : 0 < v) :
    (x+y)^2/(u+v) ≤ x^2/u+y^2/v := by
  field_simp
  linarith only [sq_nonneg (x*v-y*u)]
lemma Cut.copy_norm (d : Cut X t) (pw : Positive X w) (v : V ⊕ V → ℝ) :
    normCost X w (combine t v) ≤ normCost (copies X t) (divide w t) v := by
  rw [normCost,normCost,sum_fold]
  refine sum_le_sum fun i hi => ?_
  unfold combine
  by_cases h : 0 < t i
  · by_cases g : t i < 1
    · rw [if_pos h,if_pos h,if_pos g,if_pos g]
      exact (by
        have k := split_norm (x:=v (Sum.inl i)) (y:=v (Sum.inr i))
          (main_pos pw t i (mem_filter.mpr ⟨hi,h⟩)) (rem_pos pw t i (mem_filter.mpr ⟨hi,g⟩))
        rw [main_add] at k
        exact k)
    have z : t i = 1 := le_antisymm (d.ub i) (le_of_not_gt g)
    simp [divide,main,Projected.piece,z]
  have z : t i = 0 := le_antisymm (le_of_not_gt h) (d.nn i)
  simp [divide,rem,z]
lemma Cut.copy_pal (d : Cut X t) (p : Pal G X w l δ) (pw : Positive X w) (ud : δ ≤ 1) :
    Pal (double G) (copies X t) (divide w t) (l ∘ orig) δ := by
  intro v nv
  rw [fold_len,fold_sq]
  exact (p _ (combine_nn nv)).trans (add_le_add
    (mul_le_mul_of_nonneg_left (d.copy_norm pw v) (sub_nonneg.mpr ud)) le_rfl)
lemma Cut.copy_load (d : Cut X t) (G : Web V) (w : V → ℝ) (J : Finset V)
    (i : V ⊕ V) :
    load (double G) (copies J t) (divide w t) i = load G J w (orig i) := by
  rw [fold_load,d.recombine]
lemma Cut.copy_cost (d : Cut X t) (w l : V → ℝ) (J : Finset V) :
    lengthCost (copies J t) (divide w t) (l ∘ orig) = lengthCost J w l := by
  simp only [lengthCost,mul_sub,sum_sub_distrib,mul_one,d.recover]
  simp_rw [mul_comm (divide w t _)]
  rw [fold_len,d.recombine]
  simp_rw [mul_comm (l _)]
lemma cover_fold (G : Web V) (X : Finset V) (t : V → ℝ) (I : Finset (V ⊕ V)) :
    cover (double G) (copies X t) I = copies (cover G X (I.image orig)) t := by
  ext i
  have a : (∃ j ∈ I, (double G).link j i) ↔ ∃ j ∈ I.image orig, G.link j (orig i) := by
    constructor
    · rintro ⟨j,hj,e⟩
      exact ⟨orig j,mem_image_of_mem _ hj,e⟩
    rintro ⟨j,hj,e⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hj
    exact ⟨k,hk,e⟩
  rw [cover,mem_filter,a]
  cases i <;> simp only [in_left,in_right] <;> rw [cover,mem_filter] <;> simp only [orig,Sum.elim_inl,Sum.elim_inr,id_eq] <;> tauto
lemma Cut.copy_wide (d : Cut X t) (a : Wide G X w b) :
    Wide (double G) (copies X t) (divide w t) b := by
  intro I s g
  have u : I.image orig ⊆ X := by
    intro i hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    exact orig_mem (s hx)
  have e : Free G (I.image orig) := by
    intro i hi j hj ne
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hj
    exact g _ hx _ hy (fun e => ne (congrArg _ e))
  have inj : Set.InjOn orig (I : Set (V ⊕ V)) := by
    intro x hx y hy eq
    by_contra ne
    exact g x hx y hy ne (show G.link (orig x) (orig y) by rw [eq]; exact G.diag _)
  rw [cover_fold,d.recover,← card_image_of_injOn inj]
  exact a _ u e
def front (Y : Finset V) (t : V → ℝ) := (part Y t).disjSum (∅ : Finset V)
lemma front_sub (Y : Finset V) (t : V → ℝ) : front Y t ⊆ copies Y t := by
  rintro (i|i) hi
  · exact inl_mem_disjSum.mpr (inl_mem_disjSum.mp hi)
  simp [front] at hi
lemma rest_copy (Y : Finset V) (t : V → ℝ) :
    @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t) = (∅ : Finset V).disjSum (tail Y t) := by
  ext i
  cases i <;> simp [front,copies]
lemma front_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ front Y t,f i = ∑ i ∈ part Y t, f (.inl i) := by simp [front]
lemma back_sum (Y : Finset V) (t : V → ℝ) (f : V ⊕ V → ℝ) :
    ∑ i ∈ @SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t),f i = ∑ i ∈ tail Y t, f (.inr i) := by
  simp [rest_copy]
lemma front_full (h : Full G (part Y t)) : Full (double G) (front Y t) := by
  intro i hi j hj
  have a (k : V ⊕ V) (hk : k ∈ front Y t) : orig k ∈ part Y t := by
    cases k
    · exact inl_mem_disjSum.mp hk
    simp [front] at hk
  exact h _ (a _ hi) _ (a _ hj)
lemma front_cost (Y : Finset V) (t w l : V → ℝ) :
    lengthCost (front Y t) (divide w t) (l ∘ orig) = lengthCost (part Y t) (main w t) l := by
  rw [lengthCost,front_sum]; rfl
lemma front_holes (G : Web V) (Y : Finset V) (t w : V → ℝ) (i : V) :
    holes (double G) (front Y t) (divide w t) (.inr i) = holes G (part Y t) (main w t) i := by
  rw [holes,missed,sum_filter,front_sum,holes,missed,sum_filter]
  rfl
variable {c k T z E₀ ρ : ℝ} {h u : V → ℝ}
structure Survey (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ c k b T : ℝ) : Prop where
  pos : Positive X w
  len : ∀ i ∈ X, 1 ≤ l i
  sub : Y ⊆ X
  cut : Cut Y t
  cl : Full G (part Y t)
  mass : (∑ i ∈ part Y t,main w t i) = c
  other : (∑ i ∈ tail Y t,rem w t i) = k
  up : lengthCost Y w l ≤ T
  pal : Pal G X w l δ
  box : Box G X w l δ
  wide : Wide G X w b
  lo : 0 ≤ δ
  hi : δ ≤ 1
def Bonus (G : Web V) (X Y : Finset V) (w t u : V → ℝ) (c b z ρ : ℝ) :=
  0 ≤ ρ ∧ ∀ i ∈ tail Y t, (u i)^2 ≤ ρ * max 0
    (c-z+(b-1)-holes G (part Y t) (main w t) i-Arcs.surplus G X w z i)
namespace Survey
variable (m : Survey G X Y w l t δ c k b T)
include m
lemma sample (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t,h i ≤ 1) :
    Sample (double G) (copies Y t) (front Y t) (divide w t) (l ∘ orig) (h ∘ orig) c k T := by
  refine ⟨copy_pos (m.pos.mono m.sub) _,fun _ hi => m.len _ (m.sub (orig_mem hi)),front_sub ..,
    front_full m.cl,?_,?_,?_,?_,?_⟩
  · rw [front_sum]; exact m.mass
  · rw [back_sum]; exact m.other
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact a _ (inr_mem_disjSum.mp hi)
  · rintro (i|i) hi
    · simp [rest_copy] at hi
    rw [rest_copy] at hi
    exact d _ (inr_mem_disjSum.mp hi)
  rw [m.cut.copy_cost]
  exact m.up
lemma reward (a : Bonus G X Y w t u c b z ρ) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (front Y t)) (u ∘ orig) (ρ*c) := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t, divide w t i) = c := by rw [front_sum]; exact m.mass
  intro I si g
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have r := v.capped (copy_pos m.pos t).nn s ((si.trans sdiff_subset).trans sub)
    g (t:=net (double G) (copies X t) (front Y t) (divide w t) b) (fun i _ => le_rfl)
  rw [wt] at r
  apply le_trans _ (mul_le_mul_of_nonneg_left r a.1)
  rw [mul_sum]
  refine sum_le_sum ?_
  rintro (i|i) hi
  · have j := si hi
    simp [rest_copy] at j
  have j := si hi
  rw [rest_copy] at j
  rw [net_eq _ _ s wt b z,front_holes,Arcs.surplus,e.copy_load]
  exact a.2 _ (inr_mem_disjSum.mp j)
lemma common (mi : ∀ i ∈ X,1+z ≤ load G X w i) {i : V} (hi : i ∈ tail Y t) :
    let f := holes G (part Y t) (main w t) i
    f * (c+2*(b-1)-2*z-f-Arcs.surplus G X w z i) ≤
      ∑ j ∈ part Y t,main w t j * Arcs.surplus G X w z j := by
  have e := m.cut.extend m.sub
  have v := e.copy_wide m.wide
  have s := (front_sub Y t).trans (sub_copy m.sub t)
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have j := v.pair (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sub_copy m.sub t (inr_mem_disjSum.mpr hi)) z (by
      intro i hi; rw [e.copy_load]; exact mi _ (orig_mem hi))
  rw [front_holes,front_sum] at j
  simp only [Arcs.surplus,e.copy_load] at j
  exact j
end Survey
end Soft
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Savings
open Matrix
variable [Fintype V]
def act (A : Matrix V V ℝ) (g : V → V → ℝ) := ∑ i, ∑ j, A i j * g i j
def tens (A B : Matrix V V ℝ) (g : V → V → ℝ) :=
  act A (fun i j => act B (fun k l => g i k * g j l))
lemma tens_nn {A B : Matrix V V ℝ} (pa : A.PosSemidef) (pb : B.PosSemidef)
    (g : V → V → ℝ) : 0 ≤ tens A B g := by
  have a := (pa.kronecker pb).dotProduct_mulVec_nonneg (fun i => g i.1 i.2)
  simp only [dotProduct,mulVec,star_trivial,Fintype.sum_prod_type,
    kroneckerMap_apply, mul_sum] at a
  apply a.trans_eq
  unfold tens act
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
lemma tens_le {R A : Matrix V V ℝ} (p : (R-A).PosSemidef) (q : (R+A).PosSemidef)
    (g : V → V → ℝ) : tens A A g ≤ tens R R g := by
  have t : tens (R-A) (R+A) g + tens (R+A) (R-A) g =
      2 * tens R R g - 2 * tens A A g := by
    simp only [tens,act,Matrix.sub_apply,Matrix.add_apply,mul_sum,← sum_sub_distrib,
      ← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
      sum_congr rfl fun _ _ => by ring
  linarith only [t,tens_nn p q g,tens_nn q p g]
lemma psd {A : Matrix V V ℝ} (sy : ∀ i j, A i j = A j i)
    (p : ∀ u : V → ℝ, 0 ≤ act A (fun i j => u i * u j)) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · exact IsHermitian.ext fun i j => by simp [sy i j]
  intro u
  apply (p u).trans_eq
  simp only [act,dotProduct,mulVec,star_trivial,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
def cushion (Y : Finset V) (w : V → ℝ) : Matrix V V ℝ :=
  Matrix.of fun i j => if i ∈ Y then if i=j then w i else 0 else 0
omit [Fintype V] in
lemma cushion_sym (Y : Finset V) (w : V → ℝ) (i j : V) :
    cushion Y w i j = cushion Y w j i := by
  by_cases e : i=j
  · subst i; rfl
  simp [cushion,e,Ne.symm e]
lemma cushion_act (Y : Finset V) (w : V → ℝ) (g : V → V → ℝ) :
    act (cushion Y w) g = ∑ i ∈ Y,w i*g i i := by
  simp [act,cushion,ite_mul]
def joined (D : Arcs V W) (C : Finset V) : Matrix V V ℝ :=
  Matrix.of fun i j => ∑ e ∈ D.E,
    ((if D.fst e = i ∧ D.snd e = j then D.away C e else 0) +
      (if D.snd e = i ∧ D.fst e = j then D.away C e else 0))
omit [Fintype V] in
lemma joined_sym (D : Arcs V W) (C : Finset V) (i j : V) :
    joined D C i j = joined D C j i := by
  unfold joined
  simp only [Matrix.of_apply]
  exact sum_congr rfl fun _ _ => by simp only [and_comm,add_comm]
lemma joined_act (D : Arcs V W) (C : Finset V) (g : V → V → ℝ) :
    act (joined D C) g = ∑ e ∈ D.E, D.away C e*(g (D.fst e) (D.snd e)+g (D.snd e) (D.fst e)) := by
  simp only [act,joined,Matrix.of_apply,sum_mul]
  simp_rw [sum_comm (t:=D.E)]
  refine sum_congr rfl fun e _ => ?_
  simp [add_mul,ite_mul,ite_and,sum_add_distrib,mul_add]
omit [Fintype V] in
lemma boundary (h : D.Pattern G Y C w δ) (u : V → ℝ) :
    (∑ e ∈ D.E,D.away C e*(u (D.fst e)*u (D.snd e)+u (D.snd e)*u (D.fst e))) ≤
      ∑ i ∈ Y\C, (w-D.pay) i * (u i*u i) := by
  let g := fun i => if i ∈ C then 0 else u i
  have eq (i : V) (hi : i ∈ C) : g i=0 := if_pos hi
  have bound := h.outer g eq
  have a : ∑ i ∈ Y\C,(w-D.pay) i * (u i*u i) = ∑ i ∈ Y,(w i-D.pay i)*(g i)^2 := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=C) (fun i hi => by simp [eq i hi]),add_zero]
    exact sum_congr rfl fun i hi => by simp only [Pi.sub_apply,g,if_neg (mem_sdiff.mp hi).2,pow_two]
  rw [a]
  simp only [sub_mul,sum_sub_distrib]
  rw [Arcs.pay,h.integrate]
  apply le_trans _ (sub_le_sub bound le_rfl)
  rw [← sum_sub_distrib]
  refine le_of_eq (sum_congr rfl ?_)
  intro e he
  by_cases a : D.snd e ∈ C
  · simp only [Arcs.away,if_pos a,Arcs.cost,eq _ a]; ring
  simp only [Arcs.away,if_neg a,Arcs.cost,g,if_neg (h.side e he)]
  ring
lemma psd_pair (h : D.Pattern G Y C w δ) :
    (cushion (Y\C) (w-D.pay)-joined D C).PosSemidef ∧
    (cushion (Y\C) (w-D.pay)+joined D C).PosSemidef := by
  constructor
  · refine psd (fun i j => by simp only [Matrix.sub_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R-A) g = act R g - act A g from by
      intros; simp only [act,Matrix.sub_apply,sub_mul,sum_sub_distrib],
      cushion_act,joined_act,sub_nonneg]
    exact boundary h _
  · refine psd (fun i j => by simp only [Matrix.add_apply,cushion_sym _ _ i j,joined_sym _ _ i j]) ?_
    intro u
    rw [show ∀ R A : Matrix V V ℝ, ∀ g, act (R+A) g = act R g + act A g from by
      intros; simp only [act,Matrix.add_apply,add_mul,sum_add_distrib],
      cushion_act,joined_act,← neg_le_iff_add_nonneg]
    have a := boundary h (fun i => |u i|)
    simp only [← abs_mul,abs_mul_self] at a
    apply le_trans _ a
    rw [← sum_neg_distrib]
    apply sum_le_sum
    intro e he
    rw [← mul_neg]
    apply mul_le_mul_of_nonneg_left _ ((h.away_bounds C).1 e he)
    rw [neg_add]
    exact add_le_add (neg_le_abs _) (neg_le_abs _)
def gap (G : Web V) (i j : V) := 1-G.hit i j
lemma tens_gap (G : Web V) (Y : Finset V) (v : V → ℝ) :
    tens (cushion Y v) (cushion Y v) (gap G) = Arcs.gone G Y v := by
  rw [tens,cushion_act,Arcs.gone_rows]
  refine sum_congr rfl fun i _ => ?_
  rw [cushion_act,mul_sum]
  exact sum_congr rfl fun j _ => by
    by_cases a : G.link i j <;> simp [gap,Web.hit,a]
lemma row_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun i _ => f i) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  rfl
lemma col_join (h : D.Ready G Y) (C : Finset V) (f : V → ℝ) :
    act (joined D C) (fun _ j => f j) = ∑ i ∈ Y, D.inLoad C i*f i := by
  rw [joined_act,Arcs.inLoad,h.integrate]
  exact sum_congr rfl fun i _ => by rw [Arcs.cost,add_comm]
lemma join_const (D : Arcs V W) (C : Finset V) (x : ℝ) :
    act (joined D C) (fun _ _ => x) = 2*D.innerMass C*x := by
  rw [joined_act,← sum_mul,Arcs.innerMass]
  ring
omit [Fintype V] in
lemma joined_nonneg (h : D.Ready G Y) (C : Finset V) (i j : V) :
    0 ≤ joined D C i j := by
  simp only [joined,Matrix.of_apply]
  exact sum_nonneg fun e he => add_nonneg
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
    (by split; exact (h.away_bounds C).1 _ he; exact le_rfl)
lemma act_minus (A : Matrix V V ℝ) (u v : V → V → ℝ) :
    act A (fun i j => u i j-v i j) = act A u-act A v := by
  simp only [act,mul_sub,sum_sub_distrib]
lemma tensor_return (h : D.Pattern G Y C w δ) :
    4*D.innerMass C ^ 2 ≤ 2*sq G Y (D.inLoad C)+Arcs.gone G (Y\C) (w-D.pay) := by
  obtain ⟨a,b⟩ := psd_pair h
  have z := tens_le a b (gap G)
  rw [tens_gap] at z
  let A := joined D C
  have q (i j : V) :
      2*D.innerMass C*1 - load G Y (D.inLoad C) i - load G Y (D.inLoad C) j ≤
      act A (fun k l => gap G i k * gap G j l) := by
    change 2*D.innerMass C*1 - (∑ k ∈ Y,D.inLoad C k * G.hit i k) -
      (∑ l ∈ Y,D.inLoad C l * G.hit j l) ≤ _
    rw [← join_const,← row_join h.toReady,← col_join h.toReady,← act_minus,← act_minus]
    refine sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
    apply mul_le_mul_of_nonneg_left _ (joined_nonneg h.toReady C k l)
    unfold gap
    linarith only [mul_nonneg (G.nn i k) (G.nn j l)]
  have t : act A (fun i j => 2*D.innerMass C*1 - load G Y (D.inLoad C) i -
      load G Y (D.inLoad C) j) ≤ Arcs.gone G (Y\C) (w-D.pay) := by
    apply le_trans _ z
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_left (q i j) (joined_nonneg h.toReady C i j)
  unfold A at t
  rw [act_minus,act_minus,join_const,row_join h.toReady,col_join h.toReady] at t
  rw [sq,rect_load]
  linarith only [t]
omit [Fintype V] in
lemma gone_cut (_nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G Y v = Arcs.gone G (Y\C) v + Arcs.gone G C v +
      2 * ∑ i ∈ Y\C,v i * holes G C v i := by
  have hh : ∑ i ∈ Y\C,v i * holes G C v i =
      (∑ i ∈ Y\C,v i)*(∑ i ∈ C,v i) - rect G C (Y\C) v v := by
    rw [rect_sym,rect_load,sum_mul,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_sub,show (∑ i ∈ C,v i) - load G C v i = holes G C v i by
      linarith only [holes_add G C v i]]
  rw [hh,Arcs.gone,Arcs.gone,Arcs.gone,sq_split G sub,← sum_sdiff sub]
  ring
omit [Fintype V] in
lemma gone_increase (nv : Nonneg Y v) (sub : C ⊆ Y) :
    Arcs.gone G (Y\C) v + 2*(∑ i ∈ Y\C,v i * holes G C v i) ≤ Arcs.gone G Y v := by
  have b : 0 ≤ Arcs.gone G C v := sub_nonneg.mpr (sq_upper _ (nv.mono sub))
  rw [gone_cut nv sub]
  linarith only [b]
def SpreadBound (D : Arcs V W) (Y C : Finset V) (w : V → ℝ) (δ : ℝ) :=
  ∀ F ⊆ C, ∀ a : ℝ, let P := ∑ i ∈ F,D.pay i
    2*a*P-a^2*((∑ i ∈ Y\C,w i)-4*D.innerMass C)-P^2/(1-δ) ≤ ∑ i ∈ F, (w-D.pay) i
omit [Fintype V] in
lemma support_paid (h : D.Pattern G Y C w δ) (s : F ⊆ C) :
    ∑ i ∈ F,D.pay i = ∑ e ∈ D.E,if D.snd e ∈ F then D.wt e else 0 := by
  let v : V → ℝ := fun i => if i ∈ F then 1 else 0
  have e : ∑ i ∈ Y,D.pay i*v i = ∑ i ∈ F,D.pay i := by
    rw [← sum_sdiff (s.trans h.sub),sum_eq_zero (s:=Y\F) (fun i hi => by
      simp [v,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← e,Arcs.pay,h.integrate]
  exact sum_congr rfl fun i hi => by
    simp only [Arcs.cost,v,if_neg (fun e => h.side i hi (s e)),zero_add,mul_ite,mul_one,mul_zero]
omit [Fintype V] in
lemma norm_minor (pw : Positive Y w) (f x : V → ℝ) :
    2*(∑ i ∈ Y,x i*f i) - (∑ i ∈ Y,w i*(f i)^2) ≤ normCost Y w x := by
  rw [mul_sum,← sum_sub_distrib]
  refine sum_le_sum fun i hi => ?_
  have a := pw i hi
  apply (le_div_iff₀ a).mpr
  linarith only [sq_nonneg (w i*f i-x i)]
omit [Fintype V] in
theorem spread_of (h : D.Pattern G Y C w δ) (pw : Positive Y w)
    (ud : δ < 1) (t : V → ℝ) (nt : Nonneg Y t) (ub : ∀ i ∈ Y,t i ≤ 1)
    (off : ∀ i ∉ C,t i = 0)
    (p : ∀ v, normCost Y w (D.both v) - (∑ i ∈ Y,D.both v i*t i)^2/(1-δ) ≤
       normCost D.E D.wt v) : SpreadBound D Y C w δ := by
  intro F s a P
  let v := fun e => if D.snd e ∈ F then D.wt e else 2*a*D.away C e
  let f := fun i => if i ∈ C then if i ∈ F then (1:ℝ) else 0 else a
  have e : (∑ i ∈ Y, D.both v i*t i)^2 ≤ P^2 := by
    rw [h.integrate]
    unfold P
    rw [support_paid h s]
    apply pow_le_pow_left₀
    · refine sum_nonneg fun i hi => ?_
      unfold Arcs.cost v Arcs.away
      rw [off _ (h.side i hi),zero_add]
      by_cases b : D.snd i ∈ C
      · rw [if_pos b,mul_zero]
        apply mul_nonneg _ (nt _ (h.right i hi))
        split; exact h.pos.nn i hi; exact le_rfl
      rw [off _ b,mul_zero]
    refine sum_le_sum fun i hi => ?_
    unfold Arcs.cost v Arcs.away
    rw [off _ (h.side i hi),zero_add]
    by_cases b : D.snd i ∈ C
    · rw [if_pos b,mul_zero]
      split
      · exact mul_le_of_le_one_right (h.pos.nn i hi) (ub _ (h.right i hi))
      rw [zero_mul]
    rw [off _ b,mul_zero,if_neg (fun e => b (s e))]
  have r : (∑ i ∈ Y, w i*(f i)^2) = (∑ i ∈ Y\C,w i)*a^2+∑ i ∈ F,w i := by
    rw [← sum_sdiff h.sub,sum_mul]
    congr 1
    · exact sum_congr rfl fun i hi => by simp [f,(mem_sdiff.mp hi).2]
    rw [← sum_sdiff s,sum_eq_zero (s:=C\F) (fun i hi => by
      simp [f,(mem_sdiff.mp hi).1,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [f,s hi,hi]
  have q : 2*(∑ i ∈ Y,D.both v i*f i) - normCost D.E D.wt v =
      (1+2*a)*P+4*a^2*D.innerMass C := by
    unfold P
    rw [h.integrate,normCost,support_paid h s,Arcs.innerMass,mul_sum,mul_sum,mul_sum,
      ← sum_sub_distrib,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have n := h.pos i hi
    simp only [v,Arcs.cost,f,Arcs.away,if_neg (h.side i hi)]
    by_cases g : D.snd i ∈ F
    · rw [if_pos g,if_pos (s g),if_pos g,if_pos g,if_pos (s g)]
      field_simp
      ring
    simp only [if_neg g]
    split <;> field_simp <;> ring
  have j := norm_minor pw f (D.both v)
  rw [r] at j
  simp only [Pi.sub_apply,sum_sub_distrib]
  unfold P at *
  linarith only [p v,q,j,div_le_div_of_nonneg_right e (sub_nonneg.mpr ud.le)]
open Game617 Desk Soft
open Arcs
omit [Fintype V] in
lemma split_return (h : D.Pattern G Y C w δ) :
    rect G C Y D.pay D.pay + (1/2)*rect G Y Y (D.inLoad C) D.pay ≤ D.returned G Y := by
  let v := fun i => if i ∈ C then load G Y D.pay i else 0
  have a : (∑ i ∈ Y,D.pay i*v i) = rect G C Y D.pay D.pay := by
    rw [← sum_sdiff h.sub,sum_eq_zero (s:=Y\C) (fun i hi => by simp [v,(mem_sdiff.mp hi).2]),
      zero_add,rect_load]
    exact sum_congr rfl fun i hi => by simp [v,hi]
  rw [← a,Arcs.returned,rect_load,rect_load,gather_sum h.right,Arcs.inLoad,Arcs.pay,
    h.integrate,h.integrate,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  by_cases e : D.snd i ∈ C
  · simp [Arcs.away,e,Arcs.cost,v,h.side i hi,Arcs.pay]
  have j := mul_le_mul_of_nonneg_left (h.heavy _ hi e) (h.pos.nn _ hi)
  unfold Arcs.pay at j
  simp only [Arcs.away,if_neg e,Arcs.cost,v,Arcs.pay,if_neg (h.side i hi)]
  linarith only [j]
omit [Fintype V] in
lemma mixed (h : D.Pattern G Y C w δ) :
    (D.total-D.innerMass C)^2 + (1/2)*sq G Y (D.inLoad C) +
      (3/2)*rect G Y C (D.inLoad C) D.pay ≤ D.returned G Y := by
  have r := split_return h
  rw [rect_right G h.sub C D.pay D.pay,rect_right G h.sub Y (D.inLoad C) D.pay] at r
  have s : rect G C C D.pay D.pay = (D.total-D.innerMass C)^2 := by
    rw [← sq, sq_full h.cl,h.in_clique]
  have a (T : Finset V) (v : V → ℝ) :
      rect G C T (D.inLoad C) v = 0 := by
    rw [rect_load]
    exact sum_eq_zero fun i hi => by rw [h.in_off i hi,zero_mul]
  have b (v : V → ℝ) : rect G Y C v (D.inLoad C) = 0 := by rw [rect_sym,a]
  have u : sq G Y (D.inLoad C) ≤ rect G Y (Y\C) (D.inLoad C) D.pay := by
    rw [sq,rect_right G h.sub,b,add_zero]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (h.in_bounds C j).2 (h.in_bounds C i).1) (G.nn _ _)
  have q : rect G Y C (D.inLoad C) D.pay ≤ rect G C (Y\C) D.pay D.pay := by
    rw [rect_left G h.sub,a,add_zero,rect_sym G C]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (h.in_bounds C i).2 (h.pay_nn _)) (G.nn _ _)
  linarith only [r,s,u,q]
lemma unit_mix {j x y L r : ℝ} (nx : 0 ≤ x) (ny : 0 ≤ y) (hx : x ≤ j) (hy : y ≤ j)
    (r0 : 0 ≤ r) (r1 : r ≤ 3/2) (r2 : r ≤ 4*L*j) :
    r*j ≤ 3/2*(j-x+(j-y))+4*L*x*y := by
  have u := mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)
  rcases (nx.trans hx).eq_or_lt with e|pj
  · rw [← e,show x=0 by linarith,show y=0 by linarith]
    norm_num
  apply le_of_mul_le_mul_left _ pj
  linarith only [mul_le_mul_of_nonneg_left u r0,
    mul_le_mul_of_nonneg_right r2 (mul_nonneg nx ny),
    mul_le_mul_of_nonneg_left r1 (mul_nonneg pj.le (add_nonneg
      (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)))]
omit [Fintype V] in
lemma collect_scaled (h : D.Pattern G Y C w δ) {ρ r : ℝ}
    (p : 0 ≤ ρ) (nr : 0 ≤ r) (ur : r ≤ 3/2) (u : r ≤ 4*ρ*(D.total-D.innerMass C)) :
    r*(D.total-D.innerMass C)*D.innerMass C ≤
       3/2*rect G Y C (D.inLoad C) D.pay +
       2*ρ * ∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i) := by
  have t := boundary h (holes G C D.pay)
  let j := D.total-D.innerMass C
  have b (i : V) : 0 ≤ holes G C D.pay i ∧ holes G C D.pay i ≤ j := by
    refine ⟨sum_nonneg (fun _ _ => h.pay_nn _),?_⟩
    unfold j
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) (fun _ _ _ => h.pay_nn _)
  have e (i : V) : load G C D.pay i = j - holes G C D.pay i := by
    unfold j
    linarith only [h.in_clique,holes_add G C D.pay i]
  apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left t (by positivity)))
  rw [Arcs.innerMass,rect_load,Arcs.inLoad,h.integrate,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  rw [Arcs.cost,e,e]
  have a := b (D.fst i)
  have c := b (D.snd i)
  unfold j at *
  rw [← Arcs.innerMass]
  linarith only [mul_le_mul_of_nonneg_left
    (unit_mix a.1 c.1 a.2 c.2 nr ur u) ((h.away_bounds C).1 _ hi)]
open Arcs
omit [Fintype V] in
lemma thin (h : D.Pattern G Y C w δ) (s : SpreadBound D Y C w δ)
    {q : ℝ} (p : 0 < q) (u : q ≤ D.total) (uq : q ≤ 1-δ) :
    ∃ E : Arcs V W, E.Pattern G Y C w δ ∧ SpreadBound E Y C w δ ∧ E.total = q ∧
      ∀ f, Nonneg Y f → D.margin Y w f ≤ E.margin Y w f := by
  have dz := p.trans_le u
  let t := q/D.total
  have g : t ≤ 1 := (div_le_one dz).mpr u
  have pt : 0 < t := div_pos p dz
  have ps := p.trans_le uq
  refine ⟨D.scale t,h.scale (by linarith) pt g,?_,?_,?_⟩
  · have e : (D.scale t).innerMass C = t*D.innerMass C := by
      unfold innerMass
      rw [mul_sum]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : D.snd i ∈ C <;> simp [away,Arcs.scale,hi]
    have l : t*((∑ i ∈ Y\C,w i)-4*D.innerMass C) ≤
        (∑ i ∈ Y\C,w i)-4*(D.scale t).innerMass C := by
      rw [e]
      have nn : 0 ≤ D.innerMass C := sum_nonneg (h.away_bounds C).1
      linarith only [mul_le_of_le_one_left
        (show 0 ≤ ∑ i ∈ Y\C,w i by linarith only [h.count,dz,nn]) g]
    intro F sub a
    have b := s F sub a
    dsimp only at b ⊢
    simp only [Pi.sub_apply,scale_pay,sum_sub_distrib,← mul_sum] at b ⊢
    let P := ∑ i ∈ F,D.pay i
    have n : 0 ≤ P := sum_nonneg fun i _ => h.pay_nn _
    have m : t*P ≤ 1-δ := by
      apply le_trans _ uq
      rw [← div_mul_cancel₀ q dz.ne']
      refine mul_le_mul_of_nonneg_left ?_ pt.le
      apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun i _ _ => h.pay_nn _)
      rw [h.in_clique]
      exact sub_le_self _ (sum_nonneg (h.away_bounds C).1)
    have y : t*(P^2/(1-δ))-(t*P)^2/(1-δ) ≤ (1-t)*P := by
      field_simp
      linarith only [mul_le_mul_of_nonneg_left m (mul_nonneg (sub_nonneg.mpr g) n)]
    have nn : P ≤ ∑ i ∈ F,w i := sum_le_sum fun i hi => sub_nonneg.mp (h.residual _ (h.sub (sub hi)))
    dsimp only [P] at y
    linarith only [mul_le_mul_of_nonneg_left l (sq_nonneg a),
      mul_le_mul_of_nonneg_left b pt.le,y,mul_le_mul_of_nonneg_left nn (sub_nonneg.mpr g)]
  · rw [scale_total]; exact div_mul_cancel₀ _ dz.ne'
  intro f nf
  refine sum_le_sum fun i hi => ?_
  rw [scale_pay]
  exact mul_le_mul_of_nonneg_right (sub_le_sub_left
    (mul_le_of_le_one_left (h.pay_nn _) g) _) (nf _ hi)
end Savings
end
end Packet617
namespace Game617
open Finset
open scoped Classical
noncomputable section
variable {I : Type} [Fintype I] {w : I → ℝ}
namespace Tester
variable (S : Tester I)
lemma payoff_adaptive (E : Finset (I × I)) (w : I → ℝ) {r : (I → ℝ) → I → ℝ} (hr : Continuous r) :
    Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
      S.payoff E w (r p.2.2) p.1 p.2.1 p.2.2) := by
  unfold payoff spend volume value price
  apply Continuous.add
  · fun_prop
  refine continuous_finsetSum _ fun e _ => Continuous.mul (Continuous.sub ?_ ?_) ?_
  · fun_prop
  · exact (S.cpair e).comp (by fun_prop :
      Continuous (fun p : (I × I → ℝ) × ((I → ℝ) × Moment I) × (I → ℝ) =>
        (p.2.2,p.2.1.2)))
  · fun_prop
end Tester
end
end Game617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Track
open Game617 Desk Soft Savings
variable [Fintype V]
variable {z γ ν β c k s j n : ℝ} {i : V}
open Arcs
def front (G : Web V) (Y : Finset V) (w t : V → ℝ) := holes G Y (main w t)
def deep (G : Web V) (Y : Finset V) (w t : V → ℝ) (z : ℝ) :=
  fun i => max 0 (front G Y w t i-z)
def price (G : Web V) (X Y : Finset V) (w l : V → ℝ) (z γ ν β : ℝ) (t : V → ℝ) :=
  fun i => γ*(l i-1)+ν*surplus G X w z i+β*deep G Y w t z i
omit [Fintype V] in
lemma continuous_price (G : Web V) (X Y : Finset V) (w l : V → ℝ) (z γ ν β : ℝ) :
    Continuous (price G X Y w l z γ ν β) := by
  unfold price deep front holes main Projected.piece
  fun_prop
omit [Fintype V] in
lemma front_eq (d : Cut Y t) (w : V → ℝ) (G : Web V) (i : V) :
    front G Y w t i = holes G (part Y t) (main w t) i := by
  unfold front holes
  have s : missed G (part Y t) i ⊆ missed G Y i := filter_subset_filter _ (part_sub ..)
  rw [← sum_sdiff s]
  have e (j : V) (hj : j ∈ missed G Y i\missed G (part Y t) i) : main w t j = 0 := by
    obtain ⟨a,b⟩ := mem_sdiff.mp hj
    have h : j ∉ part Y t := fun u => b (mem_filter.mpr ⟨u,(mem_filter.mp a).2⟩)
    simp [main,Projected.piece,d.on_part h]
  rw [sum_eq_zero e,zero_add]
omit [Fintype V] in
lemma main_le (d : Cut Y t) (pw : Nonneg Y w) {i : V} (hi : i ∈ Y) : main w t i ≤ w i :=
  mul_le_of_le_one_right (pw _ hi) (d.ub _)
omit [Fintype V] in
lemma front_zero (d : Cut Y t) (cl : Full G (part Y t)) (w : V → ℝ)
    (hi : i ∈ part Y t) : front G Y w t i = 0 := by
  rw [front_eq d,holes]
  exact sum_eq_zero fun j hj =>
    ((mem_filter.mp hj).2 (cl i hi j (mem_filter.mp hj).1)).elim
omit [Fintype V] in
lemma deep_zero (d : Cut Y t) (cl : Full G (part Y t)) (w : V → ℝ) (nz : 0 ≤ z)
    (hi : i ∈ part Y t) : deep G Y w t z i = 0 := by
  unfold deep
  rw [front_zero d cl w hi,max_eq_left (by linarith : 0-z ≤ 0)]
omit [Fintype V] in
lemma deep_bound (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) (i : V) :
    deep G Y w t z i ≤ holes G (part Y t) (w-D.pay) i := by
  unfold deep
  rw [front_eq d]
  let C := part Y t
  have a : holes G C (main w t) i ≤ holes G C w i :=
    sum_le_sum fun _ hj => main_le d pw (h.sub (mem_filter.mp hj).1)
  have b : holes G C D.pay i ≤ z := by
    apply le_trans (sum_le_sum_of_subset_of_nonneg
      (show missed G C i ⊆ C from filter_subset ..) fun _ _ _ => h.pay_nn _)
    rw [h.in_clique]
    exact le_trans (sub_le_self _ (sum_nonneg (h.away_bounds C).1)) q
  apply max_le
  · exact sum_nonneg fun _ hj => h.residual _ (h.sub (mem_filter.mp hj).1)
  dsimp only [C] at *
  simp only [holes,Pi.sub_apply,sum_sub_distrib] at a b ⊢
  linarith only [a,b]
omit [Fintype V] in
lemma cross (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) :
    D.margin Y w (deep G Y w t z) ≤
      ∑ i ∈ Y\part Y t, (w-D.pay) i * holes G (part Y t) (w-D.pay) i := by
  rw [margin,← sum_sdiff h.sub,sum_eq_zero (s:=part Y t) fun i hi => by
    rw [deep_zero d h.cl w (h.total_nn.trans q) hi,mul_zero],add_zero]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (deep_bound h d pw q i) (h.residual _ (mem_sdiff.mp hi).1)
lemma paid (h : D.Pattern G Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (q : D.total ≤ z) :
    (D.total-D.innerMass (part Y t))^2 + D.innerMass (part Y t)^2 +
      2*D.margin Y w (deep G Y w t z) ≤ D.returned G Y+gone G Y (w-D.pay) := by
  let C := part Y t
  have a : 0 ≤ gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  have b : 0 ≤ rect G Y C (D.inLoad C) D.pay :=
    rect_nn G (fun i _ => (h.in_bounds C i).1) (fun i _ => h.pay_nn i)
  dsimp only [C] at a b
  linarith only [a,b,cross h d pw q,gone_increase (G:=G) h.residual h.sub,
    mixed h,tensor_return h]
omit [Fintype V] in
lemma paid_eq (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (z γ ν β : ℝ) :
    D.margin Y w (price G X Y w l z γ ν β t) =
      γ*D.defect Y w l + ν*D.margin Y w (surplus G X w z)+β*D.margin Y w (deep G Y w t z) := by
  unfold margin defect price
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring
omit [Fintype V] in
lemma priced {L : V → ℝ} (h : Chart G Y w L t g δ θ A₀ D) :
    A₀+(∑ i ∈ part Y t,main w t i*L i)+(∑ i ∈ tail Y t,rem w t i*(g i+L i)) ≤
      D.total + D.margin Y w L := by
  have e : D.margin Y w L = (∑ i ∈ Y,w i*L i)-(∑ i ∈ Y,D.pay i*L i) := by
    rw [margin,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sub_mul .. 
  simp only [mul_add,sum_add_distrib]
  linarith only [h.value,h.cut.split w L,e]
end Track
namespace Infer
open Arcs Track Soft Game617
variable {z γ ν β c k e T E P J H R : ℝ} {i : V}
structure Point (δ z γ ν β c k e P B F J u h f r : ℝ) : Prop where
  zero : 0 ≤ f
  full : f ≤ c
  length : 0 ≤ u
  extra : 0 ≤ h
  common : f*(c+2*e-2*z-f-h) ≤ J
  cap : r ≤ 1-(γ*u+ν*h+β*max 0 (f-z))
  large : r ≤ 0.75001 - (γ*u+ν*h+β*max 0 (f-z))/2
  test : ∀ κ b : ℝ, 0 < κ → κ ≤ b → c ≤ b → 1-δ+F ≤ b →
    denom b κ f * (r-P/κ) ≤ κ*(1-f/b)*(1-(γ*u+ν*h+β*max 0 (f-z)))+B
structure Plan (G : Web V) (X Y : Finset V) (w l t g : V → ℝ)
    (δ z γ ν β c k e T E P J H : ℝ) (D : Arcs V W) : Prop where
  survey : Survey G X Y w l t δ c k (1+e) T
  book : Chart G Y w (price G X Y w l z γ ν β t) t g δ 0.49998 P D
  tube : Savings.SpreadBound D Y (part Y t) w δ
  nz : 0 ≤ z
  nγ : 0 ≤ γ
  nν : 0 ≤ ν
  nβ : 0 ≤ β
  edge : c+k=1+z
  low : ∀ i ∈ X, 1+z ≤ load G X w i
  high : (∑ i ∈ X,w i * surplus G X w z i) ≤ H
  len : lengthCost (part Y t) (main w t) l = E
  gap : (∑ i ∈ part Y t, main w t i * surplus G X w z i) = J
  bad : D.total+D.margin Y w (price G X Y w l z γ ν β t) < z
namespace Plan
variable (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m
lemma pos : Positive Y w := m.survey.pos.mono m.survey.sub
lemma wc : Positive (part Y t) (main w t) := main_pos m.pos _
lemma wk : Positive (tail Y t) (rem w t) := rem_pos m.pos _
lemma nc : 0 ≤ c := m.survey.mass ▸ m.wc.nn.sum
lemma nk : 0 ≤ k := m.survey.other ▸ m.wk.nn.sum
lemma nP : 0 ≤ P := le_trans (sum_nonneg fun i hi =>
  mul_nonneg (m.wc.nn i hi) (m.book.positive _ (part_sub _ _ hi))) m.book.allocated
lemma nE : 0 ≤ E := m.len ▸ len_nonneg m.wc.nn fun i hi =>
  m.survey.len i (m.survey.sub (part_sub _ _ hi))
lemma nH : Nonneg X (surplus G X w z) := fun _ hi => sub_nonneg.mpr (m.low _ hi)
lemma nJ : 0 ≤ J := m.gap ▸ sum_nonneg fun _ hi =>
  mul_nonneg (m.wc.nn _ hi) (m.nH _ (m.survey.sub (part_sub _ _ hi)))
lemma degree : (∑ i ∈ tail Y t,rem w t i * surplus G X w z i) ≤ H-J := by
  rw [le_sub_iff_add_le',← m.gap,m.book.cut.split]
  exact le_trans (sum_le_sum_of_subset_of_nonneg m.survey.sub fun _ hi _ =>
    mul_nonneg (m.survey.pos.nn _ hi) (m.nH _ hi)) m.high
lemma length : (∑ i ∈ tail Y t,rem w t i * (l i-1)) ≤ T-E := by
  rw [le_sub_iff_add_le',← m.len,lengthCost]
  rw [m.book.cut.split w (fun i => l i-1)]
  exact m.survey.up
lemma nL : Nonneg Y (price G X Y w l z γ ν β t) :=
  fun i hi => add_nonneg (add_nonneg
    (mul_nonneg m.nγ (sub_nonneg.mpr (m.survey.len i (m.survey.sub hi))))
    (mul_nonneg m.nν (m.nH i (m.survey.sub hi)))) (mul_nonneg m.nβ (le_max_left ..))
lemma paid : ∑ i ∈ part Y t,main w t i * price G X Y w l z γ ν β t i = γ*E+ν*J := by
  rw [← m.len,← m.gap,lengthCost,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  unfold price
  rw [deep_zero m.book.cut m.book.cl w m.nz hi]
  ring
lemma last : (∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i)) +
    P+(γ*E+ν*J) ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t) := by
  rw [← m.paid]
  linarith only [priced m.book]
lemma cost : 0.24999*k + P+(γ*E+ν*J) +
     (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 < z := by
  have v : 0.24999*k + (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 ≤
      ∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i) := by
    rw [← m.survey.other,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (m.book.large i hi) (m.wk.nn _ hi)]
  linarith only [v,m.last,m.bad]
lemma budget : 0.24999*k + P+(γ*E+ν*J) < z := by
  have t : 0 ≤ ∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i :=
    sum_nonneg fun i hi => mul_nonneg (m.wk.nn _ hi) (m.nL _ (tail_sub _ _ hi))
  linarith only [m.cost,t]
lemma high_cost (hi : i ∈ tail Y t) :
    1 ≤ 4.001*g i+2.001*price G X Y w l z γ ν β t i := by
  linarith only [m.book.large i hi,m.nL i (tail_sub _ _ hi)]
lemma point (hi : i ∈ tail Y t) :
    Point δ z γ ν β c k e P (γ*E+ν*J) (variance Y w t) J (l i-1)
      (surplus G X w z i) (front G Y w t i)
      (1-g i-price G X Y w l z γ ν β t i) := by
  have yi := tail_sub _ _ hi
  let C := part Y t
  let F := missed G C i
  have s : F ⊆ C := filter_subset ..
  have fe := front_eq m.book.cut w G i
  refine ⟨?_,?_,sub_nonneg.mpr (m.survey.len i (m.survey.sub yi)),m.nH i (m.survey.sub yi),
    ?_,?_,?_,?_⟩
  · rw [fe]
    exact sum_nonneg (m.wc.nn.mono s)
  · rw [fe,← m.survey.mass]
    exact sum_le_sum_of_subset_of_nonneg s fun _ hj _ => m.wc.nn _ hj
  · have a := m.survey.common m.low hi
    dsimp only at a
    rw [fe,← m.gap]
    linarith only [a]
  · unfold price deep
    linarith only [m.book.positive i yi]
  · have a := m.book.large _ hi
    unfold price deep at a ⊢
    linarith only [a]
  intro κ b pk u hc hb
  let L := price G X Y w l z γ ν β t
  have a := m.book.sharp _ yi κ b pk u (m.survey.mass.le.trans hc) hb
  have b : (∑ j ∈ F,main w t j * L j) ≤ γ*E+ν*J := by
    apply le_trans _ m.paid.le
    exact sum_le_sum_of_subset_of_nonneg s fun _ hj _ =>
      mul_nonneg (m.wc.nn _ hj) (m.nL _ (part_sub _ _ hj))
  dsimp only [L,F,C] at b
  simp only [mul_sub _ (1-price _ _ _ _ _ _ _ _ _ _ _) _,sum_sub_distrib,← sum_mul] at a
  unfold price deep at a b ⊢
  rw [fe] at a ⊢
  unfold denom holes at a ⊢
  linarith only [a,b]
def exact0 (f : ℝ) : ℝ := if f=0 then 1 else 0
lemma variance_dual (a : ℝ) :
    variance Y w t ≤
      a^2*(∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i)) +
      (1-a)^2*(4.001*P+2.001*(γ*E+ν*J)) := by
  let L := price G X Y w l z γ ν β t
  have r : (∑ i ∈ part Y t,rem w t i) ≤
      ∑ i ∈ tail Y t,rem w t i * exact0 (front G Y w t i) := by
    rw [m.book.cut.rem_sum]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (part_sub Y t) ?_)
    · exact sum_le_sum fun i hi => by
        rw [front_zero m.book.cut m.book.cl w hi]; simp [exact0]
    intro i hi _
    exact mul_nonneg (mul_nonneg (m.pos.nn _ hi) (sub_nonneg.mpr (m.book.cut.ub _))) (by
      unfold exact0; split <;> norm_num)
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left r (sq_nonneg _))
    (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left m.book.allocated
    (by norm_num : (0:ℝ)≤4.001)) (mul_le_mul_of_nonneg_left m.paid.le (by norm_num : (0:ℝ)≤2.001)))
      (sq_nonneg _)))
  simp only [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have s := part_sub _ _ hi
  have n := m.pos.nn i s
  have y := m.wc.nn i hi
  have n₁ := m.book.positive i s
  have n₂ := m.nL i s
  rcases (m.book.cut.ub i).eq_or_lt with b|b
  · change w i*t i*(1-t i) ≤ _
    rw [b,sub_self,mul_zero]
    exact add_nonneg (mul_nonneg (sq_nonneg _) (mul_nonneg n (sub_nonneg.mpr (m.book.cut.ub _))))
      (mul_nonneg (sq_nonneg _) (add_nonneg (mul_nonneg (by norm_num) (mul_nonneg y n₁))
        (mul_nonneg (by norm_num) (mul_nonneg y n₂))))
  have g := m.high_cost (i:=i) (mem_filter.mpr ⟨s,b⟩)
  have e := mul_le_mul_of_nonneg_left g (mul_nonneg (sq_nonneg (1-a)) y)
  unfold main Projected.piece at e ⊢
  unfold rem
  linarith only [e,mul_nonneg n (sq_nonneg (t i-a))]
lemma et : E ≤ T := by
  have n : 0 ≤ ∑ i ∈ tail Y t,rem w t i * (l i-1) :=
    sum_nonneg fun _ hi =>
      mul_nonneg (m.wk.nn _ hi) (sub_nonneg.mpr (m.survey.len _ (m.survey.sub (tail_sub _ _ hi))))
  linarith only [n,m.length]
end Plan
open Strong Sample
structure Rates where
  S : ℝ := 0
  B : ℝ := 0
  Q : ℝ := 0
  O : ℝ := 0
  L : ℝ := 0
  H : ℝ := 0
  Y : ℝ := 0
  V : ℝ := 0
def Rates.Good (a : Rates) := 0 ≤ a.S ∧ 0 ≤ a.B ∧ 0 ≤ a.Q ∧ 0 ≤ a.O ∧ 0 ≤ a.L ∧
    0 ≤ a.H ∧ 0 ≤ a.Y ∧ 0 ≤ a.V
end Infer
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Sharp
open Arcs
def Gap (X : Finset V) (l : V → ℝ) := ∀ i ∈ X, l i = 1 ∨ 2 ≤ l i
namespace Gap
lemma mono (g : Gap X l) (s : Y ⊆ X) : Gap Y l := fun i hi => g i (s hi)
lemma lower (g : Gap X l) (i : V) (hi : i ∈ X) : 1 ≤ l i := by rcases g i hi with h|h <;> linarith
lemma update (g : Gap X l) (h : D.Ready G Y) (s : Y ⊆ X) :
    Gap ((X\Y).disjSum D.E) (D.newL l) := by
  rintro (i|i) hi
  · exact g i (mem_sdiff.mp (inl_mem_disjSum.mp hi)).1
  have a := inr_mem_disjSum.mp hi
  right
  change 2 ≤ l (D.fst i)+l (D.snd i)
  linarith only [g.lower _ (s (h.left _ a)),g.lower _ (s (h.right _ a))]
end Gap
variable {T m d M S u b c : ℝ}
def den (δ T : ℝ) := (1-δ)^2+δ*T
def due (δ T : ℝ) := T*(2-3*δ+T)
def cut (δ T : ℝ) := δ*(1-δ+T)
lemma cutoff (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) :
    0 < den δ T ∧ 0 ≤ cut δ T ∧ cut δ T ≤ den δ T := by
  have h : 0 < 1-δ := by linarith
  unfold den cut
  refine ⟨by positivity,by positivity,?_⟩
  linarith only [mul_nonneg h.le (by linarith only [ud] : 0 ≤ 1-2*δ)]
lemma identity (δ T m M b c : ℝ) (hb : b = den δ T) (hc : c = cut δ T) :
    let X := b*(m-1)-δ*due δ T
    (b*m-c*M)^2 - (1-δ)*(b^2*m-(2*b*c-c^2)*M) -
      δ*(b*(m+T)-c*(M+T))^2 =
      (1-δ)*((X+c*(T-M))^2+b*X+c^2*(T-M)) := by
  intro X
  simp only [X,hb,hc,den,due,cut]
  ring
lemma scalar (pd : 0 ≤ δ) (ud : δ ≤ 1/2) (nt : 0 ≤ T) (u : M ≤ T)
    (hb : b = den δ T) (hc : c = cut δ T)
    (test : (b*m-c*M)^2 ≤ (1-δ)*(b^2*m-(2*b*c-c^2)*M)+δ*(b*(m+T)-c*(M+T))^2) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have p : 0 < 1-δ := by linarith
  have a := (cutoff pd ud nt).1
  have i := identity δ T m M b c hb hc
  dsimp only at i
  by_contra! h
  rw [← hb] at a h
  have v := mul_pos p (add_pos_of_pos_of_nonneg (add_pos_of_nonneg_of_pos
    (sq_nonneg (b*(m-1)-δ*due δ T + c*(T-M))) (mul_pos a (sub_pos.mpr h)))
      (mul_nonneg (sq_nonneg c) (sub_nonneg.mpr u)))
  linarith only [v,i,test]
def long (l : V → ℝ) (i : V) : ℝ := if l i = 1 then 0 else 1
def tweak (w l : V → ℝ) (b c : ℝ) (i : V) := w i * (b-c*long l i)
lemma estimate (p : Pal G X w l δ) (pw : Positive X w) (g : Gap X l)
    (cl : Full G X) (pd : 0 ≤ δ) (ud : δ ≤ 1/2)
    (mass : ∑ i ∈ X,w i = m) (len : lengthCost X w l = T) :
    den δ T * (m-1) ≤ δ * due δ T := by
  have nt : 0 ≤ T := len ▸ len_nonneg pw.nn g.lower
  let M := ∑ i ∈ X,w i * long l i
  have u : M ≤ T := by
    rw [← len]
    refine sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ (pw.nn _ hi)
    rcases g i hi with e|e
    · simp [long,e]
    unfold long; split <;> linarith only [e]
  let b := den δ T
  let c := cut δ T
  obtain ⟨ab,nc,cb⟩ := cutoff pd ud nt
  have n : Nonneg X (tweak w l b c) := by
    intro i hi
    apply mul_nonneg (pw.nn _ hi)
    unfold long b c
    split <;> linarith only [cb,ab]
  have cost : normCost X w (tweak w l b c) = b^2*m-(2*b*c-c^2)*M := by
    unfold normCost M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have e := pw i hi
    unfold tweak long
    split <;> field_simp <;> ring
  have sum : ∑ i ∈ X, tweak w l b c i = b*m-c*M := by
    unfold M
    rw [← mass,mul_sum,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by unfold tweak; ring
  have t : ∑ i ∈ X,l i*tweak w l b c i = b*(m+T)-c*(M+T) := by
    unfold M
    rw [← mass,← len,lengthCost,← sum_add_distrib,← sum_add_distrib,mul_sum,mul_sum,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    unfold tweak long
    split
    · rw [‹l i=1›]; ring
    ring
  have q := p _ n
  rw [sq_full cl,sum,cost,t] at q
  exact scalar pd ud nt u rfl rfl q
lemma line (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (nt : 0 ≤ T) :
    due δ T ≤ den δ T * ((2+1.04*δ+T)*T) := by
  have h : (2-3*δ+T) ≤ den δ T * (2+1.04*δ+T) := by
    unfold den
    linarith only [mul_le_mul_of_nonneg_left ud pd,pow_nonneg pd 3,
      mul_nonneg pd (sq_nonneg T),mul_nonneg (sq_nonneg δ) nt,pd]
  rw [← mul_assoc]
  exact (mul_le_mul_of_nonneg_right h nt).trans_eq (by ring) |>.trans' (by unfold due; exact le_of_eq (by ring))
lemma last (s : System G X w l δ 1) (g : Gap X l)
    (pd : 0 ≤ δ) (ud : δ ≤ 0.06) (len : lengthCost X w l = T) :
    (∑ i ∈ X,w i) ≤ 1+δ*((2+1.04*δ+T)*T) := by
  have nt : 0 ≤ T := len ▸ len_nonneg s.pos.nn s.len
  have a := estimate s.pal s.pos g s.clique pd (by linarith) rfl len
  apply le_of_mul_le_mul_left _ (cutoff pd (by linarith : δ ≤ 1/2) nt).1
  linarith only [a,mul_le_mul_of_nonneg_left (line pd ud nt) pd]
end Sharp
end
end Packet617
end Bounty
namespace Bounty
namespace Bits
open Finset
open scoped Classical
def word (B n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, B^i * f i
lemma word_succ (B n : ℕ) (f : ℕ → ℕ) :
    word B (n+1) f = f 0 + B * word B n (fun i => f (i+1)) := by
  unfold word
  rw [sum_range_succ', Nat.pow_zero, one_mul, add_comm, mul_sum]
  simp_rw [pow_succ', mul_assoc]
lemma digit {B n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < B) (hi : i < n) :
    word B n f / B^i % B = f i := by
  induction i generalizing n f with
  | zero =>
    cases n with
    | zero => omega
    | succ n =>
      rw [Nat.pow_zero, Nat.div_one, word_succ, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hf 0 (by omega))]
  | succ i ih =>
    cases n with
    | zero => omega
    | succ n =>
      have h := hf 0 (by omega)
      rw [Nat.pow_succ', ← Nat.div_div_eq_div_mul, word_succ,
        Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt h, zero_add]
      exact ih (f := fun j => f (j+1)) (fun j hj => hf _ (by omega)) (by omega)
def base (b : ℕ) : ℕ := 1 <<< (b+1)
def mid (b : ℕ) : ℕ := 1 <<< b
lemma mid_pos (b : ℕ) : 0 < mid b := by
  unfold mid
  rw [Nat.shiftLeft_eq]
  positivity
lemma base_eq (b : ℕ) : base b = 2 * mid b := by
  simp [base, mid, Nat.shiftLeft_eq, pow_succ']
lemma limb {b n i : ℕ} {f : ℕ → ℕ} (hf : ∀ j < n, f j < base b) (hi : i < n) :
    (word (base b) n f).testBit ((b+1)*i+b) = true ↔ mid b ≤ f i := by
  have h := digit hf hi
  have he : 2 ^ ((b+1)*i+b) = base b ^ i * mid b := by
    simp [base, mid, Nat.shiftLeft_eq, Nat.pow_add, pow_mul]
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, he,
    ← Nat.div_div_eq_div_mul, ← Nat.mod_mul_left_div_self, ← base_eq, h]
  have hh := hf i hi
  rw [base_eq] at hh
  constructor
  · intro hx
    by_contra! hn
    rw [Nat.div_eq_of_lt hn] at hx
    omega
  · intro hx
    apply Nat.div_eq_of_lt_le <;> omega
def mask (b n : ℕ) : ℕ :=
  mid b * (((1 <<< ((b+1)*n)) - 1) / (base b - 1))
lemma mask_eq (b n : ℕ) : mask b n = word (base b) n (fun _ => mid b) := by
  have h : 2 ≤ base b := by rw [base_eq]; have := mid_pos b; omega
  have he : 1 <<< ((b+1)*n) = base b ^ n := by
    simp [base, Nat.shiftLeft_eq, pow_mul]
  unfold mask word
  rw [he, ← Nat.geomSum_eq h, ← sum_mul, mul_comm]
def compareWords (b n p q : ℕ) : Bool :=
  let m := mask b n
  (m &&& (p + m - q)) == m
theorem compareWords_sound {b n : ℕ} {f g : ℕ → ℕ}
    (hf : ∀ j < n, f j < mid b) (hg : ∀ j < n, g j < mid b)
    (hc : compareWords b n (word (base b) n f) (word (base b) n g) = true) :
    ∀ j < n, g j ≤ f j := by
  let M := fun _ : ℕ => mid b
  let t := fun j => f j + mid b - g j
  have hm : ∀ j < n, M j < base b := by
    intro j _
    have := mid_pos b
    rw [base_eq]
    unfold M
    omega
  have ht : ∀ j < n, t j < base b := by
    intro j hj
    have := hf j hj
    rw [base_eq]
    unfold t
    omega
  have he : word (base b) n f + word (base b) n M - word (base b) n g =
      word (base b) n t := by
    apply Nat.sub_eq_of_eq_add
    unfold word
    rw [← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro j hj
    rw [← mul_add, ← mul_add]
    have := hg j (mem_range.mp hj)
    unfold M t
    congr 1
    omega
  simp only [compareWords, beq_iff_eq, mask_eq] at hc
  rw [he] at hc
  intro j hj
  have h := congrArg (fun x : ℕ => x.testBit ((b+1)*j+b)) hc
  have hh := (limb hm hj).2 le_rfl
  rw [Nat.testBit_and, hh, Bool.true_and] at h
  have hx := (limb ht hj).1 h
  have := mid_pos b
  unfold t at hx
  omega
variable {ι : Type} [Fintype ι]
def code (s e : ι → ℕ) := ∑ j, s j * e j
def mono (x : ι → ℝ) (d e : ι → ℕ) :=
  ∏ j, x j ^ e j * (1 - x j) ^ (d j - e j)
lemma code_add (s a b : ι → ℕ) : code s (a+b) = code s a + code s b := by
  simp [code, mul_add, sum_add_distrib]
lemma mono_add (x : ι → ℝ) {d e f g : ι → ℕ} (h : e ≤ d) (h' : g ≤ f) :
    mono x (d+f) (e+g) = mono x d e * mono x f g := by
  unfold mono
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro j _
  have hj : (d+f) j - (e+g) j = (d j-e j)+(f j-g j) := by
    have h₁ : e j ≤ d j := h j
    have h₂ : g j ≤ f j := h' j
    simp only [Pi.add_apply]
    omega
  rw [hj, Pi.add_apply, pow_add, pow_add]
  ring
abbrev Pair := ℕ × ℕ
def Rep (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pair) (y : ℝ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (m : I → ℕ) (e : I → ι → ℕ), (∀ i, e i ≤ d) ∧
    (∑ i, m i) = p.1 ∧ (∑ i, base b ^ code s (e i) * m i) = p.2 ∧
    (∑ i, (m i : ℝ) * mono x d (e i)) = y
namespace Rep
variable {x : ι → ℝ} {s d f : ι → ℕ} {b : ℕ} {p q : Pair} {y z : ℝ}
theorem term {e : ι → ℕ} (he : e ≤ d) (t : ℕ) :
    Rep x s b d (t, base b ^ code s e * t) ((t : ℝ) * mono x d e) := by
  refine ⟨Unit, inferInstance, fun _ => t, fun _ => e, fun _ => he, ?_, ?_, ?_⟩ <;> simp
theorem zero (d : ι → ℕ) : Rep x s b d 0 0 := by
  change Rep x s b d (0,0) 0
  simpa using term (x:=x) (s:=s) (b:=b) (le_refl d) 0
theorem add (h : Rep x s b d p y) (h' : Rep x s b d q z) :
    Rep x s b d (p+q) (y+z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I ⊕ J, inferInstance, Sum.elim a c, Sum.elim e g, ?_, ?_, ?_, ?_⟩
  · rintro (i|j)
    · exact he i
    · exact hg j
  · simp [Fintype.sum_sum_type, ha, hc]
  · simp [Fintype.sum_sum_type, hp, hq]
  · simp [Fintype.sum_sum_type, hy, hz]
theorem mul (h : Rep x s b d p y) (h' : Rep x s b f q z) :
    Rep x s b (d+f) (p*q) (y*z) := by
  obtain ⟨I, hi, a, e, he, ha, hp, hy⟩ := h
  obtain ⟨J, hj, c, g, hg, hc, hq, hz⟩ := h'
  refine ⟨I × J, inferInstance, fun ij => a ij.1 * c ij.2,
    fun ij => e ij.1 + g ij.2, fun ij => add_le_add (he _) (hg _), ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Prod.fst_mul, ← ha, ← hc, sum_mul_sum]
  · rw [Fintype.sum_prod_type, Prod.snd_mul, ← hp, ← hq, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [code_add, pow_add]
    ring
  · rw [Fintype.sum_prod_type, ← hy, ← hz, sum_mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [mono_add x (he i) (hg j), Nat.cast_mul]
    ring
end Rep
structure Grid (s d : ι → ℕ) (n : ℕ) : Prop where
  fits : ∀ {e}, e ≤ d → code s e < n
  inj : ∀ {e f}, e ≤ d → f ≤ d → code s e = code s f → e = f
lemma Grid.empty (s d : Fin 0 → ℕ) : Grid s d 1 := by
  constructor
  · intros
    simp [code]
  · intros
    ext i
    exact Fin.elim0 i
lemma Grid.next {m n : ℕ} {s d : Fin (m+1) → ℕ}
    (h0 : s 0 = n) (h : Grid (fun j : Fin m => s j.succ) (fun j => d j.succ) n) :
    Grid s d (n * (d 0 + 1)) := by
  let t := fun j : Fin m => s j.succ
  let cut := fun (e : Fin (m+1) → ℕ) (j : Fin m) => e j.succ
  have he : ∀ e, code s e = n * e 0 + code t (cut e) := by
    intro e
    unfold code
    rw [Fin.sum_univ_succ, h0]
  have ht : ∀ e, e ≤ d → code t (cut e) < n :=
    fun e h' => h.fits (e := cut e) (fun i => h' i.succ)
  constructor
  · intro e h'
    rw [he]
    calc
      _ < n * e 0 + n := Nat.add_lt_add_left (ht e h') _
      _ = n * (e 0 + 1) := by ring
      _ ≤ _ := Nat.mul_le_mul_left n (Nat.add_le_add_right (h' 0) _)
  · intro e f he' hf' hcode
    rw [he, he] at hcode
    have hn : n > 0 := Nat.zero_lt_of_lt (ht e he')
    have heq : code t (cut e) = code t (cut f) := by
      have hp := congrArg (fun z => z % n) hcode
      rw [add_comm, add_comm (n * f 0), Nat.add_mul_mod_self_left,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (ht e he'), Nat.mod_eq_of_lt (ht f hf')] at hp
      exact hp
    have hcut : cut e = cut f :=
      h.inj (fun j => he' j.succ) (fun j => hf' j.succ) heq
    rw [heq] at hcode
    funext i
    cases i using Fin.cases with
    | zero => exact Nat.mul_left_cancel hn (Nat.add_right_cancel hcode)
    | succ j => exact congrFun hcut j
def UnitBox (x : ι → ℝ) := ∀ j, 0 ≤ x j ∧ x j ≤ 1
lemma Grid.lookup {s d : ι → ℕ} {n : ℕ} {x : ι → ℝ} (h : Grid s d n)
    (hx : UnitBox x) :
    ∃ f : ℕ → ℝ, (∀ i, 0 ≤ f i) ∧ ∀ e, e ≤ d → f (code s e) = mono x d e := by
  classical
  let hits := fun i => ∃ e, e ≤ d ∧ code s e = i
  refine ⟨fun i => if ha : hits i then mono x d ha.choose else 0, ?_, ?_⟩
  · intro i
    dsimp only
    split
    · apply prod_nonneg
      intro j _
      exact mul_nonneg (pow_nonneg (hx j).1 _) (pow_nonneg (sub_nonneg.mpr (hx j).2) _)
    · exact le_rfl
  · intro e he
    have ha : hits (code s e) := ⟨e, he, rfl⟩
    dsimp only
    rw [dif_pos ha, h.inj ha.choose_spec.1 he ha.choose_spec.2]
lemma Rep.read {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p : Pair} {y : ℝ}
    {f : ℕ → ℝ} (h : Rep x s b d p y) (hg : Grid s d n)
    (hf : ∀ e, e ≤ d → f (code s e) = mono x d e) :
    ∃ a : ℕ → ℕ, (∀ i, a i ≤ p.1) ∧ word (base b) n a = p.2 ∧
      (∑ j ∈ range n, (a j : ℝ) * f j) = y := by
  obtain ⟨I, hi, m, e, he, hm, hp, hy⟩ := h
  let g := fun i => code s (e i)
  have map : ∀ i ∈ (univ : Finset I), g i ∈ range n :=
    fun i _ => mem_range.mpr (hg.fits (he i))
  refine ⟨fun j => ∑ i with g i = j, m i, ?_, ?_, ?_⟩
  · intro i
    rw [← hm]
    exact sum_le_sum_of_subset (filter_subset _ _)
  · rw [← hp, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
  · rw [← hy, ← sum_fiberwise_of_maps_to map]
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_sum, sum_mul]
    apply sum_congr rfl
    intro i hi'
    rw [← (mem_filter.mp hi').2]
    exact congrArg (fun t => (m i : ℝ) * t) (hf _ (he i))
def check (b n : ℕ) (p q : Pair) : Bool :=
  decide (p.1 < mid b) && decide (q.1 < mid b) && compareWords b n p.2 q.2
theorem Rep.sound {s d : ι → ℕ} {b n : ℕ} {x : ι → ℝ} {p q : Pair} {y z : ℝ}
    (h : Rep x s b d p y) (h' : Rep x s b d q z) (hg : Grid s d n)
    (hx : UnitBox x) (hc : check b n p q = true) : z ≤ y := by
  obtain ⟨f, hf, he⟩ := hg.lookup hx
  obtain ⟨a, ha, hp, hy⟩ := h.read hg he
  obtain ⟨c, hc', hq, hz⟩ := h'.read hg he
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, ← hp, ← hq] at hc
  have hj := compareWords_sound (fun i _ => (ha i).trans_lt hc.1.1)
    (fun i _ => (hc' i).trans_lt hc.1.2) hc.2
  rw [← hz, ← hy]
  exact sum_le_sum (fun j hj' => mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr (hj j (mem_range.mp hj'))) (hf j))
structure Pack where
  pos : Pair
  neg : Pair
def Pack.plus (p q : Pack) : Pack := ⟨p.pos + q.pos, p.neg + q.neg⟩
def Pack.minus (p q : Pack) : Pack := ⟨p.pos + q.neg, p.neg + q.pos⟩
def Pack.times (p q : Pack) : Pack :=
  ⟨p.pos * q.pos + p.neg * q.neg, p.pos * q.neg + p.neg * q.pos⟩
def Pack.pass (b n : ℕ) (p : Pack) : Bool := check b n p.pos p.neg
def Pack.const (m : ℕ) : Pack := ⟨(m,m),0⟩
def Pack.aff (b u L H : ℕ) : Pack :=
  ⟨(L+H, L + (H <<< ((b+1)*u))),0⟩
def Valid (x : ι → ℝ) (s : ι → ℕ) (b : ℕ) (d : ι → ℕ) (p : Pack) (w : ℝ) : Prop :=
  ∃ y z, Rep x s b d p.pos y ∧ Rep x s b d p.neg z ∧ y-z=w
namespace Valid
variable {x : ι → ℝ} {s d e : ι → ℕ} {b n : ℕ} {p q : Pack} {y z : ℝ}
theorem plus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.plus q) (y+z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add hw, hv.add ht, by ring⟩
theorem minus (h : Valid x s b d p y) (h' : Valid x s b d q z) :
    Valid x s b d (p.minus q) (y-z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, hu.add ht, hv.add hw, by ring⟩
theorem times (h : Valid x s b d p y) (h' : Valid x s b e q z) :
    Valid x s b (d+e) (p.times q) (y*z) := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  obtain ⟨w,t,hw,ht,rfl⟩ := h'
  exact ⟨_,_, (hu.mul hw).add (hv.mul ht), (hu.mul ht).add (hv.mul hw), by ring⟩
theorem sound (h : Valid x s b d p y) (hg : Grid s d n)
    (hx : UnitBox x) (hc : Pack.pass b n p = true) : 0 ≤ y := by
  obtain ⟨u,v,hu,hv,rfl⟩ := h
  exact sub_nonneg.mpr (hu.sound hv hg hx hc)
theorem const (m : ℕ) : Valid x s b 0 (Pack.const m) m := by
  refine ⟨m, 0, ?_, Rep.zero _, by simp⟩
  change Rep x s b 0 (m,m) _
  simpa [code, mono] using
    Rep.term (x:=x) (s:=s) (b:=b) (le_refl (0 : ι → ℕ)) m
end Valid
def unit [DecidableEq ι] (i : ι) : ι → ℕ := fun j => if i = j then 1 else 0
lemma Valid.aff [DecidableEq ι] {x : ι → ℝ} {s : ι → ℕ} {b : ℕ} (i : ι) (L H : ℕ) :
    Valid x s b (unit i) (Pack.aff b (s i) L H)
      ((L : ℝ)*(1-x i)+(H : ℝ)*x i) := by
  have ha := Rep.term (x:=x) (s:=s) (b:=b) (e:=0) (d:=unit i)
    (fun _ => Nat.zero_le _) L
  have hb := Rep.term (x:=x) (s:=s) (b:=b) (le_refl (unit i)) H
  have hl : mono x (unit i) 0 = 1-x i := by
    simp [mono, unit]
  have hh : mono x (unit i) (unit i) = x i := by
    simp [mono, unit]
  have hs : code s (unit i) = s i := by
    simp [code, unit, mul_ite]
  have hz : code s 0 = 0 := by simp [code]
  rw [hl, hz, pow_zero, one_mul] at ha
  rw [hh, hs, show base b ^ s i * H = H <<< ((b+1) * s i) by
    rw [mul_comm, Nat.shiftLeft_eq, pow_mul]; simp [base, Nat.shiftLeft_eq]] at hb
  exact ⟨_,_, ha.add hb, Rep.zero _, by ring⟩
lemma Valid.pad [DecidableEq ι] {x : ι → ℝ} {s d : ι → ℕ} {b : ℕ} {p : Pack} {y : ℝ}
    (h : Valid x s b d p y) (i : ι) :
    Valid x s b (d+unit i) (p.times (Pack.aff b (s i) 1 1)) y := by
  simpa using h.times (Valid.aff i 1 1)
end Bits
namespace Bits
open Finset
open scoped Classical
abbrev Block (n : ℕ) := Fin n → Pair
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : Pack} {y z : ℝ} {a b m r D : ℕ}
def Cert (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : Pack) (a : ℕ) (y : ℝ) : Prop := Valid x s b d p (a*y)
theorem Cert.add (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.plus q) a (y+z) := by
  subst e
  unfold Cert at *
  rw [mul_add]
  exact h.plus h'
theorem Cert.sub (h : Cert x s b d p a y) (h' : Cert x s b e q a z) (eq : e=d) :
    Cert x s b d (p.minus q) a (y-z) := by
  subst e
  unfold Cert at *
  rw [mul_sub]
  exact h.minus h'
theorem Cert.mul (h : Cert x s b d p a y) (h' : Cert x s b e q m z) :
    Cert x s b (d+e) (p.times q) (a*m) (y*z) := by
  unfold Cert at *
  rw [Nat.cast_mul, mul_mul_mul_comm]
  exact h.times h'
theorem Cert.scale (h : Cert x s b d p a y) (m : ℕ) :
    Cert x s b d (p.times (Pack.const m)) (a*m) y := by
  unfold Cert at *
  simpa [mul_right_comm] using h.times (Valid.const m)
theorem Cert.lift (h : Cert x s b d p a y) (i : Fin n) :
    Cert x s b (d + unit i) (p.times (Pack.aff b (s i) 1 1)) a y :=
  Valid.pad h i
theorem Cert.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    Cert x s b 0 (Pack.const m) a y := by
  unfold Cert
  rw [h]
  exact Valid.const _
theorem Cert.yes (h : Cert x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : Pack.pass b m p = true) : 0 ≤ y :=
  nonneg_of_mul_nonneg_right (Valid.sound h hg hx ok) (by exact_mod_cast pa)
def Inside (D : ℕ) (B : Block n) (x : Fin n → ℝ) :=
  ∀ i, ((B i).1 : ℝ) ≤ D*x i ∧ D*x i ≤ (B i).2
lemma affine_unit {u v y : ℝ} (h : u ≤ y ∧ y ≤ v) :
    ∃ a : ℝ, (0 ≤ a ∧ a ≤ 1) ∧ u*(1-a)+v*a=y := by
  rcases (h.1.trans h.2).eq_or_lt with e|l
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by linarith⟩
  have p := sub_pos.mpr l
  refine ⟨(y-u)/(v-u),⟨div_nonneg (sub_nonneg.mpr h.1) p.le,
    (div_le_one p).mpr (by linarith)⟩,?_⟩
  field_simp
  ring
lemma Inside.build {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      Cert t s b (unit i) (Pack.aff b (s i) (B i).1 (B i).2) D (x i) := by
  choose t ht hw using fun i => affine_unit (h i)
  refine ⟨t,ht, fun i => ?_⟩
  unfold Cert
  rw [← hw i]
  exact Valid.aff _ _ _
inductive Tree (n : ℕ) where
  | leaf : ℕ → Tree n
  | fork : Fin n → ℕ → Tree n → Tree n → Tree n
namespace Tree
def lower (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then ((B j).1,m) else B j
def upper (B : Block n) (i : Fin n) (m : ℕ) : Block n :=
  fun j => if j = i then (m,(B j).2) else B j
def run (f : Block n → ℕ → Bool) : Tree n → Block n → Bool
  | .leaf r, B => f B r
  | .fork i m lo hi, B => run f lo (lower B i m) && run f hi (upper B i m)
lemma run_fork {f : Block n → ℕ → Bool} {i : Fin n} {m : ℕ} {lo hi : Tree n} {B : Block n}
    (h1 : lo.run f (lower B i m) = true) (h2 : hi.run f (upper B i m) = true) :
    (Tree.fork i m lo hi).run f B = true := by
  simp only [Tree.run, h1, h2, Bool.and_self]
theorem good {f : Block n → ℕ → Bool} {P : (Fin n → ℝ) → Prop}
    (sound : ∀ u B r, Inside D B u → f B r = true → P u)
    (t : Tree n) {B : Block n} (hx : Inside D B x) (v : t.run f B = true) : P x := by
  induction t generalizing B with
  | leaf r => exact sound x B r hx v
  | fork i m t q ht hq =>
    have h := Bool.and_eq_true_iff.mp v
    rcases le_total ((D:ℝ)*x i) m with e|e
    · refine ht ?_ h.1
      intro j
      by_cases r : j = i
      · subst j
        simpa [lower] using And.intro (hx i).1 e
      · simpa [lower,r] using hx j
    · refine hq ?_ h.2
      intro j
      by_cases r : j = i
      · subst j
        simpa [upper] using And.intro e (hx i).2
      · simpa [upper,r] using hx j
end Tree
def Proves (n D : ℕ) (test : Block n → Bool) (P : (Fin n → ℝ) → Prop) :=
  ∀ u B, Inside D B u → test B = true → P u
end Bits
namespace Bits
open Finset
open scoped Classical
structure IntWord where
  size : ℕ
  val : ℤ
def IntWord.plus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val+q.val⟩
def IntWord.minus (p q : IntWord) : IntWord := ⟨p.size+q.size,p.val-q.val⟩
def IntWord.times (p q : IntWord) : IntWord := ⟨p.size*q.size,p.val*q.val⟩
def IntWord.const (m : ℕ) : IntWord := ⟨m,m⟩
def IntWord.aff (b u L H : ℕ) : IntWord :=
  ⟨L+H,↑(L+(H <<< ((b+1)*u)))⟩
def IntWord.bump (p : IntWord) (b u : ℕ) : IntWord :=
  ⟨p.size+p.size,p.val+(p.val <<< ((b+1)*u : ℕ))⟩
def IntWord.pass (b n : ℕ) (p : IntWord) : Bool :=
  let m := mask b n
  decide (p.size < mid b) && ((m &&& (p.val + (m:ℤ)).toNat) == m)
def Pack.compress (p : Pack) : IntWord :=
  ⟨p.pos.1+p.neg.1,(p.pos.2:ℤ)-p.neg.2⟩
lemma Pack.plus_eq (p q : Pack) :
    (p.plus q).compress=p.compress.plus q.compress := by
  simp [Pack.compress,Pack.plus,IntWord.plus]
  constructor <;> ring
lemma Pack.minus_eq (p q : Pack) :
    (p.minus q).compress=p.compress.minus q.compress := by
  simp [Pack.compress,Pack.minus,IntWord.minus]
  constructor <;> ring
lemma Pack.times_eq (p q : Pack) :
    (p.times q).compress=p.compress.times q.compress := by
  simp [Pack.compress,Pack.times,IntWord.times]
  constructor <;> ring
lemma Pack.const_eq (m : ℕ) : (Pack.const m).compress=IntWord.const m := by
  simp [Pack.compress,Pack.const,IntWord.const]
lemma Pack.aff_eq (b u L H : ℕ) :
    (Pack.aff b u L H).compress=IntWord.aff b u L H := by
  simp [Pack.compress,Pack.aff,IntWord.aff]
lemma Pack.bump_eq (p : Pack) (b u : ℕ) :
    (p.times (Pack.aff b u 1 1)).compress=p.compress.bump b u := by
  rw [Pack.times_eq,Pack.aff_eq]
  simp [IntWord.times,IntWord.aff,IntWord.bump,Int.shiftLeft_eq,Nat.shiftLeft_eq]
  constructor <;> ring
lemma Pack.passed {b n : ℕ} {p : Pack} (h : IntWord.pass b n p.compress) :
    Pack.pass b n p := by
  have w : ((p.pos.2:ℤ)-p.neg.2+mask b n).toNat=p.pos.2+mask b n-p.neg.2 := by omega
  simp only [Pack.compress,IntWord.pass,Bool.and_eq_true,w] at h
  have hh : p.pos.1+p.neg.1 < mid b := of_decide_eq_true h.1
  simp only [Pack.pass,check,compareWords,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨by omega,by omega⟩,h.2⟩
variable {n : ℕ} {x : Fin n → ℝ} {s d e : Fin n → ℕ} {p q : IntWord} {y z : ℝ} {a b m r D : ℕ}
def QR (x : Fin n → ℝ) (s : Fin n → ℕ) (b : ℕ) (d : Fin n → ℕ)
    (p : IntWord) (a : ℕ) (y : ℝ) : Prop := ∃ u : Pack, Cert x s b d u a y ∧ u.compress=p
theorem QR.add (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.plus q) a (y+z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.add h' eq,u.plus_eq v⟩
theorem QR.sub (h : QR x s b d p a y) (h' : QR x s b e q a z) (eq : e=d) :
    QR x s b d (p.minus q) a (y-z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.sub h' eq,u.minus_eq v⟩
theorem QR.mul (h : QR x s b d p a y) (h' : QR x s b e q m z) :
    QR x s b (d+e) (p.times q) (a*m) (y*z) := by
  obtain ⟨u,h,rfl⟩ := h
  obtain ⟨v,h',rfl⟩ := h'
  exact ⟨_,h.mul h',u.times_eq v⟩
theorem QR.scale (h : QR x s b d p a y) (m : ℕ) :
    QR x s b d (p.times (IntWord.const m)) (a*m) y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.scale m,by rw [Pack.times_eq,Pack.const_eq]⟩
theorem QR.lift (h : QR x s b d p a y) (i : Fin n) :
    QR x s b (d + unit i) (p.bump b (s i)) a y := by
  obtain ⟨u,h,rfl⟩ := h
  exact ⟨_,h.lift i,u.bump_eq b (s i)⟩
theorem QR.atom (m a : ℕ) (y : ℝ) (h : (a:ℝ)*y = m) :
    QR x s b 0 (IntWord.const m) a y := ⟨_,Cert.atom m a y h,Pack.const_eq m⟩
theorem QR.yes (h : QR x s b d p a y) (hg : Grid s d m) (hx : UnitBox x)
    (pa : 0 < a) (ok : IntWord.pass b m p = true) : 0 ≤ y := by
  obtain ⟨u,h,rfl⟩ := h
  exact h.yes hg hx pa (Pack.passed ok)
lemma Inside.compressed {B : Block n} (h : Inside D B x) (s : Fin n → ℕ) (b : ℕ) :
    ∃ t : Fin n → ℝ, UnitBox t ∧ ∀ i,
      QR t s b (unit i) (IntWord.aff b (s i) (B i).1 (B i).2) D (x i) := by
  obtain ⟨t,ht,v⟩ := h.build s b
  exact ⟨t,ht,fun i => ⟨_,v i,Pack.aff_eq ..⟩⟩
end Bits
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Climb
open Arcs Track Soft Infer Strong
variable {z γ c d e T J H P K Q k : ℝ}
lemma rest_le (u : Cut Y t) (p : Positive Y w) :
    (∑ i ∈ Y\part Y t, w i) ≤ ∑ i ∈ tail Y t,rem w t i := by
  have j := u.rest w (fun _ => 1)
  simp only [mul_one] at j
  rw [j]
  exact le_add_of_nonneg_right (sum_nonneg fun i hi =>
    mul_nonneg (p.nn i (part_sub _ _ hi)) (sub_nonneg.mpr (u.ub i)))
lemma def_le (h : System G X w l δ a) (sub : Y ⊆ X)
    (v : D.Valid G Y w δ) : D.defect Y w l ≤ lengthCost X w l := by
  apply le_trans _ (len_mono h.pos.nn h.len sub)
  exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
    (sub_le_self _ (v.pay_nn _)) (sub_nonneg.mpr (h.len i (sub hi)))
end Climb
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Multiply
open Strong
variable {n : ℕ}
def extend (G : Web V) (n : ℕ) : Web (V × Fin n) where
  link i j := G.link i.1 j.1
  diag _ := G.diag _
  sym := G.sym
def copies (X : Finset V) (n : ℕ) := X ×ˢ (univ : Finset (Fin n))
def divide (w : V → ℝ) (n : ℕ) (j : V × Fin n) := w j.1/n
def combine (f : V × Fin n → ℝ) (i : V) := ∑ j, f (i,j)
def same (l : V → ℝ) (n : ℕ) (i : V × Fin n) := l i.1
lemma member {j : V × Fin n} : j ∈ copies X n ↔ j.1 ∈ X := by simp [copies]
lemma fold_sum (X : Finset V) (f : V × Fin n → ℝ) :
    ∑ i ∈ copies X n, f i = ∑ i ∈ X, combine f i := sum_product .. 
lemma fold_load (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) (i : V × Fin n) :
    load (extend G n) (copies X n) v i = load G X (combine v) i.1 := by
  rw [load,fold_sum,load]
  exact sum_congr rfl fun j _ => by rw [combine,combine,sum_mul]; rfl
lemma fold_sq (G : Web V) (X : Finset V) (v : V × Fin n → ℝ) :
    sq (extend G n) (copies X n) v = sq G X (combine v) := by
  rw [sq,rect_load,fold_sum,sq,rect_load]
  refine sum_congr rfl fun j _ => ?_
  simp only [combine,fold_load,sum_mul]
lemma fold_len (X : Finset V) (l : V → ℝ) (v : V × Fin n → ℝ) :
    ∑ i ∈ copies X n,same l n i * v i = ∑ i ∈ X,l i * combine v i := by
  rw [fold_sum]
  exact sum_congr rfl fun j _ => by rw [combine,combine,mul_sum]; rfl
lemma lower {v : V × Fin n → ℝ} (nn : Nonneg (copies X n) v) : Nonneg X (combine v) :=
  fun _ hi => sum_nonneg fun _ _ => nn _ (member.mpr hi)
lemma cap (h : Cap G X a) (n : ℕ) : Cap (extend G n) (copies X n) a := by
  intro I s f
  have inj : Set.InjOn Prod.fst (↑I : Set (V × Fin n)) := by
    intro i hi j hj a
    exact by_contra fun ne => f _ hi _ hj ne (show G.link i.1 j.1 by rw [a]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply h
  · intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact member.mp (s hj)
  intro i hi j hj ne
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨m,hm,rfl⟩ := mem_image.mp hj
  exact f k hk m hm fun e => ne (congrArg Prod.fst e)
variable [NeZero n]
lemma fold_divide (w : V → ℝ) (n : ℕ) [NeZero n] : combine (divide w n) = w := by
  ext i
  simp only [combine,divide,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel₀ _ (by exact_mod_cast NeZero.ne n)
omit [NeZero n] in
lemma norm_le (nw : Positive X w) (v : V × Fin n → ℝ) :
    normCost X w (combine v) ≤ normCost (copies X n) (divide w n) v := by
  rw [normCost,normCost,fold_sum]
  refine sum_le_sum fun i hi => ?_
  have p := nw i hi
  have q := sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => v (i,j))
  rw [card_univ,Fintype.card_fin] at q
  simp only [combine,divide,← sum_div]
  field_simp
  linarith only [q]
lemma system (h : System G X w l δ a) (ud : δ ≤ 1) (n : ℕ) [NeZero n] :
    System (extend G n) (copies X n) (divide w n) (same l n) δ a := by
  refine ⟨fun _ hi => div_pos (h.pos _ (member.mp hi)) (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)),
    fun _ hi => h.len _ (member.mp hi),cap h.cap n,?_⟩
  intro u nn
  rw [fold_sq,fold_len]
  exact (h.pal _ (lower nn)).trans
    (add_le_add_left (mul_le_mul_of_nonneg_left (norm_le h.pos u) (sub_nonneg.mpr ud)) _)
lemma box (h : Box G X w l δ) (n : ℕ) [NeZero n] :
    Box (extend G n) (copies X n) (divide w n) (same l n) δ := by
  intro u nn p
  rw [fold_sq,fold_len]
  apply h _ (lower nn)
  conv_rhs => rw [← fold_divide w n]
  exact fun _ hi => sum_le_sum fun _ _ => p _ (member.mpr hi)
omit [NeZero n] in
lemma gap (h : Sharp.Gap X l) (n : ℕ) : Sharp.Gap (copies X n) (same l n) :=
  fun _ hi => h _ (member.mp hi)
lemma total (X : Finset V) (w : V → ℝ) (n : ℕ) [NeZero n] :
    (∑ i ∈ copies X n, divide w n i) = ∑ i ∈ X, w i := by rw [fold_sum,fold_divide]
lemma energy_eq (G : Web V) (X : Finset V) (w : V → ℝ) (a n : ℕ) [NeZero n] :
    energy (extend G n) (copies X n) (divide w n) a = energy G X w a := by
  rw [energy,energy,total,fold_sq,fold_divide]
lemma length_eq (X : Finset V) (w l : V → ℝ) (n : ℕ) [NeZero n] :
    lengthCost (copies X n) (divide w n) (same l n) = lengthCost X w l := by
  rw [lengthCost,lengthCost,fold_sum]
  refine sum_congr rfl fun i _ => ?_
  change (∑ j : Fin n,divide w n (i,j)*(l i-1)) = _
  rw [← sum_mul]
  exact congrArg (·*(l i-1)) (congrFun (fold_divide w n) i)
omit [NeZero n] in
lemma row_eq (G : Web V) (X : Finset V) (x : V × Fin n) :
    row (extend G n) (copies X n) x = copies (row G X x.1) n := by
  ext j
  simp only [row,mem_filter,member]
  rfl
def ramp (n : ℕ) (t : V → ℝ) (i : V × Fin n) :=
  min 1 (max 0 ((n:ℝ)*t i.1-i.2.val))
omit [NeZero n] in
lemma ramp_cont (V : Type) (n : ℕ) : Continuous (ramp (V:=V) n) := by
  unfold ramp
  fun_prop
omit [NeZero n] in
lemma ramp_low (n : ℕ) (t : V → ℝ) : 0 ≤ ramp n t := fun _ => le_min zero_le_one (le_max_left ..)
omit [NeZero n] in
lemma ramp_top (n : ℕ) (t : V → ℝ) : ramp n t ≤ fun _ => 1 := fun _ => min_le_left ..
omit [NeZero n] in
lemma on {i : V × Fin n} (h : 0 < ramp n t i) : 0 < (n:ℝ)*t i.1-i.2.val :=
  lt_of_not_ge fun g => by simp [ramp,max_eq_left g] at h
omit [NeZero n] in
lemma below {i : V × Fin n} (h : ramp n t i < 1) : (n:ℝ)*t i.1-i.2.val < 1 := by
  by_contra! g
  exact (not_lt.mpr (le_min le_rfl (le_max_of_le_right g))) h
omit [NeZero n] in
lemma thin_row (n : ℕ) (t : V → ℝ) (i : V) :
    ∑ j : Fin n,ramp n t (i,j)*(1-ramp n t (i,j)) ≤ 1 := by
  let p := fun j => 0 < ramp n t (i,j) ∧ ramp n t (i,j) < 1
  have eq (j) (e : ¬p j) : ramp n t (i,j)*(1-ramp n t (i,j)) = 0 := by
    rcases eq_or_lt_of_le (ramp_low n t (i,j)) with a|a
    · simp [← a]
    have u := le_of_not_gt fun h => e ⟨a,h⟩
    rw [le_antisymm (ramp_top n t (i,j)) u]
    norm_num
  by_cases u : ∃ j, p j
  · obtain ⟨j,hj⟩ := u
    rw [sum_eq_single_of_mem j (mem_univ _)]
    · exact (mul_le_of_le_one_right hj.1.le (sub_le_self _ hj.1.le)).trans hj.2.le
    intro k _ ne
    apply eq
    intro e
    have v := on hj.1
    have u := on e.1
    have x := below hj.2
    have y := below e.2
    simp only at u v x y
    rcases lt_or_gt_of_ne ne with b|b
    · have a : (k.val:ℝ)+1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt b
      linarith only [a,v,y]
    have a : (j.val:ℝ)+1 ≤ k.val := by exact_mod_cast Nat.succ_le_of_lt b
    linarith only [a,u,x]
  rw [sum_eq_zero (fun j _ => eq j (fun g => u ⟨j,g⟩))]
  exact zero_le_one
open Game617 Soft
lemma low_variance (pw : Nonneg Y w) (n : ℕ) [NeZero n] (t : V → ℝ) :
    variance (copies Y n) (divide w n) (ramp n t) ≤ (∑ i ∈ Y,w i)/n := by
  unfold variance Projected.spread
  refine le_trans (sum_le_sum_of_subset_of_nonneg (part_sub ..) ?_) ?_
  · intro i hi _
    exact mul_nonneg (mul_nonneg (div_nonneg (pw _ (member.mp hi)) (Nat.cast_nonneg n))
      (ramp_low n t i)) (sub_nonneg.mpr (ramp_top n t i))
  rw [copies,sum_product,sum_div]
  refine sum_le_sum fun i hi => ?_
  simp only [divide,mul_assoc,← mul_sum]
  exact mul_le_of_le_one_right (div_nonneg (pw _ ‹_›) (Nat.cast_nonneg n)) (thin_row n t _)
variable [Fintype V]
abbrev Copies (V : Type) (n : ℕ) := V × Fin n
abbrev Dual (V : Type) (n : ℕ) := (Copies V n → ℝ) × Moment (Copies V n)
def direct (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t : V → ℝ) (i : V) :=
  univ.sup' univ_nonempty fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)
def choice (S : Tester (Copies V n)) (r : Copies V n → ℝ) (θ : ℝ)
    (p : Dual V n) (t z : V → ℝ) :=
  ∑ i, direct S r θ p t i * z i
def Uniform (E : Finset (Copies V n × Copies V n)) (r : Copies V n → ℝ) :=
  ∀ (i : V) (j k : Fin n), r (i,j) = r (i,k) ∧
    (∀ a, ((i,j),a) ∈ E → ((i,k),a) ∈ E) ∧
    (∀ a, (a,(i,j)) ∈ E → (a,(i,k)) ∈ E)
lemma choose (S : Tester (Copies V n)) (E : Finset (Copies V n × Copies V n))
    (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t : V → ℝ)
    (un : Uniform E r) (ht : t ∈ Set.Icc 0 (fun _ => 1))
    (best : ∀ z ∈ Set.Icc 0 (fun _ => 1), choice S r θ p t z ≤ choice S r θ p t t) :
    S.Chooses E r θ p.1 (ramp n t) p.2 := by
  rintro ⟨i,j⟩
  have a := box_best univ (direct S r θ p t) t ht best (mem_univ i)
  constructor
  · intro b
    have q := on b
    change 0 < (n:ℝ)*t i-j.val at q
    have f : 0 < t i := pos_of_mul_pos_right (by linarith only [q,Nat.cast_nonneg (α:=ℝ) j.val]
      : 0 < (n:ℝ)*t i) (Nat.cast_nonneg _)
    have k := nonneg_of_mul_nonneg_left a.2 f
    unfold direct at k
    obtain ⟨u,_,eq⟩ := exists_mem_eq_sup' univ_nonempty
      (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j))
    rw [eq] at k
    exact ⟨(i,u),(un i j u).1,(un i j u).2.1,(un i j u).2.2,sub_nonneg.mp k⟩
  intro b
  have q := below b
  change (n:ℝ)*t i-j.val < 1 at q
  have u : t i < 1 := by
    by_contra! e
    have m : (j.val:ℝ)+1 ≤ n := by exact_mod_cast j.isLt
    linarith only [m,q,mul_le_mul_of_nonneg_left e (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have f : direct S r θ p t i ≤ 0 := by
    by_contra! y
    linarith only [a.1,mul_pos y (sub_pos.mpr u)]
  have m := (le_sup' (fun j : Fin n => S.coeff r θ p (ramp n t) (i,j)) (mem_univ j)).trans f
  exact sub_nonpos.mp m
variable (S : Tester (Copies V n)) {R : (Copies V n → ℝ) → Copies V n → ℝ}
open Game617.Tester
lemma choice_cont (hr : Continuous R) (θ : ℝ) :
    Continuous (fun p : Dual V n × (V → ℝ) × (V → ℝ) =>
      choice S (R (ramp n p.2.1)) θ p.1 p.2.1 p.2.2) := by
  let D := Dual V n × (V → ℝ) × (V → ℝ)
  let f : D → Copies V n → ℝ := fun p => ramp n p.2.1
  have ct : Continuous f := (ramp_cont _ _).comp (continuous_fst.comp continuous_snd)
  have h (i : V) (j : Fin n) :
      Continuous (fun p : D => S.coeff (R (f p)) θ p.1 (f p) (i,j)) := by
    have e : Continuous (fun p : D => S.diag (f p) (i,j) p.1.2) :=
      (S.cdiag (i,j)).comp (ct.prodMk (continuous_snd.comp continuous_fst))
    have a : Continuous (fun p : D => R (f p) (i,j)) :=
      (continuous_apply (i,j)).comp (hr.comp ct)
    have b : Continuous (fun p : D => p.1.1 (i,j)) :=
      (continuous_apply (i,j)).comp (continuous_fst.comp continuous_fst)
    exact continuous_const.sub (((continuous_const.mul e).add a).add b)
  have k (i : V) :
      Continuous (fun p : D => direct S (R (f p)) θ p.1 p.2.1 i) :=
    Continuous.finset_sup'_apply (f:=fun (j : Fin n) (p : D) =>
      S.coeff (R (f p)) θ p.1 (f p) (i,j)) univ_nonempty (fun j _ => h i j)
  exact continuous_finsetSum _ fun i _ =>
    (k i).mul ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
lemma choice_combo (r : Copies V n → ℝ) (θ : ℝ) (p : Dual V n) (t x y : V → ℝ)
    (a b : ℝ) :
    choice S r θ p t (a • x+b • y) = a*choice S r θ p t x+b*choice S r θ p t y := by
  unfold choice
  simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring
theorem equilibrium (E : Finset (Copies V n × Copies V n)) {w : Copies V n → ℝ}
    (pw : ∀ i, 0 < w i) (hr : Continuous R) (nr : ∀ t i, 0 ≤ R t i)
    (un : ∀ t, Uniform E (R t)) (θ : ℝ) :
    ∃ u c t Q, S.Equil E w (R (ramp n t)) θ u c (ramp n t) Q := by
  have pc := (ceiling_pos pw).le
  have ct := ramp_cont V n
  obtain ⟨u,h,⟨c,Q⟩,⟨a,b⟩,t,l,u1,d1,t1⟩ := saddle_point
    (Set.Icc 0 (fun _ : Copies V n × Copies V n => ceiling w))
    (fees w (ceiling w) ×ˢ domain w (ceiling w))
    (Set.Icc 0 (fun _ : V => (1:ℝ))) (convex_Icc ..)
    ((fees_convex ..).prod (domain_convex ..)) (convex_Icc ..)
    isCompact_Icc ((fees_compact pw _).prod (domain_compact pw _)) isCompact_Icc
    ⟨0,le_rfl,fun _ => pc⟩ ⟨(0,0),fees_zero w pc,domain_zero w pc⟩
    ⟨0,le_rfl,fun _ => zero_le_one⟩
    (fun u p t => S.payoff E w (R (ramp n t)) u p (ramp n t))
    (fun p t => choice S (R (ramp n t)) θ p t)
    ((S.payoff_adaptive E w hr).comp (by fun_prop : Continuous
      (fun p : ((Copies V n × Copies V n) → ℝ) × Dual V n × (V → ℝ) =>
        (p.1,p.2.1,ramp n p.2.2)))) (choice_cont S hr θ)
    (fun u v p t => S.payoff_left E w (R (ramp n t)) u v p (ramp n t))
    (fun u p q t => S.payoff_right E w (R (ramp n t)) u p q (ramp n t))
    (fun p t x y a b _ => choice_combo S (R (ramp n t)) θ p t x y a b)
  exact ⟨u,c,t,Q,pw,nr _,h,a,b,⟨ramp_low n t,ramp_top n t⟩,u1,
    fun d hd R hR => d1 (d,R) ⟨hd,hR⟩,choose S _ _ _ _ _ (un _) l t1⟩
open Desk Savings Track
omit [NeZero n] [Fintype V] in
lemma uniform {L : Copies V n → ℝ} (f : ∀ i j k, L (i,j) = L (i,k)) :
    Uniform (market (extend G n) (copies Y n)) (stocked (copies Y n) L) := by
  intro i j k
  refine ⟨?_,?_,?_⟩
  · simp only [stocked,member,f i j k]
  · intro a h
    rw [Desk.mem] at h ⊢
    exact ⟨member.mpr ((member (j:=(i,j))).mp h.1),h.2⟩
  intro a h
  rw [Desk.mem] at h ⊢
  exact ⟨h.1,member.mpr ((member (j:=(i,j))).mp h.2.1),h.2.2⟩
omit [NeZero n] [Fintype V] in
lemma uniform_price (w l : V → ℝ) (z γ ν β : ℝ) (t : Copies V n → ℝ) (i : V) (j k : Fin n) :
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,j) =
    Track.price (extend G n) (copies X n) (copies Y n) (divide w n) (same l n) z γ ν β t (i,k) := by
  unfold Track.price same Arcs.surplus deep Track.front
  rw [fold_load,fold_load]
  rfl
theorem acquire (G : Web V) (pw : Positive Y w) (n : ℕ) [NeZero n]
    (L : (Copies V n → ℝ) → Copies V n → ℝ) (ct : Continuous L)
    (nl : ∀ t, Nonneg (copies Y n) (L t))
    (cl : ∀ t i j k, L t (i,j) = L t (i,k))
    (ud : δ < 1) (ht : θ < 1/2) :
    ∃ (t g : Copies V n → ℝ) (a : ℝ) (D : Arcs (Copies V n) (Copies V n × Copies V n)),
      Chart (extend G n) (copies Y n) (divide w n) (L t) t g δ θ a D ∧
      SpreadBound D (copies Y n) (part (copies Y n) t) (divide w n) δ ∧
      variance (copies Y n) (divide w n) t ≤ (∑ i ∈ Y,w i)/n := by
  have pn : (0:ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  let U := copies Y n
  let W := divide w n
  let R := extend G n
  have pos : Positive U W := fun i hi => div_pos (pw _ (member.mp hi)) pn
  have a (i : Copies V n) : 0 < stocked U W i := by unfold stocked; split; exact pos _ ‹_›; norm_num
  have b (t : Copies V n → ℝ) (i : Copies V n) : 0 ≤ stocked U (L t) i := by
    unfold stocked; split; exact nl t _ ‹_›; norm_num
  have c : Continuous fun t => stocked U (L t) := by
    refine continuous_pi fun i => ?_
    by_cases hi : i ∈ U
    · simp only [stocked,hi,ite_true]
      fun_prop
    simp only [stocked,hi,ite_false]
    fun_prop
  have s := sub_pos.mpr ud
  obtain ⟨u,c,t,Q,h⟩ := Multiply.equilibrium (Projected.testing s (stocked U W)) (market R U)
    a c b (fun t => uniform (cl t)) θ
  let e := ramp n t
  have y : Play R U (part U e) (U.filter (fun i => e i=1)) W (L e) s θ u c e Q := ⟨h,ht,rfl,rfl⟩
  have B := record y pos
  refine ⟨_,_,_,_,B,spread_of B.pat pos ud e (fun i _ => h.cube.1 i) (fun i _ => h.cube.2 i)
    y.focus ?_,low_variance pw.nn n t⟩
  intro v
  apply le_trans _ (y.primal _ v)
  exact sub_le_sub le_rfl (div_le_div_of_nonneg_left (sq_nonneg _) s (le_max_left ..))
end Multiply
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {δ : ℝ}
namespace Fold
open Infer
variable {z γ ν β c k e T P F E J u h f r B : ℝ}
lemma discount (p : Point δ z γ ν β c k e P (γ*E+ν*J) F J u h f r)
    (nν : 0 ≤ ν) (nβ : 0 ≤ β) (nJ : 0 ≤ J) :
    Point δ z γ 0 0 c k e (P+ν*J) (γ*E) F J u h f r := by
  have a : 0 ≤ ν*h := mul_nonneg nν p.extra
  have b : 0 ≤ β*max 0 (f-z) := mul_nonneg nβ (le_max_left ..)
  refine ⟨p.zero,p.full,p.length,p.extra,p.common,by linarith only [a,b,p.cap],
    by linarith only [a,b,p.large],?_⟩
  intro J' w pj jw cw fw
  have pw := pj.trans_le jw
  have w1 : 0 ≤ 1-f/w := sub_nonneg.mpr ((div_le_one pw).mpr (p.full.trans cw))
  have j1 : J' ≤ denom w J' f := by
    unfold denom
    apply le_of_mul_le_mul_left _ pw
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right jw p.zero]
  have i : ν*J ≤ denom w J' f * (ν*J/J') := by
    rw [← mul_div_assoc,le_div_iff₀ pj]
    linarith only [mul_le_mul_of_nonneg_right j1 (mul_nonneg nν nJ)]
  rw [add_div]
  linarith only [p.test _ _ pj jw cw fw,i,mul_nonneg (mul_nonneg pj.le w1) (add_nonneg a b)]
end Fold
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Cascade
open Bits
variable {z k L R g H s m M Y q p t x o j w v n f u E P r δ γ h J c F T a : ℝ}
def cv (x : ℕ) : ℝ := x*0.00001
end Cascade
end
end Packet617
end Bounty
namespace Bounty
namespace Bits
def readTree {n : ℕ} [NeZero n] : ℕ → ℕ → Tree n
  | 0, x => .leaf (Nat.shiftRight x 4)
  | h+1, x =>
    let i := Nat.land x 15
    bif Nat.beq i 0 then .leaf (Nat.shiftRight x 4) else
      let m := Nat.land (Nat.shiftRight x 4) 0xffffff
      let k := Nat.land (Nat.shiftRight x 28) 0xffff
      let t := Nat.shiftRight x 44
      .fork (Fin.ofNat n (i-1)) m
        (readTree h (Nat.land t (Nat.sub (Nat.shiftLeft 1 k) 1)))
        (readTree h (Nat.shiftRight t k))
end Bits
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Mast
open Arcs
variable {z d T : ℝ}
lemma excess (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) (z : ℝ) :
    (∑ i ∈ X,w i*surplus G X w z i) + (∑ i ∈ X,w i)*z =
      energy G X w a+((∑ i ∈ X,w i)-(a:ℝ)) := by
  have e : (∑ i ∈ X,w i*surplus G X w z i) = sq G X w-(∑ i ∈ X,w i)*(1+z) := by
    unfold sq surplus
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, rect_load]
  unfold energy
  linarith only [e]
end Mast
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Shell
open Strong Strong.Sample Soft Track Infer
variable {c k z T Q b : ℝ} {h s : V → ℝ}
lemma weighted_cs (m : Positive X w) (h : V → ℝ) :
    (∑ i ∈ X,w i * h i)^2 ≤ (∑ i ∈ X,w i)*(∑ i ∈ X,w i * (h i)^2) := by
  rcases X.eq_empty_or_nonempty with e|ne
  · simp [e]
  have l := (div_le_iff₀ (sum_pos m ne)).mp (sq_sum_div_le_sum_sq_div X (weighted w h) m)
  rw [mul_comm]
  apply l.trans_eq
  congr 1
  exact sum_congr rfl fun i hi => by unfold weighted; have := m i hi; field_simp
lemma bill_sq (m : Sample G Y C w l h c k T) :
    let E := lengthCost C w l
    let a := ∑ i ∈ Y\C, weighted w h i
    let j := extra (Y\C) w l h
    (c+a+E+j)^2 ≤ c^2 + 2*(c+E)*a + (2*c+T)*E + 2*c*j +
      (k+T)*(∑ i ∈ Y\C,w i*l i*(h i)^2) := by
  intro E a j
  have pw := m.pos.mono (sdiff_subset (s:=Y) (t:=C))
  have pl : Positive (Y\C) (fun i => w i*l i) :=
    fun i hi => mul_pos (pw i hi) (by linarith only [m.len _ (mem_sdiff.mp hi).1])
  have n : 0 ≤ ∑ i ∈ Y\C,w i*l i*(h i)^2 :=
    sum_nonneg fun i hi => mul_nonneg (pl.nn i hi) (sq_nonneg _)
  have leq : (∑ i ∈ Y\C,w i*l i) = k+lengthCost (Y\C) w l := by
    rw [← m.other,lengthCost,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have m0 : E+lengthCost (Y\C) w l ≤ T := by
    rw [add_comm]
    exact (sum_sdiff m.sub).le.trans m.up
  have m1 : a+j = ∑ i ∈ Y\C,w i*l i*h i := by
    unfold a j extra
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by unfold weighted; ring
  have m2 : 2*j ≤ lengthCost (Y\C) w l + ∑ i ∈ Y\C,w i*l i*(h i)^2 := by
    unfold j lengthCost extra
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_nonneg (mul_nonneg (pw.nn i hi) (sub_nonneg.mpr (m.len _ (mem_sdiff.mp hi).1)))
      (sq_nonneg (1-h i)),mul_nonneg (pw.nn i hi) (sq_nonneg (h i))]
  have g := weighted_cs pl h
  rw [← m1,leq] at g
  have ne : 0 ≤ E := m.bounds.2.1
  linarith only [g,mul_le_mul_of_nonneg_left m2 ne,mul_le_mul_of_nonneg_right m0 (add_nonneg ne n)]
def rate (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)*c-f+u-δ*E)-(1-δ+δ*(k+T))*x-δ*(2*c+(k+T)*x)*t)
lemma square (m : Sample G Y C w l h c k T) (p : Pal G Y w l δ) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * rate δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q := by
  have t := p _ m.pn
  rw [m.weight,m.form,m.norm] at t
  have r := bill_sq m
  dsimp only at r
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*c)*extra (Y\C) w l h - δ*(k+T)*(∑ i ∈ Y\C,w i*l i*(h i)^2))
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold rate weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd]
lemma study {z E₀ ρ : ℝ} (m : Survey G X Y w l t δ c k b T)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (y : Bonus G X Y w t s c b z ρ) (len : lengthCost (part Y t) (main w t) l = E₀) :
    (∑ i ∈ tail Y t, rem w t i * rate δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (s i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+ρ*c := by
  have j := m.sample a d
  have x := square j (m.cut.copy_pal (m.pal.subset m.sub) (m.pos.mono m.sub) m.hi)
    m.lo ((m.reward y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
variable {γ ν β e E P J H F R S m : ℝ}
def cost (δ γ c k T E S m u f x : ℝ) :=
  S*rate δ c k T E f u x 0 + m*γ*u
def bound (δ γ c _k T E S m : ℝ) :=
  S*((1-δ)*c*(1-c)+δ*(2*c+T)*E) + m*γ*(T-E)
def Claim (δ z γ c k e T E P F J R S m : ℝ) :=
  0 ≤ S ∧ 0 ≤ m ∧ ∀ u h f r, Point δ z γ 0 0 c k e P (γ*E) F J u h f r →
    ∃ x, 0 ≤ x ∧ x ≤ 1 ∧
      k*(r-cost δ γ c k T E S m u f x) + bound δ γ c k T E S m ≤ R+(k-z)+P+γ*E
section
open Arcs
variable (p : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include p
lemma total {x : V → ℝ} (n : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (ns : 0 ≤ S) (nm : 0 ≤ m) :
    (∑ i ∈ tail Y t,rem w t i*cost δ γ c k T E S m (l i-1) (Track.front G Y w t i) (x i)) ≤
        bound δ γ c k T E S m := by
  have b : Bonus G X Y w t (fun _ => 0) c (1+e) z 0 := ⟨le_rfl,fun i _ => by simp⟩
  have g := study p.survey n u b p.len
  rw [zero_mul,add_zero] at g
  apply le_trans _ (add_le_add (mul_le_mul_of_nonneg_left g ns)
    (mul_le_mul_of_nonneg_left p.length (mul_nonneg nm p.nγ)))
  rw [mul_sum,mul_sum,← sum_add_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by unfold cost; rw [front_eq p.book.cut]; ring)
theorem apply_claim (pk : 0 < k)
    (c₀ : Claim δ z γ c k e T E (P+ν*J) (variance Y w t) J R S m) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x nx ux done using fun i (hi : i ∈ tail Y t) =>
    c₀.2.2 _ _ _ _ (Fold.discount (p.point hi) p.nν p.nβ p.nJ)
  let cap := bound δ γ c k T E S m
  let fee i := cost δ γ c k T E S m (l i-1) (Track.front G Y w t i) (x i)
  have pc : (∑ i ∈ tail Y t,rem w t i * fee i) ≤ cap := total p nx ux c₀.1 c₀.2.1
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-fee i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+(P+ν*J)+γ*E) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (p.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := p.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,p.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-fee i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * fee i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← p.survey.other]
      conv_rhs => rhs; lhs; rw [← p.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]
end
end Shell
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Iris
open Arcs Multiply Soft
variable {N : SimpleGraph V} {n : ℕ}
def bare (w l : V → ℝ) (i : V) := w i * max 0 (2-l i)
def Bound (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) :=
  ∀ C ⊆ X, Full G C → ∑ i ∈ C,bare w l i ≤ 1-δ
namespace Bound
variable (h : Bound G X w l δ)
include h
lemma mono (s : Y ⊆ X) : Bound G Y w l δ := fun C t => h C (t.trans s)
lemma shrink (s : Y ⊆ X) (u : ∀ i ∈ Y,v i ≤ w i) : Bound G Y v l δ := by
  intro C e c
  exact (sum_le_sum fun i hi => mul_le_mul_of_nonneg_right (u i (e hi))
    (le_max_left 0 (2-l i))).trans (h C (e.trans s) c)
lemma step (d : D.Ready G Y) (s : Y ⊆ X) (len : ∀ i ∈ X,1 ≤ l i) (R : W → W → Prop) :
    Bound (D.ordered G R) ((X\Y).disjSum D.E) (D.newW w) (D.newL l) δ := by
  intro C u c
  let F := (X\Y).filter fun i => (Sum.inl i : V ⊕ W) ∈ C
  have f : F ⊆ X := (filter_subset _ _).trans sdiff_subset
  have g : Full G F := fun _ hi _ hj =>
    c _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2
  have sub : F.image Sum.inl ⊆ C := by
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (mem_filter.mp hi).2
  have zero (j : V ⊕ W) (hj : j ∈ C) (nj : j ∉ F.image Sum.inl) :
      bare (D.newW w) (D.newL l) j=0 := by
    cases j with
    | inl i =>
      exact (nj (mem_image.mpr ⟨i,mem_filter.mpr ⟨inl_mem_disjSum.mp (u hj),hj⟩,rfl⟩)).elim
    | inr e =>
      have he := inr_mem_disjSum.mp (u hj)
      have t : 2 ≤ D.newL l (.inr e) := add_le_add (len _ (s (d.left _ he))) (len _ (s (d.right _ he))) |>.trans' (by norm_num)
      unfold bare
      rw [max_eq_left (sub_nonpos.mpr t),mul_zero]
  rw [← sum_subset sub zero,sum_image (Function.Injective.injOn Sum.inl_injective)]
  exact h F f g
lemma splitCopies [NeZero n] (pw : Nonneg X w) :
    Bound (extend G n) (copies X n) (Multiply.divide w n) (same l n) δ := by
  intro C u c
  let F := C.image Prod.fst
  have f : F ⊆ X := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    exact member.mp (u hj)
  have g : Full G F := by
    intro i hi j hj
    obtain ⟨i',h₀,rfl⟩ := mem_image.mp hi
    obtain ⟨j',h₁,rfl⟩ := mem_image.mp hj
    exact c i' h₀ j' h₁
  have s : C ⊆ copies F n := fun i hi => member.mpr (mem_image_of_mem _ hi)
  have d : bare (Multiply.divide w n) (same l n)=Multiply.divide (bare w l) n :=
    funext fun j => by unfold bare Multiply.divide same;ring
  rw [d]
  refine (sum_le_sum_of_subset_of_nonneg s ?_).trans ((Multiply.total _ _ n).le.trans (h F f g))
  intro i hi _
  exact div_nonneg (mul_nonneg (pw _ (f (member.mp hi))) (le_max_left ..)) (Nat.cast_nonneg _)
lemma lower (s : Y ⊆ X) (c : Full G C) (d : C ⊆ Y)
    (v₀ : Nonneg C v) (v₁ : ∀ i ∈ C, v i ≤ w i) :
    (∑ i ∈ C,v i) - 1 + δ ≤ lengthCost C v l := by
  have y : (∑ i ∈ C,v i) - lengthCost C v l ≤ ∑ i ∈ C,bare w l i := by
    rw [lengthCost,← sum_sub_distrib]
    apply sum_le_sum
    intro i hi
    rw [show v i-v i*(l i-1)=v i*(2-l i) by ring]
    exact (mul_le_mul_of_nonneg_left (le_max_right ..) (v₀ _ hi)).trans
      (mul_le_mul_of_nonneg_right (v₁ _ hi) (le_max_left ..))
  linarith only [y,h C (d.trans s) c]
end Bound
end Iris
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Gale
open Strong Soft Arcs Track Infer
variable {c b z n A Q T u γ ν β k e P J E H R t₀ K B N L : ℝ}
def Shift (G : Web V) (X : Finset V) (w l g : V → ℝ) (δ t₀ K : ℝ) : Prop :=
  ∀ v, Nonneg X v →
    sq G X v + 2*t₀*(∑ i ∈ X, v i * g i) ≤
      (1-δ)*normCost X w v + δ*(∑ i ∈ X,l i*v i)^2 + t₀^2*K
lemma Shift.subset (h : Shift G X w l g δ t₀ K) (sub : Y ⊆ X) : Shift G Y w l g δ t₀ K := by
  intro v nv
  let u := fun i => if i ∈ Y then v i else 0
  have p := h u fun i _hi => by unfold u; split; exact nv _ ‹_›; exact le_rfl
  have a : sq G X u = sq G Y v := by
    have k (i : V) : ∑ j ∈ Y, u i * v j * G.hit i j = ∑ j ∈ X, u i * u j * G.hit i j := by
      rw [← sum_sdiff sub (f:=fun j => u i * u j * G.hit i j)]
      rw [sum_eq_zero (s:=X\Y) (fun j hj => by simp [u,(mem_sdiff.mp hj).2]),zero_add]
      exact sum_congr rfl fun j hj => by simp [u,hj]
    rw [sq,rect,sq,rect]
    simp_rw [← k]
    rw [← sum_sdiff sub (f:=fun i => ∑ j ∈ Y, u i * v j * G.hit i j)]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have b : normCost X w u = normCost Y w v := by
    rw [normCost,← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have e : (∑ i ∈ X, l i * u i) = ∑ i ∈ Y, l i * v i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  have f : (∑ i ∈ X, u i * g i) = ∑ i ∈ Y, v i * g i := by
    rw [← sum_sdiff sub]
    rw [sum_eq_zero (s:=X\Y) (fun i hi => by simp [u,(mem_sdiff.mp hi).2]),zero_add]
    exact sum_congr rfl fun i hi => by simp [u,hi]
  rwa [a,b,e,f] at p
lemma Shift.copy (h : Shift G X w l g δ t₀ K) (d : Cut X t) (pw : Positive X w) (ud : δ ≤ 1) :
    Shift (double G) (copies X t) (divide w t) (l ∘ orig) (g ∘ orig) δ t₀ K := by
  intro v nv
  have eq : (∑ i ∈ copies X t,v i * (g ∘ orig) i) = ∑ i ∈ X,combine t v i * g i := by
    rw [sum_fold]
    exact sum_congr rfl fun i _ => fold_mul _ _ _ _
  rw [fold_len,fold_sq,eq]
  exact (h _ (combine_nn nv)).trans (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (d.copy_norm pw v) (sub_nonneg.mpr ud)) le_rfl) le_rfl)
lemma global_shift (sys : System G X w l δ a)
    (b : 0 ≤ t₀) (ld : δ*(n+T) ≤ L) (wt : ∑ i ∈ X,w i = n)
    (len : lengthCost X w l = T) (k : (1-δ)*n+δ*(n+T)^2-sq G X w ≤ K) :
    Shift G X w l (fun i => load G X w i-(1-δ)-L*l i) δ t₀ K := by
  intro v nv
  let p := fun i => t₀*w i
  have h := sys.pal (v+p) (fun i hi => add_nonneg (nv i hi) (mul_nonneg b (sys.pos.nn i hi)))
  have q : sq G X p = t₀^2 * sq G X w := by
    unfold sq rect p
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have e : rect G X X v p = t₀ * ∑ i ∈ X,v i * load G X w i := by
    rw [← rect_load]
    unfold rect p
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have f : normCost X w (v+p) =
      normCost X w v+2*t₀*(∑ i ∈ X,v i)+t₀^2*n := by
    rw [← wt]
    unfold normCost p
    simp only [Pi.add_apply,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    have := sys.pos i hi
    field_simp
    ring
  have u : (∑ i ∈ X,l i*(v+p) i) = (∑ i ∈ X,l i*v i) + t₀*(n+T) := by
    rw [← len,← wt,lengthCost,← sum_add_distrib,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by simp only [p,Pi.add_apply]; ring
  have r : (∑ i ∈ X,v i * (load G X w i-(1-δ)-L*l i)) =
      (∑ i ∈ X,v i * load G X w i) - (1-δ)*(∑ i ∈ X,v i) - L*(∑ i ∈ X,l i*v i) := by
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [sq_add,q,e,f,u] at h
  rw [r]
  have l₀ : 0 ≤ ∑ i ∈ X,l i*v i :=
    sum_nonneg fun i hi => mul_nonneg (zero_le_one.trans (sys.len _ hi)) (nv i hi)
  linarith only [h,mul_le_mul_of_nonneg_left k (sq_nonneg t₀),
    mul_le_mul_of_nonneg_right ld (mul_nonneg b l₀)]
open Strong.Sample
variable {Λ : ℝ}
lemma square {h s : V → ℝ} (m : Sample G Y C w l h c k T)
    (p : Shift G Y w l g δ t₀ K) (pd : 0 ≤ δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * (sqFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i) + 2*t₀*h i*g i)) ≤
      (1-δ)*c*(1-c) + δ*(2*c+T)*lengthCost C w l + Q +
        (t₀^2*K-2*t₀*(∑ i ∈ C,w i*g i)) := by
  have t := p _ m.pn
  have a₀ : (∑ i ∈ Y,probe C w h i*g i) =
      (∑ i ∈ Y\C,weighted w h i*g i) + ∑ i ∈ C,w i*g i := by
    rw [← sum_sdiff m.sub]
    exact congrArg₂ (·+·) (sum_congr rfl fun i hi => by rw [outside _ hi])
      (sum_congr rfl fun i hi => by rw [inside _ hi])
  rw [m.weight,m.form,m.norm,a₀] at t
  obtain ⟨a,b,e,j,d⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := 2*((1-δ)*c-δ*lengthCost C w l)*(∑ i ∈ Y\C, weighted w h i) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (1-δ+δ*k)*(∑ i ∈ Y\C, w i*(h i)^2) -
    δ*(2*(c+k)+T)*extra (Y\C) w l h + 2*t₀*(∑ i ∈ Y\C,weighted w h i*g i))
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold sqFee weighted; ring)
  · linarith only [t,ret,mul_le_mul_of_nonneg_left r pd,mul_le_mul_of_nonneg_left d pd]
variable {h u : V → ℝ} {j₀ : ℕ} {E₀ ρ : ℝ}
def field (G : Web V) (X : Finset V) (w l : V → ℝ) (z δ Λ : ℝ) :=
  fun i => z+δ-Λ + surplus G X w z i - Λ*(l i-1)
lemma shift (sys : System G X w l δ a)
    (b : 0 ≤ t₀) (ld : δ*(n+T) ≤ Λ) (wt : ∑ i ∈ X,w i = n)
    (len : lengthCost X w l = T) (k : (1-δ)*n+δ*(n+T)^2-sq G X w ≤ K) :
    Shift G X w l (field G X w l z δ Λ) δ t₀ K := by
  have e : field G X w l z δ Λ = fun i => load G X w i-(1-δ)-Λ*l i := by
    funext i
    unfold field surplus
    ring
  rw [e]
  exact global_shift sys b ld wt len k
end Gale
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Bits
open Cascade (cv)
def pitch (δ : ℝ) := 2+1.04*δ
end Glacier
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Strong.Sample
variable {c k T Q : ℝ} {h s : V → ℝ}
variable (m : Sample G Y C w l h c k T)
include m
def roundFee (δ c k T E f t x u : ℝ) :=
  x*(2*((1-δ)-f+u-E)-k*x-(2*(c+k-(1-δ))+T)*t)
lemma rounded (p : Box G Y w l δ)
    (ret : 2*(∑ i ∈ Y\C, weighted w h i*s i) - Q ≤ sq G (Y\C) (weighted w h)) :
    (∑ i ∈ Y\C, w i * roundFee δ c k T (lengthCost C w l)
      (holes G C w i) (l i-1) (h i) (s i)) ≤
      2*(1-δ)*(1-c) + (2*(c-(1-δ))+T)*lengthCost C w l + Q := by
  have t := p _ m.pn m.pu
  rw [m.weight,m.form] at t
  obtain ⟨a,b,e,j,cauchy⟩ := m.bounds
  have r := charge (c:=c) a b e j
  apply le_trans (b := (2*((1-δ)-lengthCost C w l))*(∑ i ∈ Y\C, weighted w h i) -
    k*(∑ i ∈ Y\C,w i*(h i)^2) -
    2*fee G Y C w h + 2*(∑ i ∈ Y\C, weighted w h i*s i) -
    (2*(c+k-(1-δ))+T)*extra (Y\C) w l h)
  · unfold fee extra
    simp only [mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact le_of_eq (sum_congr rfl fun i _ => by unfold roundFee weighted; ring)
  · linarith only [t,ret,r,cauchy]
end Strong.Sample
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Glacier
open Bits
variable {δ z q T A Q H m γ K W' V' t h ρ C p d u b v x y E Δ L j M : ℝ}
variable {X Y U V i q₀ q₁ : ℝ}
def mix (i a b : ℝ) := (1-i)*a+i*b
lemma bridged (nt : 0 ≤ T) (ne : 0 ≤ E) (et : E ≤ T) :
    ∃ i, 0 ≤ i ∧ i ≤ 1 ∧ i*T=E := by
  rcases nt.eq_or_lt with e|p
  · exact ⟨0,le_rfl,zero_le_one,by linarith⟩
  exact ⟨E/T,div_nonneg ne p.le,(div_le_one p).mpr et,div_mul_cancel₀ _ p.ne'⟩
end Glacier
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Glacier
open Arcs
variable {z d T : ℝ}
lemma cut_weights {m : ℝ} (h : System G X w l δ a) (pa : 0 < a) (box : Box G X w l δ) (ud : δ ≤ 1)
    (lb : (a:ℝ) ≤ m) (ub : m ≤ ∑ i ∈ X, w i) :
    ∃ v, System G X v l δ a ∧ Box G X v l δ ∧ (∑ i ∈ X, v i) = m ∧
      energy G X v a ≤ energy G X w a ∧ lengthCost X v l ≤ lengthCost X w l ∧
      (∀ i ∈ X,v i ≤ w i) := by
  have pm : 0 < m := lt_of_lt_of_le (by exact_mod_cast pa) lb
  let q := m / ∑ i ∈ X, w i
  have pt := pm.trans_le ub
  have pq : 0 < q := div_pos pm pt
  have uq : q ≤ 1 := (div_le_one pt).mpr ub
  let v := fun i => q*w i
  have hh := h.scale ud pq uq
  have e : ∑ i ∈ X, v i = m := by unfold v; rw [← mul_sum]; exact div_mul_cancel₀ _ pt.ne'
  refine ⟨v,hh,box.mono (fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq),e,?_,?_,fun i hi => mul_le_of_le_one_left (h.pos.nn _ hi) uq⟩
  · have u : sq G X v = q^2*sq G X w := by
      simp only [sq,rect,mul_sum]
      refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
      unfold v; ring
    have g := hh.energy_mass pa
    change 2*(∑ i ∈ X, v i) ≤ sq G X v + a at g
    rw [e,u] at g
    have j : (∑ i ∈ X, w i) ≤ sq G X w := by linarith only [h.energy_mass pa,lb,ub]
    have eq : q*(∑ i ∈ X, w i) = m := div_mul_cancel₀ _ pt.ne'
    have b : (∑ i ∈ X, w i) ≤ q*sq G X w := by
      apply le_of_mul_le_mul_left _ pq
      linarith only [g,lb,eq]
    rw [energy,energy,u,e]
    linarith only [eq,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr uq),
      mul_le_mul_of_nonneg_left b (sub_nonneg.mpr uq)]
  · apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (h.pos.nn i hi) uq)
      (sub_nonneg.mpr (h.len _ hi))
def value (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :=
  energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ))
end Glacier
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Cutset
open Sharp (Gap)
variable {T U Q M E b a m j n K τ : ℝ}
def psi (δ T : ℝ) := (2+1.04*δ+T)*T
structure Span (δ : ℝ) : Prop where
  ld : 0.04347 ≤ δ
  ud : δ ≤ 0.05883
namespace Span
variable (s : Span δ)
include s
lemma pd : 0 < δ := by linarith only [s.ld]
end Span
end Cutset
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Canal
open Strong Arcs
variable {c k z e J A₀ B₀ Q : ℝ} {I : Finset V} {j i : V}
lemma column (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : I ⊆ X) (h : Free G I)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) (hj : j ∈ C) :
    (∑ i ∈ I, if G.link i j then 0 else
      max 0 (c+2*e-2*z-holes G C w i-surplus G X w z i)) ≤ surplus G X w z j := by
  let f (i : V) := c+2*e-2*z-holes G C w i-surplus G X w z i
  let S := I.filter fun i => ¬G.link i j ∧ 0 ≤ f i
  have eq : (∑ i ∈ I, if G.link i j then 0 else max 0 (f i)) = ∑ i ∈ S,f i := by
    rw [show S=I.filter _ from rfl,sum_filter]
    refine sum_congr rfl fun i hi => ?_
    by_cases t : G.link i j
    · simp [t]
    by_cases n : 0 ≤ f i
    · simp [t,n]
    simp [t,n,max_eq_left (le_of_not_ge n)]
  apply eq.le.trans
  by_cases empty : S.Nonempty
  · have ni (i : V) (hi : i ∈ S) : ¬G.link i j := (mem_filter.mp hi).2.1
    have n : j ∉ S := fun h => ni _ h (G.diag _)
    have fr : Free G (insert j S) := by
      intro a ha b hb hn
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact (hn rfl).elim
      · exact fun t => ni _ hb (G.sym t)
      · exact ni _ ha
      exact h _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1 hn
    have l := m.sum pw s (insert_subset (s hj) ((filter_subset _ I).trans sub)) fr
    rw [sum_insert n,wt] at l
    have jc : load G C w j = c := by
      rw [← wt]
      exact sum_congr rfl fun i hi => by rw [Web.on (cl j hj i hi),mul_one]
    have a : (∑ i ∈ S, f i) + (z-e) ≤ ∑ i ∈ S,(1+e-load G (X\C) w i) := by
      have x : z-e ≤ ∑ _i ∈ S, (z-e) := by
        obtain ⟨p,hp⟩ := empty
        exact single_le_sum (f:=fun _ => z-e) (fun _ _ => sub_nonneg.mpr u) hp
      refine (add_le_add le_rfl x).trans (le_of_eq ?_)
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      unfold f surplus
      linarith only [load_cut G s w i,holes_add G C w i,wt]
    unfold surplus at *
    linarith only [a,jc,l,load_cut G s w j]
  rw [not_nonempty_iff_eq_empty.mp empty,sum_empty]
  exact sub_nonneg.mpr (low _ (s hj))
def charge (c e z f h : ℝ) := f*max 0 (c+2*e-2*z-f-h)
lemma total (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : I ⊆ X) (h : Free G I)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) :
    (∑ i ∈ I, charge c e z (holes G C w i) (surplus G X w z i)) ≤
      ∑ j ∈ C,w j*surplus G X w z j := by
  refine le_trans (le_of_eq ?_) (sum_le_sum (s:=C) (fun j hj =>
    mul_le_mul_of_nonneg_left (column m pw s cl wt sub h u low hj) (pw j (s hj))))
  simp only [mul_sum]
  rw [sum_comm (s:=C)]
  refine sum_congr rfl fun i _ => ?_
  unfold charge holes missed
  rw [sum_mul,sum_filter]
  exact sum_congr rfl fun j _ => by by_cases a : G.link i j <;> simp [a]
def bonus (c e z A₀ B₀ Q f h : ℝ) :=
  A₀ + B₀*max 0 (c-z+e-f-h)+Q*charge c e z f h
lemma prize (m : Wide G X w (1+e)) (pw : Nonneg X w) (s : C ⊆ X)
    (cl : Full G C) (wt : (∑ j ∈ C,w j)=c) (sub : L ⊆ X)
    (u : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i) (cp : Cap G X a)
    (pa : 0 ≤ A₀) (pb : 0 ≤ B₀) (pq : 0 ≤ Q) {n : ℝ} (ua : (a:ℝ) ≤ n)
    (price : ∀ i ∈ L, (f i)^2 ≤ bonus c e z A₀ B₀ Q (holes G C w i) (surplus G X w z i)) :
    Prize G L f (A₀*n+B₀*c+Q*∑ j ∈ C,w j*surplus G X w z j) := by
  intro I d h
  have iX := d.trans sub
  have num : (I.card:ℝ) ≤ n := (Nat.cast_le.mpr (cp I iX h)).trans ua
  have b := m.capped (t:=net G X C w (1+e)) pw s iX h (fun _ _ => le_rfl)
  simp only [net_eq G w s wt (1+e) z,add_sub_cancel_left,wt] at b
  apply (sum_le_sum (fun i hi => price i (d hi))).trans
  simp only [bonus,sum_add_distrib,← mul_sum,sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add ((mul_comm _ _).trans_le (mul_le_mul_of_nonneg_left num pa))
    (mul_le_mul_of_nonneg_left b pb)) (mul_le_mul_of_nonneg_left (total m pw s cl wt iX h u low) pq)
open Soft
variable {n T : ℝ}
lemma copies_cap (m : Cap G X a) :
    Cap (double G) (copies X t) a := by
  intro I h j
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  have inj : Set.InjOn (orig (V:=V)) (I : Set (V ⊕ V)) := by
    intro i hi k hk e
    by_contra ne
    exact j i hi k hk ne (show G.link (orig i) (orig k) by rw [e]; exact G.diag _)
  rw [← card_image_of_injOn inj]
  apply m
  · intro i hi
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
    exact orig_mem (h hu)
  intro i hi k hk ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hi
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hk
  exact j u hu v hv fun d => ne (congrArg orig d)
def Grant (G : Web V) (X Y : Finset V) (w t p : V → ℝ) (c e z A B Q : ℝ) :=
  0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ Q ∧ ∀ i ∈ tail Y t, (p i)^2 ≤
    bonus c e z A B Q (holes G (part Y t) (main w t) i) (surplus G X w z i)
lemma reward (m : Survey G X Y w l t δ c k (1+e) T) (h : Cap G X a) (nn : (a:ℝ) ≤ n)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (y : Grant G X Y w t p c e z A₀ B₀ Q) :
    Prize (double G) (@SDiff.sdiff _ (@Finset.instSDiff _ (fun _ _ => Classical.propDecidable _)) (copies Y t) (Soft.front Y t)) (p ∘ orig) (A₀*n+B₀*c+Q*J) := by
  have j := m.cut.extend m.sub
  have sub := sub_copy m.sub t
  have s := (front_sub Y t).trans sub
  have wt : (∑ i ∈ front Y t,divide w t i) = c := by rw [front_sum]; exact m.mass
  have mi : ∀ i ∈ copies X t, 1+z ≤ load (double G) (copies X t) (divide w t) i := by
    intro i hi
    rw [j.copy_load]
    exact low _ (orig_mem hi)
  have gg : (∑ i ∈ front Y t,divide w t i * surplus (double G) (copies X t) (divide w t) z i) = J := by
    rw [front_sum]
    simp only [surplus,j.copy_load]
    exact gap
  rw [← gg]
  let : DecidableEq (V ⊕ V) := (fun _ _ => Classical.propDecidable _)
  apply prize (j.copy_wide m.wide) (copy_pos m.pos t).nn s (front_full m.cl) wt
    (sdiff_subset.trans sub) ez mi (copies_cap h) y.1 y.2.1 y.2.2.1 nn
  rintro (i|i) hi
  · simp [rest_copy] at hi
  rw [rest_copy] at hi
  rw [front_holes,surplus,j.copy_load]
  exact y.2.2.2 _ (inr_mem_disjSum.mp hi)
open Gale (Shift field)
variable {A ρ t₀ Λ K E₀ : ℝ} {h u : V → ℝ} {j₀ : ℕ}
lemma sq_bound (m : Survey G X Y w l t δ c k (1+e) T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (y : Grant G X Y w t u c e z A ρ Q) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K) :
    (∑ i ∈ tail Y t, rem w t i * (Sample.sqFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i) +
      2*t₀*h i*field G X w l z δ Λ i)) ≤
      (1-δ)*c*(1-c)+δ*(2*c+T)*E₀+(A*n+ρ*c+Q*J)+
        (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E₀)) := by
  have j := m.sample a d
  have x := Gale.square j ((s.subset m.sub).copy m.cut (m.pos.mono m.sub) m.hi)
    m.lo ((reward m cap nn ez low gap y).quad j.wn)
  have eq : (∑ i ∈ Soft.front Y t,divide w t i * (field G X w l z δ Λ ∘ orig) i) =
      (z+δ-Λ)*c+J-Λ*E₀ := by
    rw [front_sum,← m.mass,← gap,← len,lengthCost,mul_sum,mul_sum,← sum_add_distrib,
      ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    simp only [divide,Sum.elim_inl,Function.comp_apply,orig,id_eq,field]
    ring
  rw [front_cost,len,back_sum,eq] at x
  simp only [front_holes] at x
  exact x
lemma box_bound (m : Survey G X Y w l t δ c k (1+e) T) (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n)
    (a : Nonneg (tail Y t) h) (d : ∀ i ∈ tail Y t, h i ≤ 1)
    (ez : z ≥ e) (low : ∀ i ∈ X, 1+z ≤ load G X w i)
    (y : Grant G X Y w t u c e z A ρ Q) (len : lengthCost (part Y t) (main w t) l = E₀)
    (gap : (∑ i ∈ part Y t,main w t i * surplus G X w z i) = J) :
    (∑ i ∈ tail Y t, rem w t i * Sample.roundFee δ c k T E₀
      (holes G (part Y t) (main w t) i) (l i-1) (h i) (u i)) ≤
      2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E₀+(A*n+ρ*c+Q*J) := by
  have j := m.sample a d
  have x := j.rounded (m.cut.copy_box (box_subset m.box m.sub m.pos.nn)) ((reward m cap nn ez low gap y).quad j.wn)
  rw [front_cost,len,back_sum] at x
  simp only [front_holes] at x
  exact x
open Track Infer
open Strong.Sample (sqFee roundFee)
variable {γ ν β P E H R B L : ℝ}
def capCost (t₀ Λ K A B₀ Q n : ℝ) (a : Rates) (δ z _γ c k T E P B J F H L : ℝ) :=
    a.S*((1-δ)*c*(1-c)+δ*(2*c+T)*E+(A*n+a.Q*c+Q*J)+
      (t₀^2*K-2*t₀*((z+δ-Λ)*c+J-Λ*E))) +
    a.B*(2*(1-δ)*(1-c)+(2*(c-(1-δ))+T)*E+(B₀*n+a.O*c+Q*J)) +
    a.L*(T-E)+a.H*(H-J)+a.Y*(2*(z-L-0.24999*k-P-B))-a.V*F
def tariff (t₀ Λ ν β z : ℝ) (a : Rates) (δ γ c k T E u h f x y s t : ℝ) :=
    a.S*(sqFee δ c k T E f u x s+2*t₀*x*(z+δ-Λ+h-Λ*u)) + a.B*roundFee δ c k T E f u y t +
    a.L*u+a.H*h+a.Y*(γ*u+ν*h+β*max 0 (f-z))-a.V*Infer.Plan.exact0 f
def Suffices (t₀ Λ K A B₀ Q n : ℝ) (a : Rates) (δ z γ ν β c k e T E P B J F H R : ℝ) : Prop :=
  a.Good ∧ 0 ≤ A ∧ 0 ≤ B₀ ∧ 0 ≤ Q ∧ ∀ u h f r, Point δ z γ ν β c k e P B F J u h f r →
    ∃ x y s t : ℝ, 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ y ∧ y ≤ 1 ∧
      s^2 ≤ bonus c e z A a.Q Q f h ∧
      t^2 ≤ bonus c e z B₀ a.O Q f h ∧
      k*(r-tariff t₀ Λ ν β z a δ γ c k T E u h f x y s t) + capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P B J F H R ≤
        R + (k-z)+P+B
section
variable {B₀ : ℝ} (m : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
include m
lemma cost (e₀ : D.total+D.margin Y w (price G X Y w l z γ ν β t)+L < z) : 0.24999*k + P+(γ*E+ν*J) +
     (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 < z-L := by
  have v : 0.24999*k + (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i)/2 ≤
      ∑ i ∈ tail Y t,rem w t i * (g i+price G X Y w l z γ ν β t i) := by
    rw [← m.survey.other,mul_sum,sum_div,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    linarith only [mul_le_mul_of_nonneg_left (m.book.large i hi) (m.wk.nn _ hi)]
  linarith only [v,m.last,e₀]
def job (t₀ Λ ν β : ℝ) (G : Web V) (X Y : Finset V) (w l t : V → ℝ)
    (δ z γ c k T E : ℝ) (a : Rates) (x y p q : V → ℝ) (i : V) :=
  tariff t₀ Λ ν β z a δ γ c k T E (l i-1) (surplus G X w z i) (Track.front G Y w t i) (x i) (y i) (p i) (q i)
lemma sum_rate (ez : e ≤ z) (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cap : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) {a : Rates} {x y p q : V → ℝ} (good : a.Good)
    (nk : Nonneg (tail Y t) x) (u : ∀ i ∈ tail Y t, x i ≤ 1)
    (n' : Nonneg (tail Y t) y) (u' : ∀ i ∈ tail Y t, y i ≤ 1)
    (p' : Grant G X Y w t p c e z A a.Q Q) (q' : Grant G X Y w t q c e z B₀ a.O Q) :
    (∑ i ∈ tail Y t,rem w t i * job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q i) ≤
      capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R := by
  obtain ⟨as',ab,_,_,al,ah,ay,av⟩ := good
  have v : variance Y w t ≤ ∑ i ∈ tail Y t,rem w t i * Infer.Plan.exact0 (Track.front G Y w t i) := by
    simpa using m.variance_dual 1
  unfold capCost
  apply le_trans _ (sub_le_sub (add_le_add (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (sq_bound m.survey cap nn nk u ez m.low p' m.len m.gap s) as')
    (mul_le_mul_of_nonneg_left (box_bound m.survey cap nn n' u' ez m.low q' m.len m.gap) ab))
    (mul_le_mul_of_nonneg_left m.length al)) (mul_le_mul_of_nonneg_left m.degree ah))
    (mul_le_mul_of_nonneg_left (show (∑ i ∈ tail Y t,rem w t i * price G X Y w l z γ ν β t i) ≤
      2*(z-R-0.24999*k-P-(γ*E+ν*J)) by linarith only [cost m cheap]) ay))
    (mul_le_mul_of_nonneg_left v av))
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact le_of_eq (sum_congr rfl fun i _ => by
    unfold job tariff field
    rw [price,deep,front_eq m.book.cut]
    ring)
theorem apply_charge (ez : e ≤ z) (s : Shift G X w l (field G X w l z δ Λ) δ t₀ K)
    (cp : Cap G X j₀) (nn : (j₀:ℝ) ≤ n) (pk : 0 < k) {a : Rates}
    (cheap : D.total+D.margin Y w (price G X Y w l z γ ν β t)+R < z)
    (claim : Suffices t₀ Λ K A B₀ Q n a δ z γ ν β c k e T E P (γ*E+ν*J) J (variance Y w t) H R) :
    z ≤ D.total+D.margin Y w (price G X Y w l z γ ν β t)+R := by
  choose! x y p q nx ux ny uy u v done using
    fun i (hi : i ∈ tail Y t) => claim.2.2.2.2 _ _ _ _ (m.point hi)
  let cap := capCost t₀ Λ K A B₀ Q n a δ z γ c k T E P (γ*E+ν*J) J (variance Y w t) H R
  let cost := job t₀ Λ ν β G X Y w l t δ z γ c k T E a x y p q
  have bp : Grant G X Y w t p c e z A a.Q Q := by
    refine ⟨claim.2.1,claim.1.2.2.1,claim.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using u i hi
  have bq : Grant G X Y w t q c e z B₀ a.O Q := by
    refine ⟨claim.2.2.1,claim.1.2.2.2.1,claim.2.2.2.1,fun i hi => ?_⟩
    simpa only [front_eq m.book.cut,add_sub_cancel_left] using v i hi
  have pc : (∑ i ∈ tail Y t,rem w t i * cost i) ≤ cap :=
    sum_rate m ez cheap s cp nn claim.1 nx ux ny uy bp bq
  let L := price G X Y w l z γ ν β t
  have dg : (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) ≤
      ∑ i ∈ tail Y t,rem w t i * (R+(k-z)+P+(γ*E+ν*J)) :=
    sum_le_sum fun i hi => mul_le_mul_of_nonneg_left (done i hi) (m.wk.nn _ hi)
  have ll : (∑ i ∈ tail Y t,rem w t i * (g i+L i)) + P+(γ*E+ν*J) ≤ D.total+D.margin Y w L := m.last
  change z ≤ D.total+D.margin Y w L+R
  change (_ : ℝ) ≤ ∑ i ∈ tail Y t,rem w t i * _ at dg
  rw [← sum_mul,m.survey.other] at dg
  refine le_of_mul_le_mul_left ?_ pk
  linarith only [dg,mul_le_mul_of_nonneg_left pc pk.le,mul_le_mul_of_nonneg_left ll pk.le,
    show (∑ i ∈ tail Y t,rem w t i * (k*(1-g i-L i-cost i)+cap)) =
       k*k - k*(∑ i ∈ tail Y t,rem w t i * (g i+L i)) -
       k*(∑ i ∈ tail Y t,rem w t i * cost i) + k*cap by
      conv_rhs => lhs; lhs; lhs; rhs; rw [← m.survey.other]
      conv_rhs => rhs; lhs; rw [← m.survey.other]
      rw [mul_sum,mul_sum,mul_sum,sum_mul,← sum_sub_distrib,← sum_sub_distrib,
        ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring]
end
end Canal
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Forest
open Arcs
open Cutset (Span)
open Glacier (cut_weights value)
variable {Q T Q' T' z m H M M' : ℝ}
def fare (a : ℕ) : ℝ :=
  if a ≤ 1 then 0 else if a = 2 then 0.8 else if a = 3 then 1.08 else 1.27
def quad (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.22 else 0.454
def tilt (a : ℕ) : ℝ :=
  if a ≤ 2 then 0 else if a = 3 then 0.865 else 0.89
def unit (a : ℕ) (Q T : ℝ) : ℝ := fare a+quad a*Q+tilt a*T
def phi (a : ℕ) (δ Q T : ℝ) : ℝ :=
  unit a Q T * Q + (2+1.04*δ+T)*T
lemma prices (a : ℕ) :
    0 ≤ fare a ∧ fare a ≤ 1.27 ∧ 0 ≤ quad a ∧ quad a ≤ 0.454 ∧
    0 ≤ tilt a ∧ tilt a ≤ 1.06 := by
  by_cases h : a ≤ 4
  · interval_cases a <;> norm_num [fare,quad,tilt]
  norm_num [fare,quad,tilt,show ¬a ≤ 2 by omega,show ¬a ≤ 1 by omega,
    show a ≠ 2 by omega,show a ≠ 3 by omega,show a ≠ 4 by omega]
lemma more (le : b ≤ a) (nq : 0 ≤ Q) (nt : 0 ≤ T) (ut : T ≤ 0.671) :
    unit b Q T ≤ unit a Q T := by
  have step : ∀ i : ℕ, unit i Q T ≤ unit (i+1) Q T := by
    intro i
    by_cases h : i ≤ 4
    · interval_cases i <;> norm_num [unit,fare,quad,tilt] <;> linarith only [nq,nt,ut]
    simp [unit,fare,quad,tilt,show ¬i ≤ 2 by omega,show ¬i ≤ 1 by omega,
      show i ≠ 2 by omega,show i ≠ 3 by omega,show i ≠ 4 by omega,
      show ¬i+1 ≤ 2 by omega,show ¬i+1 ≤ 1 by omega,
      show i+1 ≠ 2 by omega,show i+1 ≠ 3 by omega,show i+1 ≠ 4 by omega]
  exact monotone_nat_of_le_succ step le
lemma unit_nn (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) : 0 ≤ unit a Q T :=
  add_nonneg (add_nonneg (prices a).1 (mul_nonneg (prices a).2.2.1 nq))
    (mul_nonneg (prices a).2.2.2.2.1 nt)
lemma unit_inc (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (ut : T' ≤ 0.671) :
    unit b Q' T' ≤ unit a Q T := by
  apply (more le nq nt ut).trans
  unfold unit
  exact add_le_add (by gcongr;exact (prices a).2.2.1)
    (mul_le_mul_of_nonneg_left lt (prices a).2.2.2.2.1)
lemma rise (d : Span δ) (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (ut : T' ≤ 0.671) :
    phi b δ Q' T' ≤ phi a δ Q T := by
  apply add_le_add (mul_le_mul (unit_inc le nq uq nt lt ut) uq nq
    (unit_nn a (nq.trans uq) (nt.trans lt)))
  exact mul_le_mul (by linarith only [lt]) lt nt (by linarith only [d.ld,nt,lt])
lemma cap (d : Span δ) (a : ℕ) (nq : 0 ≤ Q) (nt : 0 ≤ T) (top : Q+1.53*T ≤ 1.026) :
    phi a δ Q T ≤ 1.85 := by
  have u : unit a Q T ≤ 1.27+0.454*Q+1.06*T := by
    obtain ⟨_,i,_,j,_,k⟩ := prices a
    unfold unit
    linarith only [i,mul_le_mul_of_nonneg_right j nq,mul_le_mul_of_nonneg_right k nt]
  unfold phi
  linarith only [mul_le_mul_of_nonneg_right u nq,mul_le_mul_of_nonneg_right d.ud nt,
    mul_nonneg nq nt,mul_le_mul_of_nonneg_left top
      (show 0 ≤ 0.454*Q+0.656*T by positivity),sq_nonneg T,top,nq,nt]
def Safe (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  value G X w a+1.53*lengthCost X w l ≤ 1.026 ∧
    value G X w a+2.53*δ ≤ 1.026
def Target (G : Web V) (X : Finset V) (w l : V → ℝ) (δ : ℝ) (a : ℕ) :=
  (∑ i ∈ X,w i)-(a:ℝ) ≤ δ*phi a δ (value G X w a) (lengthCost X w l)
def Holds (δ : ℝ) (b : ℕ) := ∀ {U : Type} [Fintype U] {N : Web U}
    {Y : Finset U} {v t : U → ℝ}, System N Y v t δ b → Box N Y v t δ →
      Sharp.Gap Y t → Iris.Bound N Y v t δ → 0 < b →
      (b:ℝ) ≤ ∑ i ∈ Y, v i → Safe N Y v t δ b → Target N Y v t δ b
lemma unroll (G : Web V) (X : Finset V) (w : V → ℝ) (a : ℕ) :
    value G X w a = sq G X w - ∑ i ∈ X,w i := by
  unfold value energy
  ring
lemma core_nn (h : System G X w l δ a) (pa : 0 < a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) : 0 ≤ value G X w a :=
  add_nonneg (h.energy_nn pa) (sub_nonneg.mpr ge)
lemma reduce (h : System G X w l δ a) (pa : 0 < a) (d : Span δ)
    (box : Box G X w l δ) (ir : Iris.Bound G X w l δ) (ok : Safe G X w l δ a)
    (ge : (a:ℝ) ≤ ∑ i ∈ X, w i)
    (bound : ∀ v, System G X v l δ a → Box G X v l δ → Iris.Bound G X v l δ → Safe G X v l δ a →
      (a:ℝ) ≤ ∑ i ∈ X, v i → (∑ i ∈ X, v i) ≤ (a:ℝ)+1.98*δ → Target G X v l δ a) :
    Target G X w l δ a := by
  have pd := d.pd
  rcases le_or_gt (∑ i ∈ X,w i) ((a:ℝ)+1.98*δ) with sm|lg
  · exact bound _ h box ir ok ge sm
  obtain ⟨v,t,b,e,y,u,sm⟩ := cut_weights h pa box (by linarith only [d.ud])
    (le_add_of_nonneg_right (by positivity)) lg.le
  have s : Safe G X v l δ a := by
    unfold Safe value at *
    constructor <;> linarith only [ok.1,ok.2,y,u,lg,e]
  have ge' : (a:ℝ) ≤ ∑ i ∈ X, v i := by linarith only [e,pd]
  have z := bound _ t b (ir.shrink (Subset.refl _) sm) s ge' e.le
  have c := cap d a (core_nn t pa ge') (len_nonneg t.pos.nn t.len) s.1
  unfold Target at z
  linarith only [e,z,pd,mul_le_mul_of_nonneg_left c pd.le]
lemma restore [Fintype W] {N : Web W} {Y : Finset W} {v u : W → ℝ}
    (p : Span δ) (le : b ≤ a) (safe : Safe G X w l δ a) (ge : (a:ℝ) ≤ ∑ i ∈ X,w i)
    (j : Holds δ b) (pb : 0 < b)
    (h : System N Y v u δ b) (box : Box N Y v u δ) (gap : Sharp.Gap Y u) (ir : Iris.Bound N Y v u δ)
    (ae : energy N Y v b ≤ energy G X w a)
    (te : lengthCost Y v u ≤ lengthCost X w l)
    (me : (∑ i ∈ X,w i)-(a:ℝ) ≤ (∑ i ∈ Y,v i)-(b:ℝ)) : Target G X w l δ a := by
  obtain ⟨t,d,bx,e,y,f,sm⟩ := cut_weights (m:=(b:ℝ)+((∑ i ∈ X,w i)-(a:ℝ))) h pb box (by linarith only [p.ud])
    (le_add_of_nonneg_right (sub_nonneg.mpr ge)) (by linarith only [me])
  have s : Safe N Y t u δ b := by
    unfold Safe value at *
    constructor <;> linarith only [safe.1,safe.2,ae,te,y,f,e]
  have gem : (b:ℝ) ≤ ∑ i ∈ Y, t i := by linarith only [ge,e]
  have q := j d bx gap (ir.shrink (Subset.refl _) sm) pb gem s
  have nn := core_nn d pb gem
  have ut : lengthCost Y t u ≤ 0.671 := by linarith only [nn,s.1]
  have v : value N Y t b ≤ value G X w a := by unfold value;linarith only [y,ae,e]
  have g := rise p le nn v (len_nonneg d.pos.nn d.len) (f.trans te) ut
  unfold Target at *
  linarith only [e,q,mul_le_mul_of_nonneg_left g p.pd.le]
lemma skip [Fintype V] (j : Holds δ a) (h : System G X w l δ (a+1)) (box : Box G X w l δ)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) (safe : Safe G X w l δ (a+1)) (pa : 0 < a) (p : Span δ)
    (ge : ((a+1:ℕ):ℝ) ≤ ∑ i ∈ X,w i)
    (hx : x ∈ X) (n : (∑ i ∈ row G X x,w i) = 1+z)
    (mi : ∀ i ∈ X, 1+z ≤ load G X w i) (nz : z ≤ 0) : Target G X w l δ (a+1) := by
  have sub := row_sub G X x
  have v := Loss.empty G (h.pos.mono sub) δ
  obtain ⟨R,er,s⟩ := Upper.arranged h v sub n mi
  have t := v.ordered_step h hx er
  have e := v.new_length sub w l
  rw [empty_total] at s e
  have nd := v.defect_nn (fun i hi => h.len _ (sub hi))

  refine restore p (by omega) safe ge j pa t (v.box box sub R) (gap.update v.toReady sub)
    (ir.step v.toReady sub h.len R) (by linarith only [s,sq_nonneg z]) (by linarith only [e,nd]) ?_
  rw [new_total (Arcs.empty V) sub,n,empty_total]
  push_cast
  linarith only [nz]
structure Board (δ H m T z Q : ℝ) (a : ℕ)  : Prop extends Cutset.Span δ where
  three : 3 ≤ a
  bm : (a:ℝ) ≤ m
  mb : m ≤ (a:ℝ)+1.98*δ
  nt : 0 ≤ T
  pz : 0 < z
  nh : 0 ≤ H
  eq : H+m*z=Q
  pal : Q ≤ δ*((m+T)^2-m)
  top : Q+1.53*T ≤ 1.026
  start : Q+2.53*δ ≤ 1.026
  fail : δ*phi a δ Q T < m-(a:ℝ)
namespace Board
variable (bd : Board δ H m T z Q a)
include bd
lemma pd : 0 < δ := bd.toSpan.pd
lemma floor : 3 ≤ m := (show (3:ℝ) ≤ a by exact_mod_cast bd.three).trans bd.bm
lemma mz : m*z ≤ Q := by linarith only [bd.eq,bd.nh]
lemma az : (a:ℝ)*z ≤ Q := (mul_le_mul_of_nonneg_right bd.bm bd.pz.le).trans bd.mz
lemma base : 3*z ≤ Q := (mul_le_mul_of_nonneg_right bd.floor bd.pz.le).trans bd.mz
lemma nq : 0 ≤ Q := by linarith only [bd.base,bd.pz]
lemma ut : T ≤ 0.671 := by linarith only [bd.top,bd.nq]
lemma uq : Q ≤ 0.917 := by linarith only [bd.start,bd.ld]
lemma slope {c : ℝ} (uc : T ≤ c*m) : z ≤ δ*(m-1+(2+c)*T) := by
  apply le_of_mul_le_mul_left _ (by linarith only [bd.floor] : 0 < m)
  linarith only [bd.pal,bd.mz,mul_nonneg (mul_nonneg bd.pd.le bd.nt) (sub_nonneg.mpr uc)]
lemma inc : m ≤ (a:ℝ)+0.117 := by linarith only [bd.mb,bd.ud]
lemma uz : z ≤ 0.202 := by
  by_contra! bad
  have f : a < 5 := by
    by_contra! f
    have u : (5:ℝ) ≤ a := by exact_mod_cast f
    linarith only [bd.uq,bad,bd.az,mul_le_mul_of_nonneg_right u bd.pz.le]
  have tr := bd.three
  have m' := bd.inc
  have u := bd.az
  interval_cases a
  · norm_num at m' u
    have t : T ≤ 0.275 := by linarith only [bd.top,u,bad]
    linarith only [bad,bd.ud,bd.slope (c:=0.1) (by linarith only [bd.floor,t]),
      mul_le_mul_of_nonneg_left (show m-1+(2+0.1)*T ≤ 2.7 by linarith only [m',t]) bd.pd.le]
  norm_num at m' u
  have t : T ≤ 0.143 := by linarith only [bd.top,u,bad]
  linarith only [bad,bd.ud,bd.slope (c:=0.05) (by linarith only [bd.floor,t]),
    mul_le_mul_of_nonneg_left (show m-1+(2+0.05)*T ≤ 3.414 by linarith only [m',t]) bd.pd.le]
lemma roof : Q ≤ δ*(((a:ℝ)+0.117+T)^2-((a:ℝ)+0.117)) := by
  linarith only [bd.pal,mul_nonneg (mul_nonneg bd.pd.le (sub_nonneg.mpr bd.inc))
    (show 0 ≤ (a:ℝ)+0.117+m+2*T-1 by linarith only [bd.inc,bd.floor,bd.nt])]
lemma pay : H+z*((a:ℝ)+δ*phi a δ Q T) ≤ Q := by
  linarith only [bd.eq,mul_le_mul_of_nonneg_left bd.fail.le bd.pz.le]
end Board
abbrev State (G : Web V) (X : Finset V) (w l : V → ℝ) (a : ℕ) (δ z : ℝ) :=
  Board δ (∑ i ∈ X,w i*surplus G X w z i) (∑ i ∈ X,w i)
    (lengthCost X w l) z (value G X w a) a
lemma state (d : Span δ) (h : System G X w l δ a) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (ba : 3 ≤ a) (ge : (a:ℝ) ≤ ∑ i ∈ X, w i) (up : (∑ i ∈ X,w i) ≤ (a:ℝ)+1.98*δ)
    (s : Safe G X w l δ a) (pz : 0 < z) (bad : ¬Target G X w l δ a) : State G X w l a δ z := by
  refine ⟨d,ba,ge,up,len_nonneg h.pos.nn h.len,pz,?_,?_,?_,s.1,s.2,lt_of_not_ge bad⟩
  · exact sum_nonneg fun i hi => mul_nonneg (h.pos.nn i hi) (sub_nonneg.mpr (mi i hi))
  · linarith only [Mast.excess G X w a z,show value G X w a =
      energy G X w a + ((∑ i ∈ X,w i)-(a:ℝ)) by rfl]
  rw [unroll]
  linarith only [h.test]
end Forest
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Crown
open Forest Arcs Strong
open Glacier (value)
variable {Q T Q' T' z m H M M' e n : ℝ}
def roof (b : ℕ) (δ T : ℝ) : ℝ :=
  δ*(((b:ℝ)+0.117+T)^2-((b:ℝ)+0.117))
def possible (a : ℕ) (δ z Q T e : ℝ) : Prop :=
  e ≤ δ*unit a Q T*z ∨
    (a:ℝ)*e ≤ δ*Forest.phi a δ Q T ∧
    ∀ b : ℕ, 0 < b → b+2 ≤ a →
      ((a:ℝ)-b)*e ≤ δ*(Forest.phi a δ Q T-Forest.phi b δ (roof b δ T) T)
variable (u : Board δ H m T z Q a)
include u
lemma fee (lc : e ≤ δ*unit a Q T*z) :
    (a:ℝ)*e ≤ δ*Forest.phi a δ Q T := by
  have nn := unit_nn a u.nq u.nt
  have k := mul_nonneg u.pd.le (mul_nonneg (show 0 ≤ 2+1.04*δ+T by linarith only [u.pd,u.nt]) u.nt)
  unfold Forest.phi
  linarith only [mul_le_mul_of_nonneg_left lc (Nat.cast_nonneg a),
    mul_le_mul_of_nonneg_left u.az (mul_nonneg u.pd.le nn),k]
lemma compare (le : b ≤ a) (nq : 0 ≤ Q') (uq : Q' ≤ Q)
    (nt : 0 ≤ T') (lt : T' ≤ T) (h : M' ≤ δ*Forest.phi b δ Q' T') :
    δ*unit a Q T*(Q-Q') < m-(a:ℝ)-M' := by
  have r := unit_inc le nq uq nt lt (lt.trans u.ut)
  have j := mul_le_mul (show 2+1.04*δ+T' ≤ 2+1.04*δ+T by linarith only [lt])
    lt nt (by linarith only [u.nt,u.pd])
  have f := u.fail
  unfold Forest.phi at f h
  linarith only [f,h,mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right r nq) u.pd.le,
    mul_le_mul_of_nonneg_left j u.pd.le]
lemma charge (lc : possible a δ z Q T e) (pb : 0 < b) (le : b+2 ≤ a)
    (nq : 0 ≤ Q') (nt : 0 ≤ T') (lt : T' ≤ T)
    (rq : Q' ≤ roof b δ T) (h : M' ≤ δ*Forest.phi b δ Q' T')
    (ez : e ≤ z) (inc : M' ≤ m-(a:ℝ))
    (q : Q'-M'+((a:ℝ)-b)*(z-e) ≤ Q-(m-(a:ℝ))) :
    ((a:ℝ)-b)*e ≤ m-(a:ℝ)-M' := by
  have n : 0 ≤ (a:ℝ)-b := sub_nonneg.mpr (by exact_mod_cast (show b ≤ a by omega))
  rcases lc with g|g
  · have j := compare u (by omega : b ≤ a) nq
      (by linarith only [q,inc,mul_nonneg n (sub_nonneg.mpr ez)]) nt lt h
    have s := unit_nn a u.nq u.nt
    have su : δ*unit a Q T ≤ 1 := by
      obtain ⟨_,i,_,r,_,t⟩ := prices a
      have h' : unit a Q T ≤ 3 := by
        unfold unit
        linarith only [u.uq,u.ut,i,mul_le_mul_of_nonneg_right r u.nq,
          mul_le_mul_of_nonneg_right t u.nt]
      linarith only [mul_le_mul_of_nonneg_left h' u.pd.le,u.ud]
    by_contra! fail
    linarith only [j,mul_le_mul_of_nonneg_left q (mul_nonneg u.pd.le s),
      mul_le_mul_of_nonneg_left g n,mul_le_mul_of_nonneg_right su (sub_nonneg.mpr fail.le)]
  have t := rise u.toSpan (le_refl b) nq rq nt lt (lt.trans u.ut)
  linarith only [h,g.2 b pb le,u.fail,mul_le_mul_of_nonneg_left t u.pd.le]
omit u in
lemma bound {m Q T T' : ℝ} (d : Cutset.Span δ) (pa : 0 < b)
    (nm : (b:ℝ) ≤ m) (um : m ≤ (b:ℝ)+0.117) (nt : 0 ≤ T') (lt : T' ≤ T)
    (pal : Q ≤ δ*((m+T')^2-m)) : Q ≤ roof b δ T := by
  have f : 1 ≤ (b:ℝ) := by exact_mod_cast pa
  have a : 0 ≤ (b:ℝ)+0.117+m+2*T-1 := by linarith only [f,nm,nt,lt]
  unfold roof
  linarith only [pal,mul_nonneg (mul_nonneg d.pd.le (sub_nonneg.mpr um)) a,
    mul_nonneg (mul_nonneg d.pd.le (sub_nonneg.mpr lt))
      (show 0 ≤ 2*m+T+T' by linarith only [f,nm,nt,lt])]
omit u
theorem wide [Fintype V]
    (ih : ∀ b, b < a → Holds δ b)
    (h : System G X w l δ a) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (ir : Iris.Bound G X w l δ) (mi : ∀ i ∈ X, 1+z ≤ load G X w i)
    (v : State G X w l a δ z) (ne : 0 ≤ e) (ez : e ≤ z)
    (lc : possible a δ z (value G X w a) (lengthCost X w l) e) :
    Wide G X w (1+e) := by
  have safe : Safe G X w l δ a := ⟨v.top,v.start⟩
  have m : (a:ℝ)*e < (∑ i ∈ X,w i)-(a:ℝ) := by
    apply lt_of_le_of_lt _ v.fail
    exact lc.elim (fee v) And.left
  intro I s g
  have sa := h.cap I s g
  have sc := cover_sub G X I
  have n := cap_rest h.cap s g
  have u := drop_set h.pos.nn mi sc sa
  by_contra! hu
  have i : 0 ≤ (I.card:ℝ) := by positivity
  have a' : energy G (X \ cover G X I) w (a-I.card) + (I.card:ℝ)*(z-e) ≤ energy G X w a := by
    linarith only [u,mul_le_mul_of_nonneg_left hu.le
      (show 0 ≤ 1-z by linarith only [v.uz]),mul_nonneg (mul_nonneg v.pz.le ne) i]
  have sum := sum_sdiff (f:=w) sc
  have b := (mul_le_mul_of_nonneg_right (show (I.card:ℝ) ≤ a by exact_mod_cast sa) ne).trans_lt m
  by_cases he : a = I.card
  · rw [he,tsub_self] at n
    rw [empty_cap n,sum_empty,zero_add] at sum
    rw [he] at b
    linarith only [hu,sum,b]
  have pa : 2 ≤ I.card := by
    by_contra! k
    by_cases kk : I.card=0
    · rw [show I.card=0 by omega,Nat.cast_zero,zero_mul] at hu
      exact hu.not_ge (h.pos.nn.mono sc).sum
    obtain ⟨x,rfl⟩ := card_eq_one.mp (show I.card=1 by omega)
    have a : Strong.cover G X {x} = row G X x := by
      ext j
      simp [Strong.cover,row]
    rw [a,card_singleton,Nat.cast_one,one_mul] at hu
    have y := mi x (s (mem_singleton_self _))
    rw [← row_sum] at y
    linarith only [hu,y,ez]
  have sub := sdiff_subset (s:=X) (t:=cover G X I)
  let U := X \ cover G X I
  let k := a-I.card
  have pk : 0 < k := by unfold k; omega
  have ka : k+2 ≤ a := by unfold k; omega
  have c : (k:ℝ) = (a:ℝ)-I.card := Nat.cast_sub sa
  have t : System G U w l δ k :=
    ⟨h.pos.mono sub,fun _ hj => h.len _ (sub hj),n,h.pal.subset sub⟩
  have d := box_subset box sub h.pos.nn
  have ll := len_mono h.pos.nn h.len sub
  have e' : energy G U w k ≤ energy G X w a := by
    unfold U k
    linarith only [a',mul_nonneg i (sub_nonneg.mpr ez)]
  have lb : (k:ℝ) ≤ ∑ i ∈ U,w i := by
    unfold U
    linarith only [sum,b,hu,c]
  have ub : (∑ i ∈ U,w i)-(k:ℝ) ≤ (∑ i ∈ X,w i)-(a:ℝ) := by
    by_contra! h'
    exact (not_le.mpr v.fail) (restore v.toSpan (by omega) safe v.bm (ih k (by omega)) pk t d
      (gap.mono sub) (ir.mono sub) e' ll h'.le)
  have j := ih k (by omega) t d (gap.mono sub) (ir.mono sub) pk lb (by
    unfold Forest.Safe value at *
    constructor <;> linarith only [safe.1,safe.2,e',ll,ub])
  have nt := len_nonneg t.pos.nn t.len
  have roof' := bound v.toSpan pk lb (by linarith only [ub,v.inc]) nt ll
    (Q:=value G U w k) (by rw [unroll];linarith only [t.test])
  have cash := charge v lc pk ka (core_nn t pk lb) nt ll roof' j ez ub (by
    unfold value U k at *
    rw [c]
    linarith only [a'])
  rw [c] at cash
  unfold U at cash
  linarith only [cash,sum,hu,c]
end Crown
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Granite
open Game617 Desk Soft Arcs Savings Track
variable {z ρ q j n l₀ S u α t₀ c r₀ : ℝ}
lemma column (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (qz : D.total ≤ z) (pl : 0 < (∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))
    (np : 0 ≤ ρ)
    (sp : ρ ≤ 1/((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))-1/(1-δ))
    (npay : ρ*(D.total-D.innerMass (part Y t))^2 ≤ D.innerMass (part Y t)) (i : V) :
    deep G Y w t z i + ρ*(holes G (part Y t) D.pay i * holes G (part Y t) D.pay i)
      ≤ holes G (part Y t) (w-D.pay) i := by
  let C := part Y t
  let L := (∑ i ∈ Y\C,w i)-4*D.innerMass C
  let P := holes G C D.pay i
  let J := D.total-D.innerMass C
  have n : 0 ≤ P := sum_nonneg fun _ _ => h.pay_nn _
  have b : P ≤ J := by
    unfold J C
    rw [← h.in_clique]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => h.pay_nn _
  have pL : 0 < L := pl
  have bound : ρ*(P*P) ≤ holes G C (w-D.pay) i := by
    have e : 2*(P/L)*P-(P/L)^2*L-P^2/(1-δ) ≤ holes G C (w-D.pay) i :=
      y (missed G C i) (filter_subset ..) (P/L)
    apply le_trans _ e
    have eq : (P/L)^2*L=P^2/L := by field_simp
    have s : ρ ≤ 1/L-1/(1-δ) := sp
    simp only [div_eq_mul_inv] at eq s ⊢
    linarith only [eq,mul_le_mul_of_nonneg_right s (sq_nonneg P)]
  unfold deep
  rw [front_eq d,← max_add_add_right]
  apply max_le (by rw [zero_add]; exact bound)
  have a : holes G C (main w t) i ≤ holes G C w i :=
    sum_le_sum fun _ hj => main_le d pw (h.sub (mem_filter.mp hj).1)
  have id : holes G C (w-D.pay) i = holes G C w i - P := by
    simp only [P,holes,Pi.sub_apply,sum_sub_distrib]
  change holes G C (main w t) i - z + ρ*(P*P) ≤ holes G C (w-D.pay) i
  have uc : ρ*J^2 ≤ D.innerMass C := npay
  have ad : J+D.innerMass C ≤ z := by unfold J; linarith only [qz]
  linarith only [a,id,b,ad,uc,mul_le_mul_of_nonneg_left (mul_self_le_mul_self n b) np]
lemma extra [Fintype V] (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (qz : D.total ≤ z) (pl : 0 < (∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))
    (np : 0 ≤ ρ)
    (sp : ρ ≤ 1/((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t))-1/(1-δ))
    (npay : ρ*(D.total-D.innerMass (part Y t))^2 ≤ D.innerMass (part Y t))
    (nr : 0 ≤ r₀) (ur : r₀ ≤ 3/2) (up : r₀ ≤ 4*ρ*(D.total-D.innerMass (part Y t))) :
    (D.total-D.innerMass (part Y t))^2+D.innerMass (part Y t)^2+
      r₀*(D.total-D.innerMass (part Y t))*D.innerMass (part Y t) +
      2*D.margin Y w (deep G Y w t z) ≤ D.returned G Y+Arcs.gone G Y (w-D.pay) := by
  let C := part Y t
  have b := collect_scaled h np nr ur up
  have n : 0 ≤ Arcs.gone G (Y\C) (w-D.pay) :=
    sub_nonneg.mpr (sq_upper _ (h.residual.mono sdiff_subset))
  have pr : D.margin Y w (deep G Y w t z) +
      ρ * (∑ i ∈ Y\C,(w-D.pay) i * (holes G C D.pay i * holes G C D.pay i)) ≤
      ∑ i ∈ Y\C,(w-D.pay) i * holes G C (w-D.pay) i := by
    rw [margin,← sum_sdiff h.sub,sum_eq_zero (s:=part Y t) fun i hi => by
      rw [deep_zero d h.cl w (h.total_nn.trans qz) hi,mul_zero],add_zero]
    unfold C
    rw [mul_sum,← sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [← Pi.sub_apply]
    linarith only [mul_le_mul_of_nonneg_left (column h y d pw qz pl np sp npay i)
      (h.residual _ (mem_sdiff.mp hi).1)]
  unfold C at n pr
  linarith only [pr,n,mixed h,tensor_return h,b,gone_increase (G:=G) h.residual h.sub]
structure Info (z q j n l₀ S u : ℝ) : Prop where
  size : j+n=q
  nj : 0 ≤ j
  nn : 0 ≤ n
  row : q ≤ z
  cap : z ≤ 0.202
  sig : 0.94 ≤ S
  cover : j ≤ l₀
  bound : l₀+4*n ≤ 4.001*z
  paid : j^2+n^2 ≤ u
  earn : 0 < l₀ → ∀ ρ, 0 ≤ ρ → ρ ≤ 1/l₀-1/S → ρ*j^2 ≤ n →
    ∀ r : ℝ, 0 ≤ r → r ≤ 3/2 → r ≤ 4*ρ*j → j^2+n^2+r*j*n ≤ u
lemma info [Fintype V] (h : D.Pattern G Y (part Y t) w δ)
    (y : SpreadBound D Y (part Y t) w δ) (d : Cut Y t) (pw : Nonneg Y w)
    (ud : δ ≤ 0.06) (qz : D.total ≤ z) (uz : z ≤ 0.202)
    (sz : (∑ i ∈ Y\part Y t,w i) ≤ 4.001*z) :
    Info z D.total (D.total-D.innerMass (part Y t)) (D.innerMass (part Y t))
      ((∑ i ∈ Y\part Y t,w i)-4*D.innerMass (part Y t)) (1-δ)
      (D.returned G Y + Arcs.gone G Y (w-D.pay)-2*D.margin Y w (deep G Y w t z)) := by
  have nn : 0 ≤ D.innerMass (part Y t) := sum_nonneg (h.away_bounds _).1
  have nj : 0 ≤ D.total-D.innerMass (part Y t) := by
    rw [← h.in_clique]
    exact sum_nonneg fun _ _ => h.pay_nn _
  refine ⟨by ring,nj,nn,qz,uz,by linarith only [ud],by linarith only [h.count],
    by linarith only [sz],?_,?_⟩
  · linarith only [Track.paid h d pw qz]
  intro pl p np sp npay r nr ur up
  linarith only [extra h y d pw qz pl np sp npay nr ur up]
namespace Info
variable (g₀ : Info z q j n l₀ S u)
include g₀
lemma split :
    5*q^2 ≤ 6*u ∨
      ∀ t : ℝ, q^2 ≤ u+(2-8*t)*j*n+4*t^2*l₀*n+4*j^2*n/S := by
  have ps : 0 < S := by linarith only [g₀.sig]
  have ls : l₀ ≤ S := by linarith only [g₀.bound,g₀.nn,g₀.cap,g₀.sig]
  have e : q^2=j^2+n^2+2*j*n := by rw [← g₀.size]; ring
  rcases g₀.nj.eq_or_lt with h|pj
  · subst j
    left; linarith only [g₀.paid,e,sq_nonneg n]
  have pl := pj.trans_le g₀.cover
  let ρ := min (1/l₀-1/S) (n/j^2)
  have np : 0 ≤ ρ := le_min (sub_nonneg.mpr (one_div_le_one_div_of_le pl ls))
    (div_nonneg g₀.nn (sq_nonneg j))
  have more := g₀.earn pl ρ np (min_le_left ..)
    ((le_div_iff₀ (pow_pos pj 2)).mp (min_le_right ..))
  rcases le_total (3/2:ℝ) (4*ρ*j) with t|t
  · left;linarith only [more _ (by norm_num) le_rfl t,e,sq_nonneg (j-n),sq_nonneg q]
  have c := more _ (by positivity) t le_rfl
  rcases le_total (n/j^2) (1/l₀-1/S) with h|h
  · left
    rw [show ρ=n/j^2 from min_eq_right h] at c
    have z0 : (n/j^2)*j^2=n := div_mul_cancel₀ _ (pow_ne_zero _ pj.ne')
    linarith only [c,e,congrArg (· * n) z0,sq_nonneg (j-5*n)]
  right
  rw [show ρ=1/l₀-1/S from min_eq_left h] at c
  intro t
  have hh : (8*t*j-4*t^2*l₀)-4*j^2/S ≤ 4*(1/l₀-1/S)*j*j := by
    field_simp
    linarith only [mul_nonneg ps.le (sq_nonneg (j-t*l₀))]
  have g := mul_le_mul_of_nonneg_right hh g₀.nn
  rw [sub_mul,div_mul_eq_mul_div] at g
  linarith only [c,e,g]
lemma correction (r : ℝ) :
    4*j^2*n/S ≤ 0.86*j*((1-2*r)*n+r^2*q) := by
  have nq : 0 ≤ q := by linarith only [g₀.size,g₀.nj,g₀.nn]
  have b : j*n ≤ q*((1-2*r)*n+r^2*q) := by
    linarith only [sq_nonneg (n-r*q),congrArg (· * n) g₀.size]
  have pos : 0 ≤ (1-2*r)*n+r^2*q := by
    rcases nq.eq_or_lt with e|p
    · have z : n=0 := by linarith only [e,g₀.size,g₀.nj,g₀.nn]
      rw [z,← e];ring_nf;exact le_rfl
    exact nonneg_of_mul_nonneg_right ((mul_nonneg g₀.nj g₀.nn).trans b) p
  apply (div_le_iff₀ (by linarith only [g₀.sig] : 0 < S)).mpr
  have t : 4*q ≤ 0.86*S := by linarith only [g₀.row,g₀.cap,g₀.sig]
  linarith only [mul_le_mul_of_nonneg_left b g₀.nj,
    mul_le_mul_of_nonneg_right t (mul_nonneg g₀.nj pos)]
omit g₀ in
lemma quadratic {A B C x y : ℝ} (p : 0 < A) (t : B^2 ≤ 4*A*C) :
    B*x*y ≤ A*x^2 + C*y^2 := by
  apply le_of_mul_le_mul_left _ p
  linarith only [sq_nonneg (2*A*x-B*y),mul_le_mul_of_nonneg_right t (sq_nonneg y)]
def Check (α c t r : ℝ) : Prop :=
  1/6 ≤ c ∧
  0 < c-0.15-0.86*r^2 ∧
  (2-8*t+0.86*(1-2*r-r^2))^2 ≤
    4*(c-0.15-0.86*r^2)*(2-8*t+16*t^2+0.86*(1-2*r)-(4*t^2*α)^2*5/3)
lemma gain (cut : l₀+4*n ≤ α*z) (price : Check α c t₀ r₀) :
    (1-c)*q^2 ≤ u+0.15*(z^2-q^2) := by
  rcases price with ⟨pc,p,d⟩
  have nq : 0 ≤ q := by linarith only [g₀.size,g₀.nj,g₀.nn]
  rcases g₀.split with h|h
  · linarith only [h,mul_le_mul_of_nonneg_right pc (sq_nonneg q),mul_self_le_mul_self nq g₀.row]
  have f := h t₀
  have corr := g₀.correction r₀
  have jp : j = q-n := by linarith only [g₀.size]
  rw [jp] at f corr
  have v := quadratic (x:=q) (y:=n) p d
  have w : 4*t₀^2*α*z*n ≤ 0.15*z^2+(4*t₀^2*α)^2*5/3*n^2 := by
    linarith only [sq_nonneg (0.3*z-4*t₀^2*α*n)]
  linarith only [v,w,f,corr,mul_le_mul_of_nonneg_left cut
    (mul_nonneg (sq_nonneg t₀) g₀.nn)]
lemma gain_all : 0.628*q^2 ≤ u+0.15*(z^2-q^2) := by
  have h := g₀.gain g₀.bound
    (show Check 4.001 0.372 0.213 0.451 by norm_num [Check])
  linarith only [h]
end Info
end Granite
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Wren
open Infer
variable {a z t e w d T k c s m G L p q x o W γ E P F J h r u B b : ℝ}
def alt (w o : ℝ) := 0.75001-0.5*w+o*(0.24999-0.5*w)
def share (q k t : ℝ) := q*k*(1-t)
def denom (c q k t : ℝ) := c*t + share q k t
def bank (a z e d T c s m G L : ℝ) :=
  (a-1)*(1-s*c)+d*L-d*m*G*T+e*(1+m*z)
def fee (e c k T a z t w d s G x : ℝ) :=
  s*(e*(2*c+T+2*k*x)+a*x*(G*(2*(c*t)+d*(k+T)*x)+(2*c+(k+T)*x)*w))
def profit (a z t e w d T k c s m G L x : ℝ) :=
  (1-d)*G*(bank a z e d T c s m G L+a*(s*x*(2*c-x)+m*z*w))-
    fee e c k T a z t w d s G x
def Works (a z t e w d T k c s m G L p q x o : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ o ∧ o ≤ 1 ∧
  (1-d)*G*(denom c q k t * a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) ≤
    denom c q k t * profit a z t e w d T k c s m G L x
def Table (a z e d T s m G L : ℝ) :=
  0 ≤ s ∧ s ≤ 0.94 ∧ 0 ≤ m ∧
    ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
    ∃ p q x o, Works a z t e w d T (a*z) (1+(1-a)*z) s m G L p q x o
lemma upper (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1) (pq : 0 < q) (uq : q ≤ 1) :
    denom c q k t * ((r+γ*u-w)-P/(q*k)) ≤ share q k t*(1-w)+B ∧
    r+γ*u-w ≤ 0.75001-0.5*w ∧ r+γ*u-w ≤ 1-w := by
  have cap : r ≤ 1-γ*u := by simpa using h₀.cap
  have a := mul_pos pq pk
  have den : 0 ≤ denom c q k t :=
    add_nonneg (mul_nonneg pc.le nt) (mul_nonneg a.le (sub_nonneg.mpr ut))
  rcases le_total (γ*u) 1 with l|l
  · rw [pw,min_eq_right l,add_sub_cancel_right]
    have d₀ := h₀.test (q*k) c a (by linarith only [kc,mul_le_mul_of_nonneg_right uq pk.le]) le_rfl top
    rw [Packet617.denom,mul_div_cancel_left₀ _ pc.ne'] at d₀
    simp only [zero_mul,add_zero] at d₀
    have g : r ≤ 0.75001 - γ*u/2 := by simpa using h₀.large
    exact ⟨d₀,by linarith only [g],cap⟩
  rw [pw,min_eq_left l]
  refine ⟨?_,by linarith only [cap],by linarith only [cap]⟩
  exact (mul_nonpos_of_nonneg_of_nonpos den (by linarith only [cap,div_nonneg np a.le])).trans
    (by simpa using nb)
lemma blend (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1)
    (p0 : 0 ≤ p) (pq : p ≤ q) (q0 : 0 < q) (q1 : q ≤ 1)
    (o0 : 0 ≤ o) (o1 : o ≤ 1) :
    denom c q k t * (k*(r+γ*u-w)-P) ≤
      denom c q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B := by
  obtain ⟨a,h₁,h₂⟩ := upper pc pk kc top np nb h₀ pw nt ut q0 q1
  have dg : 0 ≤ denom c q k t :=
    add_nonneg (mul_nonneg pc.le nt) (mul_nonneg (mul_pos q0 pk).le (sub_nonneg.mpr ut))
  have g : r+γ*u-w ≤ alt w o := by
    unfold alt
    linarith only [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.mpr o1),
      mul_le_mul_of_nonneg_left h₂ o0]
  have y := mul_le_mul_of_nonneg_left a (mul_nonneg pk.le p0)
  have x : k*p*(P/(q*k)) ≤ P := by
    rw [← mul_div_assoc,div_le_iff₀ (mul_pos q0 pk)]
    linarith only [mul_le_mul_of_nonneg_left pq (mul_nonneg pk.le np)]
  linarith only [y,mul_le_mul_of_nonneg_left x dg,mul_le_mul_of_nonneg_left g
    (mul_nonneg dg (mul_nonneg pk.le (sub_nonneg.mpr (pq.trans q1))))]
lemma pos (pc : 0 < c) (pk : 0 < k) (nt : 0 ≤ t) (ut : t ≤ 1) (q0 : 0 < q) :
    0 < denom c q k t := by
  have hp := mul_pos q0 pk
  rcases nt.eq_or_lt with a|a
  · rw [← a,denom,share,mul_zero,zero_add,sub_zero,mul_one];exact hp
  exact add_pos_of_pos_of_nonneg (mul_pos pc a) (mul_nonneg hp.le (sub_nonneg.mpr ut))
lemma Works.apply (v : Works a z t e w d T k c s m G L p q x o)
    (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k b P B F J u h (c*t) r)
    (pw : w = min 1 (γ*u))
    (nt : 0 ≤ t) (ut : t ≤ 1) (ng : 0 ≤ (1-d)*G)
    (nz : 0 ≤ z) (ak : a*z=k) (ze : z*e=B) :
    (1-d)*G*(k*(r+γ*u-w)-P) ≤ z*profit a z t e w d T k c s m G L x := by
  obtain ⟨n,y,a₀,b₀,_,_,e₀,f₀,win⟩ := v
  have b₁ := blend pc pk kc top np nb h₀ pw nt ut n y a₀ b₀ e₀ f₀
  apply le_of_mul_le_mul_left _ (pos pc pk nt ut a₀)
  have h : denom c q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B =
      z*(denom c q k t*a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) := by
    rw [← ak,← ze];ring
  rw [h] at b₁
  linarith only [mul_le_mul_of_nonneg_left win nz,mul_le_mul_of_nonneg_left b₁ ng]
lemma balance (pd : 0 < d) (ud : d < 1) (pg : 0 < G) (ak : a*z=k)
    (cc : 1+(1-a)*z=c) (ze : z*e=d*G*E) :
    (1-d)*G*(d*z*L+(k-z)+d*G*E+
      k*Shell.cost d (d*G) c k T E (s/(1-d)) (m*z) u (c*t) x -
      Shell.bound d (d*G) c k T E (s/(1-d)) (m*z)) =
      z*profit a z t e w d T k c s m G L x -
      k*(d*G*u-w)*(s*x*(2*c+(k+T)*x)-(1-d)*G*m*z) := by
  have he : E = (z*e)/(d*G) := by
    exact (eq_div_iff (mul_pos pd pg).ne').mpr (by rw [ze,mul_comm])
  have ps := sub_pos.mpr ud
  rw [he,← ak,← cc]
  unfold Shell.cost Shell.rate Shell.bound profit bank fee
  field_simp
  ring
theorem Table.claim (v : Table a z e d T s m G L)
    (pd : 0 < d) (ud : d < 1) (pg : 0 < G)
    (wg : 0.94*(2+2*z+T) ≤ (1-d)*G) (nz : 0 ≤ z) (nt : 0 ≤ T)
    (pc : 0 < c) (pk : 0 < k) (kc : k ≤ c) (top : 1-d+F ≤ c)
    (np : 0 ≤ P) (ne : 0 ≤ E)
    (ak : a*z=k) (cc : 1+(1-a)*z=c) (ze : z*e=d*G*E) :
    Shell.Claim d z (d*G) c k b T E P F J (d*z*L) (s/(1-d)) (m*z) := by
  obtain ⟨ns,us,nm,v⟩ := v
  have ps := sub_pos.mpr ud
  have ph := mul_pos ps pg
  refine ⟨div_nonneg ns ps.le,mul_nonneg nm nz,?_⟩
  intro u h f r h₀
  let w := min 1 (d*G*u)
  have nw : 0 ≤ w := le_min zero_le_one (mul_nonneg (mul_pos pd pg).le h₀.length)
  let t := f/c
  have pt : 0 ≤ t := div_nonneg h₀.zero pc.le
  have ut : t ≤ 1 := (div_le_one pc).mpr h₀.full
  obtain ⟨p,q,x,o,win⟩ := v t w pt ut nw (min_le_left _ _)
  rw [ak,cc] at win
  have nx := win.2.2.2.2.1
  have ux := win.2.2.2.2.2.1
  have ft : f=c*t := (mul_div_cancel₀ f pc.ne').symm
  rw [ft] at h₀ ⊢
  have key := win.apply pc pk kc top np (mul_nonneg (mul_pos pd pg).le ne) h₀ rfl
    pt ut ph.le nz ak ze
  have eq := balance (s:=s) (m:=m) (t:=t) (L:=L) (x:=x) (u:=u) (w:=w) (T:=T) pd ud pg ak cc ze
  have ac : c+k=1+z := by linarith only [cc,ak]
  have cap : s*x*(2*c+(k+T)*x)-(1-d)*G*m*z ≤ (1-d)*G := by
    have l : s*x ≤ 0.94 := by linarith only [us,mul_le_mul_of_nonneg_left ux ns]
    have u : 2*c+(k+T)*x ≤ 2+2*z+T := by
      linarith only [ac,pk,mul_le_mul_of_nonneg_left ux (add_nonneg pk.le nt)]
    linarith only [wg,mul_le_mul l u (by positivity) (by norm_num),
      mul_nonneg (mul_nonneg ph.le nm) nz]
  refine ⟨x,nx,ux,?_⟩
  apply le_of_mul_le_mul_left _ ph
  linarith only [key,eq,mul_le_mul_of_nonneg_left cap
    (mul_nonneg pk.le (sub_nonneg.mpr (show w ≤ d*G*u from min_le_right _ _)))]
end Wren
end
end Packet617
namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section
def skip0 (Reg : ℕ) (B : Block 7) : Bool :=
  let b := 57
  let a0 := IntWord.const 0
  let a1 := IntWord.const 513
  let a2 := IntWord.const 3
  let a3 := IntWord.const Reg
  let a4 := IntWord.const 1
  let a5 := a3.times a4
  let a6 := a2.times (IntWord.const 100000)
  let a7 := a6.plus a5
  let a8 := IntWord.aff b 2 (B 1).1 (B 1).2
  let a9 := a7.times a8
  let a10 := a1.times (IntWord.const 20000000)
  let a11 := a10.bump b 2
  let a12 := a11.minus a9
  let a13 := IntWord.const 153
  let a14 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a15 := a13.times a14
  let a16 := a12.bump b 1
  let a17 := a15.times (IntWord.const 1000)
  let a18 := a17.bump b 2
  let a19 := a16.minus a18
  let a20 := a0.times (IntWord.const 10000000000)
  let a21 := a20.bump b 2
  let a22 := a21.bump b 1
  let a23 := a22.minus a19
  let a24 := IntWord.const 1
  let a25 := a23.times (IntWord.const 10000)
  let a26 := a24.bump b 2
  let a27 := a26.bump b 1
  let a28 := a25.minus a27
  IntWord.pass b 4 a28
def skip0_ok (Reg : ℕ) : Proves 7 100000 (skip0 Reg) (fun u => 0 ≤ 0-(1.026-(3+↑(Reg)*0.00001)*u 1-1.53*u 6)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![4,2,2,2,2,2,1]
  let b := 57
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p4 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p5 := p3.mul p4
  have p6 := p2.scale 100000
  have p7 := p6.add p5 (by decide +kernel)
  have p8 := hr 1
  have p9 := p7.mul p8
  have p10 := p1.scale 20000000
  have p11 := p10.lift 1
  have p12 := p11.sub p9 (by decide +kernel)
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p14 := hr 6
  have p15 := p13.mul p14
  have p16 := p12.lift 6
  have p17 := p15.scale 1000
  have p18 := p17.lift 1
  have p19 := p16.sub p18 (by decide +kernel)
  have p20 := p0.scale 10000000000
  have p21 := p20.lift 1
  have p22 := p21.lift 6
  have p23 := p22.sub p19 (by decide +kernel)
  have p24 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p25 := p23.scale 10000
  have p26 := p24.lift 1
  have p27 := p26.lift 6
  have p28 := p25.sub p27 (by decide +kernel)
  refine p28.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def skip1 (Reg : ℕ) (B : Block 7) : Bool :=
  let b := 85
  let a0 := IntWord.const 0
  let a1 := IntWord.const 1
  let a2 := IntWord.const Reg
  let a3 := IntWord.const 1
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 100000)
  let a6 := a5.minus a4
  let a7 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a8 := IntWord.const 3117
  let a9 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a10 := a8.times (IntWord.const 100)
  let a11 := a10.bump b 1
  let a12 := a11.plus a9
  let a13 := a12.times a12
  let a14 := a8.times (IntWord.const 10000000)
  let a15 := a14.bump b 1
  let a16 := a15.bump b 1
  let a17 := a13.minus a16
  let a18 := a7.times a17
  let a19 := IntWord.const 3
  let a20 := IntWord.aff b 6 (B 1).1 (B 1).2
  let a21 := a19.times a20
  let a22 := a18.bump b 6
  let a23 := a21.times (IntWord.const 10000000000)
  let a24 := a23.bump b 3
  let a25 := a24.bump b 1
  let a26 := a25.bump b 1
  let a27 := a22.minus a26
  let a28 := a6.times a27
  let a29 := a0.times (IntWord.const 100000000000000000000)
  let a30 := a29.bump b 6
  let a31 := a30.bump b 3
  let a32 := a31.bump b 1
  let a33 := a32.bump b 1
  let a34 := a33.minus a28
  let a35 := IntWord.const 1
  let a36 := a35.times (IntWord.const 1000000)
  let a37 := a36.bump b 6
  let a38 := a37.bump b 3
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a34.minus a40
  IntWord.pass b 12 a41
def skip1_ok (Reg : ℕ) : Proves 7 100000 (skip1 Reg) (fun u => 0 ≤ 0-(1-↑(Reg)*0.00001)*(u 5*((3.117+u 6)*(3.117+u 6)-3.117)-3*u 1)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![12,6,6,6,6,3,1]
  let b := 85
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p4 := p2.mul p3
  have p5 := p1.scale 100000
  have p6 := p5.sub p4 (by decide +kernel)
  have p7 := hr 5
  have p8 := QR.atom (x:=t) (s:=s) (b:=b) 3117 1000 3.117 (by norm_num)
  have p9 := hr 6
  have p10 := p8.scale 100
  have p11 := p10.lift 6
  have p12 := p11.add p9 (by decide +kernel)
  have p13 := p12.mul p12
  have p14 := p8.scale 10000000
  have p15 := p14.lift 6
  have p16 := p15.lift 6
  have p17 := p13.sub p16 (by decide +kernel)
  have p18 := p7.mul p17
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p20 := hr 1
  have p21 := p19.mul p20
  have p22 := p18.lift 1
  have p23 := p21.scale 10000000000
  have p24 := p23.lift 5
  have p25 := p24.lift 6
  have p26 := p25.lift 6
  have p27 := p22.sub p26 (by decide +kernel)
  have p28 := p6.mul p27
  have p29 := p0.scale 100000000000000000000
  have p30 := p29.lift 1
  have p31 := p30.lift 5
  have p32 := p31.lift 6
  have p33 := p32.lift 6
  have p34 := p33.sub p28 (by decide +kernel)
  have p35 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p36 := p35.scale 1000000
  have p37 := p36.lift 1
  have p38 := p37.lift 5
  have p39 := p38.lift 6
  have p40 := p39.lift 6
  have p41 := p34.sub p40 (by decide +kernel)
  refine p41.yes (m:=12) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=6) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def skip2 (B : Block 7) : Bool :=
  let b := 53
  let a0 := IntWord.const 0
  let a1 := IntWord.const 1
  let a2 := IntWord.const 24999
  let a3 := IntWord.aff b 2 (B 0).1 (B 0).2
  let a4 := a2.times a3
  let a5 := a1.times (IntWord.const 10000000000)
  let a6 := a5.bump b 2
  let a7 := a6.minus a4
  let a8 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a9 := a7.bump b 1
  let a10 := a8.times (IntWord.const 100000)
  let a11 := a10.bump b 2
  let a12 := a9.minus a11
  let a13 := a0.times (IntWord.const 10000000000)
  let a14 := a13.bump b 2
  let a15 := a14.bump b 1
  let a16 := a15.minus a12
  let a17 := IntWord.const 1
  let a18 := a16.times (IntWord.const 10000)
  let a19 := a17.bump b 2
  let a20 := a19.bump b 1
  let a21 := a18.minus a20
  IntWord.pass b 4 a21
def skip2_ok : Proves 7 100000 skip2 (fun u => 0 ≤ 0-(1-0.24999*u 0-u 3)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![2,2,2,1,1,1,1]
  let b := 53
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p3 := hr 0
  have p4 := p2.mul p3
  have p5 := p1.scale 10000000000
  have p6 := p5.lift 0
  have p7 := p6.sub p4 (by decide +kernel)
  have p8 := hr 3
  have p9 := p7.lift 3
  have p10 := p8.scale 100000
  have p11 := p10.lift 0
  have p12 := p9.sub p11 (by decide +kernel)
  have p13 := p0.scale 10000000000
  have p14 := p13.lift 0
  have p15 := p14.lift 3
  have p16 := p15.sub p12 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p18 := p16.scale 10000
  have p19 := p17.lift 0
  have p20 := p19.lift 3
  have p21 := p18.sub p20 (by decide +kernel)
  refine p21.yes (m:=4) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def skip3 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 86
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a2 := IntWord.const 2
  let a3 := IntWord.const 26
  let a4 := a3.times a1
  let a5 := a2.times (IntWord.const 2500000)
  let a6 := a5.bump b 3
  let a7 := a6.plus a4
  let a8 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a9 := a7.bump b 1
  let a10 := a8.times (IntWord.const 25)
  let a11 := a10.bump b 3
  let a12 := a9.plus a11
  let a13 := IntWord.const Gz
  let a14 := IntWord.const 1
  let a15 := a13.times a14
  let a16 := IntWord.aff b 18 (B 1).1 (B 1).2
  let a17 := a15.times a16
  let a18 := a12.times (IntWord.const 4000)
  let a19 := a18.bump b 18
  let a20 := a17.bump b 3
  let a21 := a20.bump b 1
  let a22 := a19.plus a21
  let a23 := a1.times a22
  let a24 := a23.times a8
  let a25 := IntWord.aff b 9 (B 3).1 (B 3).2
  let a26 := a16.times a25
  let a27 := a24.bump b 9
  let a28 := a26.times (IntWord.const 10000000000)
  let a29 := a28.bump b 3
  let a30 := a29.bump b 3
  let a31 := a30.bump b 1
  let a32 := a31.bump b 1
  let a33 := a27.minus a32
  let a34 := a0.times (IntWord.const 100000000000000000000)
  let a35 := a34.bump b 18
  let a36 := a35.bump b 9
  let a37 := a36.bump b 3
  let a38 := a37.bump b 3
  let a39 := a38.bump b 1
  let a40 := a39.bump b 1
  let a41 := a40.minus a33
  let a42 := IntWord.const 1
  let a43 := a42.times (IntWord.const 1000000)
  let a44 := a43.bump b 18
  let a45 := a44.bump b 9
  let a46 := a45.bump b 3
  let a47 := a46.bump b 3
  let a48 := a47.bump b 1
  let a49 := a48.bump b 1
  let a50 := a41.minus a49
  IntWord.pass b 36 a50
def skip3_ok (Gz : ℕ) : Proves 7 100000 (skip3 Gz) (fun u => 0 ≤ 0-(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6-u 1*u 3)-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![36,18,18,9,9,3,1]
  let b := 86
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 5
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p4 := p3.mul p1
  have p5 := p2.scale 2500000
  have p6 := p5.lift 5
  have p7 := p6.add p4 (by decide +kernel)
  have p8 := hr 6
  have p9 := p7.lift 6
  have p10 := p8.scale 25
  have p11 := p10.lift 5
  have p12 := p9.add p11 (by decide +kernel)
  have p13 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p14 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p15 := p13.mul p14
  have p16 := hr 1
  have p17 := p15.mul p16
  have p18 := p12.scale 4000
  have p19 := p18.lift 1
  have p20 := p17.lift 5
  have p21 := p20.lift 6
  have p22 := p19.add p21 (by decide +kernel)
  have p23 := p1.mul p22
  have p24 := p23.mul p8
  have p25 := hr 3
  have p26 := p16.mul p25
  have p27 := p24.lift 3
  have p28 := p26.scale 10000000000
  have p29 := p28.lift 5
  have p30 := p29.lift 5
  have p31 := p30.lift 6
  have p32 := p31.lift 6
  have p33 := p27.sub p32 (by decide +kernel)
  have p34 := p0.scale 100000000000000000000
  have p35 := p34.lift 1
  have p36 := p35.lift 3
  have p37 := p36.lift 5
  have p38 := p37.lift 5
  have p39 := p38.lift 6
  have p40 := p39.lift 6
  have p41 := p40.sub p33 (by decide +kernel)
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p43 := p42.scale 1000000
  have p44 := p43.lift 1
  have p45 := p44.lift 3
  have p46 := p45.lift 5
  have p47 := p46.lift 5
  have p48 := p47.lift 6
  have p49 := p48.lift 6
  have p50 := p41.sub p49 (by decide +kernel)
  refine p50.yes (m:=36) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=36) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=18) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=9) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def skip4 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 108
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 16 (B 1).1 (B 1).2
  let a2 := IntWord.aff b 8 (B 3).1 (B 3).2
  let a3 := a1.times a2
  let a4 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a4
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 2
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 2
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := a18.times a1
  let a20 := a15.times (IntWord.const 4000)
  let a21 := a20.bump b 16
  let a22 := a19.bump b 2
  let a23 := a22.bump b 1
  let a24 := a21.plus a23
  let a25 := a4.times a24
  let a26 := IntWord.const 1
  let a27 := IntWord.aff b 48 (B 0).1 (B 0).2
  let a28 := a26.times (IntWord.const 100000)
  let a29 := a28.bump b 48
  let a30 := a29.minus a27
  let a31 := a30.times a1
  let a32 := a4.times (IntWord.const 100000)
  let a33 := a32.bump b 48
  let a34 := a33.bump b 16
  let a35 := a31.bump b 2
  let a36 := a34.plus a35
  let a37 := a25.times a36
  let a38 := a3.times (IntWord.const 1000000000000000)
  let a39 := a38.bump b 48
  let a40 := a39.bump b 16
  let a41 := a40.bump b 2
  let a42 := a41.bump b 2
  let a43 := a42.bump b 2
  let a44 := a43.bump b 1
  let a45 := a37.bump b 8
  let a46 := a44.minus a45
  let a47 := a0.times (IntWord.const 10000000000000000000000000)
  let a48 := a47.bump b 48
  let a49 := a48.bump b 16
  let a50 := a49.bump b 16
  let a51 := a50.bump b 8
  let a52 := a51.bump b 2
  let a53 := a52.bump b 2
  let a54 := a53.bump b 2
  let a55 := a54.bump b 1
  let a56 := a55.minus a46
  let a57 := IntWord.const 1
  let a58 := a57.times (IntWord.const 100000000000)
  let a59 := a58.bump b 48
  let a60 := a59.bump b 16
  let a61 := a60.bump b 16
  let a62 := a61.bump b 8
  let a63 := a62.bump b 2
  let a64 := a63.bump b 2
  let a65 := a64.bump b 2
  let a66 := a65.bump b 1
  let a67 := a56.minus a66
  IntWord.pass b 96 a67
def skip4_ok (Gz : ℕ) : Proves 7 100000 (skip4 Gz) (fun u => 0 ≤ 0-(u 1*u 3-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(u 5+(1-u 0)*u 1))-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![48,16,16,8,8,2,1]
  let b := 108
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 1
  have p2 := hr 3
  have p3 := p1.mul p2
  have p4 := hr 5
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p4
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := p18.mul p1
  have p20 := p15.scale 4000
  have p21 := p20.lift 1
  have p22 := p19.lift 5
  have p23 := p22.lift 6
  have p24 := p21.add p23 (by decide +kernel)
  have p25 := p4.mul p24
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p27 := hr 0
  have p28 := p26.scale 100000
  have p29 := p28.lift 0
  have p30 := p29.sub p27 (by decide +kernel)
  have p31 := p30.mul p1
  have p32 := p4.scale 100000
  have p33 := p32.lift 0
  have p34 := p33.lift 1
  have p35 := p31.lift 5
  have p36 := p34.add p35 (by decide +kernel)
  have p37 := p25.mul p36
  have p38 := p3.scale 1000000000000000
  have p39 := p38.lift 0
  have p40 := p39.lift 1
  have p41 := p40.lift 5
  have p42 := p41.lift 5
  have p43 := p42.lift 5
  have p44 := p43.lift 6
  have p45 := p37.lift 3
  have p46 := p44.sub p45 (by decide +kernel)
  have p47 := p0.scale 10000000000000000000000000
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 1
  have p51 := p50.lift 3
  have p52 := p51.lift 5
  have p53 := p52.lift 5
  have p54 := p53.lift 5
  have p55 := p54.lift 6
  have p56 := p55.sub p46 (by decide +kernel)
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p58 := p57.scale 100000000000
  have p59 := p58.lift 0
  have p60 := p59.lift 1
  have p61 := p60.lift 1
  have p62 := p61.lift 3
  have p63 := p62.lift 5
  have p64 := p63.lift 5
  have p65 := p64.lift 5
  have p66 := p65.lift 6
  have p67 := p56.sub p66 (by decide +kernel)
  refine p67.yes (m:=96) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def skip5 (Gz : ℕ) (B : Block 7) : Bool :=
  let b := 66
  let a0 := IntWord.const 0
  let a1 := IntWord.aff b 4 (B 3).1 (B 3).2
  let a2 := IntWord.const 26
  let a3 := IntWord.aff b 2 (B 5).1 (B 5).2
  let a4 := a2.times a3
  let a5 := IntWord.const 2
  let a6 := a5.times (IntWord.const 2500000)
  let a7 := a6.bump b 2
  let a8 := a4.plus a7
  let a9 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a10 := a8.bump b 1
  let a11 := a9.times (IntWord.const 25)
  let a12 := a11.bump b 2
  let a13 := a10.plus a12
  let a14 := a1.times a13
  let a15 := a7.plus a4
  let a16 := a15.bump b 1
  let a17 := a16.plus a12
  let a18 := IntWord.const Gz
  let a19 := IntWord.const 1
  let a20 := a18.times a19
  let a21 := IntWord.aff b 8 (B 1).1 (B 1).2
  let a22 := a20.times a21
  let a23 := a17.times (IntWord.const 4000)
  let a24 := a23.bump b 8
  let a25 := a22.bump b 2
  let a26 := a25.bump b 1
  let a27 := a24.plus a26
  let a28 := IntWord.const 1
  let a29 := IntWord.aff b 16 (B 0).1 (B 0).2
  let a30 := a28.times (IntWord.const 100000)
  let a31 := a30.bump b 16
  let a32 := a31.minus a29
  let a33 := a27.times a32
  let a34 := a14.times (IntWord.const 4000)
  let a35 := a34.bump b 16
  let a36 := a35.bump b 8
  let a37 := a33.bump b 4
  let a38 := a36.minus a37
  let a39 := a0.times (IntWord.const 1000000000000000)
  let a40 := a39.bump b 16
  let a41 := a40.bump b 8
  let a42 := a41.bump b 4
  let a43 := a42.bump b 2
  let a44 := a43.bump b 1
  let a45 := a44.minus a38
  let a46 := IntWord.const 1
  let a47 := a46.times (IntWord.const 10)
  let a48 := a47.bump b 16
  let a49 := a48.bump b 8
  let a50 := a49.bump b 4
  let a51 := a50.bump b 2
  let a52 := a51.bump b 1
  let a53 := a45.minus a52
  IntWord.pass b 32 a53
def skip5_ok (Gz : ℕ) : Proves 7 100000 (skip5 Gz) (fun u => 0 ≤ 0-(u 3*(1.04*u 5+2+u 6)-(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))-0.00000000000001) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![16,8,8,4,4,2,1]
  let b := 66
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 0 1 0 (by norm_num)
  have p1 := hr 3
  have p2 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p3 := hr 5
  have p4 := p2.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := p5.scale 2500000
  have p7 := p6.lift 5
  have p8 := p4.add p7 (by decide +kernel)
  have p9 := hr 6
  have p10 := p8.lift 6
  have p11 := p9.scale 25
  have p12 := p11.lift 5
  have p13 := p10.add p12 (by decide +kernel)
  have p14 := p1.mul p13
  have p15 := p7.add p4 (by decide +kernel)
  have p16 := p15.lift 6
  have p17 := p16.add p12 (by decide +kernel)
  have p18 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p19 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p20 := p18.mul p19
  have p21 := hr 1
  have p22 := p20.mul p21
  have p23 := p17.scale 4000
  have p24 := p23.lift 1
  have p25 := p22.lift 5
  have p26 := p25.lift 6
  have p27 := p24.add p26 (by decide +kernel)
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p29 := hr 0
  have p30 := p28.scale 100000
  have p31 := p30.lift 0
  have p32 := p31.sub p29 (by decide +kernel)
  have p33 := p27.mul p32
  have p34 := p14.scale 4000
  have p35 := p34.lift 0
  have p36 := p35.lift 1
  have p37 := p33.lift 3
  have p38 := p36.sub p37 (by decide +kernel)
  have p39 := p0.scale 1000000000000000
  have p40 := p39.lift 0
  have p41 := p40.lift 1
  have p42 := p41.lift 3
  have p43 := p42.lift 5
  have p44 := p43.lift 6
  have p45 := p44.sub p38 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000000000000 0.00000000000001 (by norm_num)
  have p47 := p46.scale 10
  have p48 := p47.lift 0
  have p49 := p48.lift 1
  have p50 := p49.lift 3
  have p51 := p50.lift 5
  have p52 := p51.lift 6
  have p53 := p45.sub p52 (by decide +kernel)
  refine p53.yes (m:=32) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=16) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=8) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=2) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def wing (Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8 : ℕ) (B : Block 7) : Bool :=
  let b := 277
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 4 (B 5).1 (B 5).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 4
  let a4 := a3.minus a1
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a1
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 4
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 4
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := IntWord.aff b 360 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a15.times (IntWord.const 4000)
  let a22 := a21.bump b 360
  let a23 := a20.bump b 4
  let a24 := a23.bump b 1
  let a25 := a22.plus a24
  let a26 := a4.times a25
  let a27 := IntWord.aff b 1440 (B 0).1 (B 0).2
  let a28 := a2.bump b 1440
  let a29 := a28.minus a27
  let a30 := a29.times a19
  let a31 := a0.times (IntWord.const 10000000000)
  let a32 := a31.bump b 1440
  let a33 := a32.bump b 360
  let a34 := a33.plus a30
  let a35 := IntWord.aff b 120 (B 2).1 (B 2).2
  let a36 := a34.times a35
  let a37 := IntWord.const q0
  let a38 := a37.times a17
  let a39 := a27.times a19
  let a40 := a38.times a39
  let a41 := a2.bump b 120
  let a42 := a41.minus a35
  let a43 := a40.times a42
  let a44 := a36.times (IntWord.const 100000)
  let a45 := a44.plus a43
  let a46 := a27.minus a28
  let a47 := IntWord.const S0
  let a48 := a47.times a17
  let a49 := a48.times a34
  let a50 := a0.times (IntWord.const 1000000000000000)
  let a51 := a50.bump b 1440
  let a52 := a51.bump b 360
  let a53 := a52.minus a49
  let a54 := a46.times a53
  let a55 := IntWord.const P0
  let a56 := a55.times a17
  let a57 := IntWord.const PT
  let a58 := a57.times a17
  let a59 := a58.times a11
  let a60 := a56.times (IntWord.const 100000)
  let a61 := a60.bump b 1
  let a62 := a61.plus a59
  let a63 := IntWord.const PZ
  let a64 := a63.times a17
  let a65 := a64.times a19
  let a66 := a62.bump b 360
  let a67 := a65.bump b 1
  let a68 := a66.plus a67
  let a69 := a1.times a68
  let a70 := a54.bump b 4
  let a71 := a70.bump b 1
  let a72 := a69.times (IntWord.const 100000)
  let a73 := a72.bump b 1440
  let a74 := a73.bump b 1440
  let a75 := a71.plus a74
  let a76 := IntWord.const M0
  let a77 := a76.times a17
  let a78 := IntWord.const M1
  let a79 := a78.times a17
  let a80 := IntWord.aff b 40 (B 3).1 (B 3).2
  let a81 := a79.times a80
  let a82 := a77.times (IntWord.const 100000)
  let a83 := a82.bump b 40
  let a84 := a83.plus a81
  let a85 := a1.times a84
  let a86 := a85.times a25
  let a87 := a86.times a11
  let a88 := a75.times (IntWord.const 10000000000)
  let a89 := a88.bump b 40
  let a90 := a89.bump b 4
  let a91 := a90.bump b 1
  let a92 := a87.bump b 1440
  let a93 := a92.bump b 1440
  let a94 := a91.minus a93
  let a95 := a84.times a19
  let a96 := a50.bump b 360
  let a97 := a96.bump b 40
  let a98 := a97.plus a95
  let a99 := a80.times a98
  let a100 := a94.bump b 40
  let a101 := a99.times (IntWord.const 10000000000)
  let a102 := a101.bump b 1440
  let a103 := a102.bump b 1440
  let a104 := a103.bump b 4
  let a105 := a104.bump b 4
  let a106 := a105.bump b 1
  let a107 := a106.bump b 1
  let a108 := a100.plus a107
  let a109 := IntWord.const l0
  let a110 := a109.times a17
  let a111 := a48.times a110
  let a112 := a5.times a34
  let a113 := a110.times (IntWord.const 100000)
  let a114 := a113.bump b 1440
  let a115 := a114.bump b 360
  let a116 := a112.minus a115
  let a117 := a111.times a116
  let a118 := IntWord.aff b 20 (B 4).1 (B 4).2
  let a119 := a95.times a118
  let a120 := a117.bump b 40
  let a121 := a120.bump b 20
  let a122 := a119.bump b 1440
  let a123 := a121.plus a122
  let a124 := IntWord.const Pval
  let a125 := a124.times a17
  let a126 := a2.minus a125
  let a127 := IntWord.const 75001
  let a128 := IntWord.const 1
  let a129 := a128.times a118
  let a130 := a127.times (IntWord.const 2)
  let a131 := a130.bump b 20
  let a132 := a131.minus a129
  let a133 := IntWord.const o0
  let a134 := a133.times a17
  let a135 := IntWord.const 24999
  let a136 := a135.times (IntWord.const 2)
  let a137 := a136.bump b 20
  let a138 := a137.minus a129
  let a139 := a134.times a138
  let a140 := a132.times (IntWord.const 100000)
  let a141 := a140.plus a139
  let a142 := a126.times a141
  let a143 := a142.times (IntWord.const 50000)
  let a144 := a143.bump b 1440
  let a145 := a144.bump b 360
  let a146 := a145.bump b 40
  let a147 := a123.minus a146
  let a148 := a27.times a147
  let a149 := a108.bump b 20
  let a150 := a148.times (IntWord.const 100000)
  let a151 := a150.bump b 40
  let a152 := a151.bump b 4
  let a153 := a152.bump b 4
  let a154 := a153.bump b 1
  let a155 := a154.bump b 1
  let a156 := a149.plus a155
  let a157 := a45.times a156
  let a158 := a27.times a125
  let a159 := a158.times a43
  let a160 := a2.bump b 20
  let a161 := a160.minus a118
  let a162 := a159.times a161
  let a163 := a162.times (IntWord.const 1000000000000000)
  let a164 := a163.bump b 1440
  let a165 := a164.bump b 360
  let a166 := a165.bump b 40
  let a167 := a166.bump b 40
  let a168 := a167.bump b 4
  let a169 := a168.bump b 4
  let a170 := a169.bump b 1
  let a171 := a170.bump b 1
  let a172 := a157.minus a171
  let a173 := a125.times a39
  let a174 := a173.times a80
  let a175 := a174.times (IntWord.const 1000000000000000000000000000000)
  let a176 := a175.bump b 1440
  let a177 := a176.bump b 1440
  let a178 := a177.bump b 360
  let a179 := a178.bump b 120
  let a180 := a179.bump b 40
  let a181 := a180.bump b 20
  let a182 := a181.bump b 4
  let a183 := a182.bump b 4
  let a184 := a183.bump b 1
  let a185 := a184.bump b 1
  let a186 := a172.minus a185
  let a187 := a26.times a186
  let a188 := a112.bump b 1
  let a189 := a11.times (IntWord.const 100000)
  let a190 := a189.bump b 1440
  let a191 := a190.bump b 360
  let a192 := a188.plus a191
  let a193 := a5.times a39
  let a194 := a193.times a110
  let a195 := a192.times (IntWord.const 100000)
  let a196 := a194.bump b 1
  let a197 := a195.plus a196
  let a198 := a80.times a197
  let a199 := a27.times a110
  let a200 := a5.times a36
  let a201 := a39.bump b 1
  let a202 := a201.plus a191
  let a203 := a1.times a202
  let a204 := a203.times a110
  let a205 := a200.times (IntWord.const 100000)
  let a206 := a205.bump b 4
  let a207 := a206.bump b 1
  let a208 := a204.bump b 120
  let a209 := a207.plus a208
  let a210 := a25.times a209
  let a211 := a202.times a110
  let a212 := a112.times (IntWord.const 100000)
  let a213 := a212.bump b 1
  let a214 := a213.plus a211
  let a215 := a214.times a118
  let a216 := a210.bump b 20
  let a217 := a215.times (IntWord.const 10000000000)
  let a218 := a217.bump b 360
  let a219 := a218.bump b 120
  let a220 := a219.bump b 4
  let a221 := a220.bump b 4
  let a222 := a221.bump b 1
  let a223 := a216.plus a222
  let a224 := a199.times a223
  let a225 := a198.times (IntWord.const 100000000000000000000)
  let a226 := a225.bump b 1440
  let a227 := a226.bump b 360
  let a228 := a227.bump b 120
  let a229 := a228.bump b 20
  let a230 := a229.bump b 4
  let a231 := a230.bump b 4
  let a232 := a231.bump b 1
  let a233 := a224.bump b 40
  let a234 := a232.plus a233
  let a235 := a48.times a234
  let a236 := IntWord.const I0
  let a237 := a236.times a17
  let a238 := a135.times a27
  let a239 := a32.minus a238
  let a240 := a239.bump b 40
  let a241 := a80.times (IntWord.const 100000)
  let a242 := a241.bump b 1440
  let a243 := a240.minus a242
  let a244 := a237.times a243
  let a245 := IntWord.const I1
  let a246 := a245.times a17
  let a247 := a1.times a25
  let a248 := a247.times a11
  let a249 := a19.times a80
  let a250 := a248.bump b 40
  let a251 := a249.times (IntWord.const 10000000000)
  let a252 := a251.bump b 4
  let a253 := a252.bump b 4
  let a254 := a253.bump b 1
  let a255 := a254.bump b 1
  let a256 := a250.minus a255
  let a257 := a246.times a256
  let a258 := a244.times (IntWord.const 10000000000)
  let a259 := a258.bump b 360
  let a260 := a259.bump b 4
  let a261 := a260.bump b 4
  let a262 := a261.bump b 1
  let a263 := a262.bump b 1
  let a264 := a257.bump b 1440
  let a265 := a263.plus a264
  let a266 := IntWord.const I2
  let a267 := a266.times a17
  let a268 := a1.times (IntWord.const 100000)
  let a269 := a268.bump b 1440
  let a270 := a269.bump b 360
  let a271 := a30.bump b 4
  let a272 := a270.plus a271
  let a273 := a247.times a272
  let a274 := a249.times (IntWord.const 1000000000000000)
  let a275 := a274.bump b 1440
  let a276 := a275.bump b 360
  let a277 := a276.bump b 4
  let a278 := a277.bump b 4
  let a279 := a278.bump b 4
  let a280 := a279.bump b 1
  let a281 := a273.bump b 40
  let a282 := a280.minus a281
  let a283 := a267.times a282
  let a284 := a265.times (IntWord.const 100000)
  let a285 := a284.bump b 360
  let a286 := a285.bump b 4
  let a287 := a283.bump b 1
  let a288 := a286.plus a287
  let a289 := IntWord.const I3
  let a290 := a289.times a17
  let a291 := a7.plus a9
  let a292 := a291.bump b 1
  let a293 := a292.plus a14
  let a294 := a80.times a293
  let a295 := a25.times a29
  let a296 := a294.times (IntWord.const 4000)
  let a297 := a296.bump b 1440
  let a298 := a297.bump b 360
  let a299 := a295.bump b 40
  let a300 := a298.minus a299
  let a301 := a290.times a300
  let a302 := a301.times (IntWord.const 10000000000)
  let a303 := a302.bump b 360
  let a304 := a303.bump b 4
  let a305 := a304.bump b 4
  let a306 := a305.bump b 1
  let a307 := a288.plus a306
  let a308 := IntWord.const I4
  let a309 := a308.times a17
  let a310 := a247.times a291
  let a311 := a19.times (IntWord.const 25000000000000000)
  let a312 := a311.bump b 4
  let a313 := a312.bump b 4
  let a314 := a313.bump b 4
  let a315 := a314.bump b 1
  let a316 := a310.plus a315
  let a317 := a80.times a316
  let a318 := a247.times a25
  let a319 := a318.times a29
  let a320 := a317.times (IntWord.const 4000)
  let a321 := a320.bump b 1440
  let a322 := a321.bump b 360
  let a323 := a322.bump b 1
  let a324 := a319.bump b 40
  let a325 := a323.minus a324
  let a326 := a309.times a325
  let a327 := a307.times (IntWord.const 100000)
  let a328 := a327.plus a326
  let a329 := IntWord.const I5
  let a330 := a329.times a17
  let a331 := IntWord.const 513
  let a332 := IntWord.const 3
  let a333 := IntWord.const Reg
  let a334 := a333.times a17
  let a335 := a332.times (IntWord.const 100000)
  let a336 := a335.plus a334
  let a337 := a336.times a19
  let a338 := a331.times (IntWord.const 20000000)
  let a339 := a338.bump b 360
  let a340 := a339.minus a337
  let a341 := IntWord.const 153
  let a342 := a341.times a11
  let a343 := a340.bump b 1
  let a344 := a342.times (IntWord.const 1000)
  let a345 := a344.bump b 360
  let a346 := a343.minus a345
  let a347 := a330.times a346
  let a348 := a347.times (IntWord.const 100000000000000000000)
  let a349 := a348.bump b 1440
  let a350 := a349.bump b 360
  let a351 := a350.bump b 40
  let a352 := a351.bump b 4
  let a353 := a352.bump b 4
  let a354 := a353.bump b 4
  let a355 := a354.bump b 1
  let a356 := a328.plus a355
  let a357 := IntWord.const I6
  let a358 := a357.times a17
  let a359 := a2.minus a334
  let a360 := IntWord.const 3117
  let a361 := a360.times (IntWord.const 100)
  let a362 := a361.bump b 1
  let a363 := a362.plus a11
  let a364 := a363.times a363
  let a365 := a360.times (IntWord.const 10000000)
  let a366 := a365.bump b 1
  let a367 := a366.bump b 1
  let a368 := a364.minus a367
  let a369 := a1.times a368
  let a370 := a332.times a19
  let a371 := a369.bump b 360
  let a372 := a370.times (IntWord.const 10000000000)
  let a373 := a372.bump b 4
  let a374 := a373.bump b 1
  let a375 := a374.bump b 1
  let a376 := a371.minus a375
  let a377 := a359.times a376
  let a378 := a358.times a377
  let a379 := a378.times (IntWord.const 10000000000)
  let a380 := a379.bump b 1440
  let a381 := a380.bump b 360
  let a382 := a381.bump b 40
  let a383 := a382.bump b 4
  let a384 := a383.bump b 4
  let a385 := a356.plus a384
  let a386 := IntWord.const I7
  let a387 := a386.times a17
  let a388 := a334.times a26
  let a389 := a388.times a1
  let a390 := IntWord.const 5
  let a391 := a390.times a19
  let a392 := a331.times (IntWord.const 200)
  let a393 := a392.bump b 360
  let a394 := a393.minus a391
  let a395 := a394.times (IntWord.const 100)
  let a396 := a395.bump b 1
  let a397 := a342.bump b 360
  let a398 := a396.minus a397
  let a399 := a389.times a398
  let a400 := a387.times a399
  let a401 := a385.times (IntWord.const 100)
  let a402 := a400.bump b 1440
  let a403 := a402.bump b 40
  let a404 := a401.plus a403
  let a405 := IntWord.const I8
  let a406 := a405.times a17
  let a407 := IntWord.const 253
  let a408 := a407.times a1
  let a409 := a395.bump b 4
  let a410 := a408.bump b 360
  let a411 := a409.minus a410
  let a412 := a389.times a411
  let a413 := a406.times a412
  let a414 := a404.bump b 4
  let a415 := a413.bump b 1440
  let a416 := a415.bump b 40
  let a417 := a416.bump b 1
  let a418 := a414.plus a417
  let a419 := a235.bump b 4
  let a420 := a419.bump b 4
  let a421 := a418.times (IntWord.const 100000000)
  let a422 := a421.bump b 1440
  let a423 := a422.bump b 120
  let a424 := a423.bump b 20
  let a425 := a420.plus a424
  let a426 := a45.times a425
  let a427 := a187.bump b 120
  let a428 := a426.bump b 40
  let a429 := a428.bump b 1
  let a430 := a427.minus a429
  IntWord.pass b 5760 a430
def wing_ok (Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8 : ℕ) : Proves 7 100000 (wing Gz q0 S0 P0 PT PZ M0 M1 l0 Pval o0 I0 I1 I2 I3 I4 I5 Reg I6 I7 I8) (fun u => 0 ≤ (1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(((1+(1-u 0)*u 1)*u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*((u 0-1)*(1-↑(S0)*0.00001*(1+(1-u 0)*u 1))+u 5*(↑(P0)*0.00001+↑(PT)*0.00001*u 6+↑(PZ)*0.00001*u 1)-u 5*(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6+u 3*(1+(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*u 1)+u 0*(↑(S0)*0.00001*(↑(l0)*0.00001)*(2*(1+(1-u 0)*u 1)-↑(l0)*0.00001)+(↑(M0)*0.00001+↑(M1)*0.00001*u 3)*u 1*u 4-(1-↑(Pval)*0.00001)*(0.75001-0.5*u 4+↑(o0)*0.00001*(0.24999-0.5*u 4))))-u 0*(↑(Pval)*0.00001)*(↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(1-u 4)-↑(Pval)*0.00001*(u 0*u 1)*u 3)-((1+(1-u 0)*u 1)*u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(↑(S0)*0.00001*(u 3*(2*(1+(1-u 0)*u 1)+u 6+2*(u 0*u 1)*(↑(l0)*0.00001))+u 0*(↑(l0)*0.00001)*((2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2*((1+(1-u 0)*u 1)*u 2)+u 5*(u 0*u 1+u 6)*(↑(l0)*0.00001))+(2*(1+(1-u 0)*u 1)+(u 0*u 1+u 6)*(↑(l0)*0.00001))*u 4))+(↑(I0)*0.00001*(1-0.24999*u 0-u 3)+↑(I1)*0.00001*(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*u 6-u 1*u 3)+↑(I2)*0.00001*(u 1*u 3-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(u 5+(1-u 0)*u 1))+↑(I3)*0.00001*(u 3*(1.04*u 5+2+u 6)-(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))+↑(I4)*0.00001*(u 3*(u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1.04*u 5+2)+u 1)-u 5*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(1-u 0))+↑(I5)*0.00001*(1.026-(3+↑(Reg)*0.00001)*u 1-1.53*u 6)+↑(I6)*0.00001*((1-↑(Reg)*0.00001)*(u 5*((3.117+u 6)*(3.117+u 6)-3.117)-3*u 1))+↑(I7)*0.00001*(↑(Reg)*0.00001*((1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1))*u 5*(1.026-5*u 1-1.53*u 6))+↑(I8)*0.00001*(↑(Reg)*0.00001*((1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1))*u 5*(1.026-5*u 1-2.53*u 5))))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![1440,360,120,40,20,4,1]
  let b := 277
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 5
  have p2 := p0.scale 100000
  have p3 := p2.lift 5
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p1
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p15.scale 4000
  have p22 := p21.lift 1
  have p23 := p20.lift 5
  have p24 := p23.lift 6
  have p25 := p22.add p24 (by decide +kernel)
  have p26 := p4.mul p25
  have p27 := hr 0
  have p28 := p2.lift 0
  have p29 := p28.sub p27 (by decide +kernel)
  have p30 := p29.mul p19
  have p31 := p0.scale 10000000000
  have p32 := p31.lift 0
  have p33 := p32.lift 1
  have p34 := p33.add p30 (by decide +kernel)
  have p35 := hr 2
  have p36 := p34.mul p35
  have p37 := QR.atom (x:=t) (s:=s) (b:=b) q0 1 (↑q0) (by simp)
  have p38 := p37.mul p17
  have p39 := p27.mul p19
  have p40 := p38.mul p39
  have p41 := p2.lift 2
  have p42 := p41.sub p35 (by decide +kernel)
  have p43 := p40.mul p42
  have p44 := p36.scale 100000
  have p45 := p44.add p43 (by decide +kernel)
  have p46 := p27.sub p28 (by decide +kernel)
  have p47 := QR.atom (x:=t) (s:=s) (b:=b) S0 1 (↑S0) (by simp)
  have p48 := p47.mul p17
  have p49 := p48.mul p34
  have p50 := p0.scale 1000000000000000
  have p51 := p50.lift 0
  have p52 := p51.lift 1
  have p53 := p52.sub p49 (by decide +kernel)
  have p54 := p46.mul p53
  have p55 := QR.atom (x:=t) (s:=s) (b:=b) P0 1 (↑P0) (by simp)
  have p56 := p55.mul p17
  have p57 := QR.atom (x:=t) (s:=s) (b:=b) PT 1 (↑PT) (by simp)
  have p58 := p57.mul p17
  have p59 := p58.mul p11
  have p60 := p56.scale 100000
  have p61 := p60.lift 6
  have p62 := p61.add p59 (by decide +kernel)
  have p63 := QR.atom (x:=t) (s:=s) (b:=b) PZ 1 (↑PZ) (by simp)
  have p64 := p63.mul p17
  have p65 := p64.mul p19
  have p66 := p62.lift 1
  have p67 := p65.lift 6
  have p68 := p66.add p67 (by decide +kernel)
  have p69 := p1.mul p68
  have p70 := p54.lift 5
  have p71 := p70.lift 6
  have p72 := p69.scale 100000
  have p73 := p72.lift 0
  have p74 := p73.lift 0
  have p75 := p71.add p74 (by decide +kernel)
  have p76 := QR.atom (x:=t) (s:=s) (b:=b) M0 1 (↑M0) (by simp)
  have p77 := p76.mul p17
  have p78 := QR.atom (x:=t) (s:=s) (b:=b) M1 1 (↑M1) (by simp)
  have p79 := p78.mul p17
  have p80 := hr 3
  have p81 := p79.mul p80
  have p82 := p77.scale 100000
  have p83 := p82.lift 3
  have p84 := p83.add p81 (by decide +kernel)
  have p85 := p1.mul p84
  have p86 := p85.mul p25
  have p87 := p86.mul p11
  have p88 := p75.scale 10000000000
  have p89 := p88.lift 3
  have p90 := p89.lift 5
  have p91 := p90.lift 6
  have p92 := p87.lift 0
  have p93 := p92.lift 0
  have p94 := p91.sub p93 (by decide +kernel)
  have p95 := p84.mul p19
  have p96 := p50.lift 1
  have p97 := p96.lift 3
  have p98 := p97.add p95 (by decide +kernel)
  have p99 := p80.mul p98
  have p100 := p94.lift 3
  have p101 := p99.scale 10000000000
  have p102 := p101.lift 0
  have p103 := p102.lift 0
  have p104 := p103.lift 5
  have p105 := p104.lift 5
  have p106 := p105.lift 6
  have p107 := p106.lift 6
  have p108 := p100.add p107 (by decide +kernel)
  have p109 := QR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p110 := p109.mul p17
  have p111 := p48.mul p110
  have p112 := p5.mul p34
  have p113 := p110.scale 100000
  have p114 := p113.lift 0
  have p115 := p114.lift 1
  have p116 := p112.sub p115 (by decide +kernel)
  have p117 := p111.mul p116
  have p118 := hr 4
  have p119 := p95.mul p118
  have p120 := p117.lift 3
  have p121 := p120.lift 4
  have p122 := p119.lift 0
  have p123 := p121.add p122 (by decide +kernel)
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) Pval 1 (↑Pval) (by simp)
  have p125 := p124.mul p17
  have p126 := p2.sub p125 (by decide +kernel)
  have p127 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p128 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p129 := p128.mul p118
  have p130 := p127.scale 2
  have p131 := p130.lift 4
  have p132 := p131.sub p129 (by decide +kernel)
  have p133 := QR.atom (x:=t) (s:=s) (b:=b) o0 1 (↑o0) (by simp)
  have p134 := p133.mul p17
  have p135 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p136 := p135.scale 2
  have p137 := p136.lift 4
  have p138 := p137.sub p129 (by decide +kernel)
  have p139 := p134.mul p138
  have p140 := p132.scale 100000
  have p141 := p140.add p139 (by decide +kernel)
  have p142 := p126.mul p141
  have p143 := p142.scale 50000
  have p144 := p143.lift 0
  have p145 := p144.lift 1
  have p146 := p145.lift 3
  have p147 := p123.sub p146 (by decide +kernel)
  have p148 := p27.mul p147
  have p149 := p108.lift 4
  have p150 := p148.scale 100000
  have p151 := p150.lift 3
  have p152 := p151.lift 5
  have p153 := p152.lift 5
  have p154 := p153.lift 6
  have p155 := p154.lift 6
  have p156 := p149.add p155 (by decide +kernel)
  have p157 := p45.mul p156
  have p158 := p27.mul p125
  have p159 := p158.mul p43
  have p160 := p2.lift 4
  have p161 := p160.sub p118 (by decide +kernel)
  have p162 := p159.mul p161
  have p163 := p162.scale 1000000000000000
  have p164 := p163.lift 0
  have p165 := p164.lift 1
  have p166 := p165.lift 3
  have p167 := p166.lift 3
  have p168 := p167.lift 5
  have p169 := p168.lift 5
  have p170 := p169.lift 6
  have p171 := p170.lift 6
  have p172 := p157.sub p171 (by decide +kernel)
  have p173 := p125.mul p39
  have p174 := p173.mul p80
  have p175 := p174.scale 1000000000000000000000000000000
  have p176 := p175.lift 0
  have p177 := p176.lift 0
  have p178 := p177.lift 1
  have p179 := p178.lift 2
  have p180 := p179.lift 3
  have p181 := p180.lift 4
  have p182 := p181.lift 5
  have p183 := p182.lift 5
  have p184 := p183.lift 6
  have p185 := p184.lift 6
  have p186 := p172.sub p185 (by decide +kernel)
  have p187 := p26.mul p186
  have p188 := p112.lift 6
  have p189 := p11.scale 100000
  have p190 := p189.lift 0
  have p191 := p190.lift 1
  have p192 := p188.add p191 (by decide +kernel)
  have p193 := p5.mul p39
  have p194 := p193.mul p110
  have p195 := p192.scale 100000
  have p196 := p194.lift 6
  have p197 := p195.add p196 (by decide +kernel)
  have p198 := p80.mul p197
  have p199 := p27.mul p110
  have p200 := p5.mul p36
  have p201 := p39.lift 6
  have p202 := p201.add p191 (by decide +kernel)
  have p203 := p1.mul p202
  have p204 := p203.mul p110
  have p205 := p200.scale 100000
  have p206 := p205.lift 5
  have p207 := p206.lift 6
  have p208 := p204.lift 2
  have p209 := p207.add p208 (by decide +kernel)
  have p210 := p25.mul p209
  have p211 := p202.mul p110
  have p212 := p112.scale 100000
  have p213 := p212.lift 6
  have p214 := p213.add p211 (by decide +kernel)
  have p215 := p214.mul p118
  have p216 := p210.lift 4
  have p217 := p215.scale 10000000000
  have p218 := p217.lift 1
  have p219 := p218.lift 2
  have p220 := p219.lift 5
  have p221 := p220.lift 5
  have p222 := p221.lift 6
  have p223 := p216.add p222 (by decide +kernel)
  have p224 := p199.mul p223
  have p225 := p198.scale 100000000000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 2
  have p229 := p228.lift 4
  have p230 := p229.lift 5
  have p231 := p230.lift 5
  have p232 := p231.lift 6
  have p233 := p224.lift 3
  have p234 := p232.add p233 (by decide +kernel)
  have p235 := p48.mul p234
  have p236 := QR.atom (x:=t) (s:=s) (b:=b) I0 1 (↑I0) (by simp)
  have p237 := p236.mul p17
  have p238 := p135.mul p27
  have p239 := p32.sub p238 (by decide +kernel)
  have p240 := p239.lift 3
  have p241 := p80.scale 100000
  have p242 := p241.lift 0
  have p243 := p240.sub p242 (by decide +kernel)
  have p244 := p237.mul p243
  have p245 := QR.atom (x:=t) (s:=s) (b:=b) I1 1 (↑I1) (by simp)
  have p246 := p245.mul p17
  have p247 := p1.mul p25
  have p248 := p247.mul p11
  have p249 := p19.mul p80
  have p250 := p248.lift 3
  have p251 := p249.scale 10000000000
  have p252 := p251.lift 5
  have p253 := p252.lift 5
  have p254 := p253.lift 6
  have p255 := p254.lift 6
  have p256 := p250.sub p255 (by decide +kernel)
  have p257 := p246.mul p256
  have p258 := p244.scale 10000000000
  have p259 := p258.lift 1
  have p260 := p259.lift 5
  have p261 := p260.lift 5
  have p262 := p261.lift 6
  have p263 := p262.lift 6
  have p264 := p257.lift 0
  have p265 := p263.add p264 (by decide +kernel)
  have p266 := QR.atom (x:=t) (s:=s) (b:=b) I2 1 (↑I2) (by simp)
  have p267 := p266.mul p17
  have p268 := p1.scale 100000
  have p269 := p268.lift 0
  have p270 := p269.lift 1
  have p271 := p30.lift 5
  have p272 := p270.add p271 (by decide +kernel)
  have p273 := p247.mul p272
  have p274 := p249.scale 1000000000000000
  have p275 := p274.lift 0
  have p276 := p275.lift 1
  have p277 := p276.lift 5
  have p278 := p277.lift 5
  have p279 := p278.lift 5
  have p280 := p279.lift 6
  have p281 := p273.lift 3
  have p282 := p280.sub p281 (by decide +kernel)
  have p283 := p267.mul p282
  have p284 := p265.scale 100000
  have p285 := p284.lift 1
  have p286 := p285.lift 5
  have p287 := p283.lift 6
  have p288 := p286.add p287 (by decide +kernel)
  have p289 := QR.atom (x:=t) (s:=s) (b:=b) I3 1 (↑I3) (by simp)
  have p290 := p289.mul p17
  have p291 := p7.add p9 (by decide +kernel)
  have p292 := p291.lift 6
  have p293 := p292.add p14 (by decide +kernel)
  have p294 := p80.mul p293
  have p295 := p25.mul p29
  have p296 := p294.scale 4000
  have p297 := p296.lift 0
  have p298 := p297.lift 1
  have p299 := p295.lift 3
  have p300 := p298.sub p299 (by decide +kernel)
  have p301 := p290.mul p300
  have p302 := p301.scale 10000000000
  have p303 := p302.lift 1
  have p304 := p303.lift 5
  have p305 := p304.lift 5
  have p306 := p305.lift 6
  have p307 := p288.add p306 (by decide +kernel)
  have p308 := QR.atom (x:=t) (s:=s) (b:=b) I4 1 (↑I4) (by simp)
  have p309 := p308.mul p17
  have p310 := p247.mul p291
  have p311 := p19.scale 25000000000000000
  have p312 := p311.lift 5
  have p313 := p312.lift 5
  have p314 := p313.lift 5
  have p315 := p314.lift 6
  have p316 := p310.add p315 (by decide +kernel)
  have p317 := p80.mul p316
  have p318 := p247.mul p25
  have p319 := p318.mul p29
  have p320 := p317.scale 4000
  have p321 := p320.lift 0
  have p322 := p321.lift 1
  have p323 := p322.lift 6
  have p324 := p319.lift 3
  have p325 := p323.sub p324 (by decide +kernel)
  have p326 := p309.mul p325
  have p327 := p307.scale 100000
  have p328 := p327.add p326 (by decide +kernel)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) I5 1 (↑I5) (by simp)
  have p330 := p329.mul p17
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p332 := QR.atom (x:=t) (s:=s) (b:=b) 3 1 3 (by norm_num)
  have p333 := QR.atom (x:=t) (s:=s) (b:=b) Reg 1 (↑Reg) (by simp)
  have p334 := p333.mul p17
  have p335 := p332.scale 100000
  have p336 := p335.add p334 (by decide +kernel)
  have p337 := p336.mul p19
  have p338 := p331.scale 20000000
  have p339 := p338.lift 1
  have p340 := p339.sub p337 (by decide +kernel)
  have p341 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p342 := p341.mul p11
  have p343 := p340.lift 6
  have p344 := p342.scale 1000
  have p345 := p344.lift 1
  have p346 := p343.sub p345 (by decide +kernel)
  have p347 := p330.mul p346
  have p348 := p347.scale 100000000000000000000
  have p349 := p348.lift 0
  have p350 := p349.lift 1
  have p351 := p350.lift 3
  have p352 := p351.lift 5
  have p353 := p352.lift 5
  have p354 := p353.lift 5
  have p355 := p354.lift 6
  have p356 := p328.add p355 (by decide +kernel)
  have p357 := QR.atom (x:=t) (s:=s) (b:=b) I6 1 (↑I6) (by simp)
  have p358 := p357.mul p17
  have p359 := p2.sub p334 (by decide +kernel)
  have p360 := QR.atom (x:=t) (s:=s) (b:=b) 3117 1000 3.117 (by norm_num)
  have p361 := p360.scale 100
  have p362 := p361.lift 6
  have p363 := p362.add p11 (by decide +kernel)
  have p364 := p363.mul p363
  have p365 := p360.scale 10000000
  have p366 := p365.lift 6
  have p367 := p366.lift 6
  have p368 := p364.sub p367 (by decide +kernel)
  have p369 := p1.mul p368
  have p370 := p332.mul p19
  have p371 := p369.lift 1
  have p372 := p370.scale 10000000000
  have p373 := p372.lift 5
  have p374 := p373.lift 6
  have p375 := p374.lift 6
  have p376 := p371.sub p375 (by decide +kernel)
  have p377 := p359.mul p376
  have p378 := p358.mul p377
  have p379 := p378.scale 10000000000
  have p380 := p379.lift 0
  have p381 := p380.lift 1
  have p382 := p381.lift 3
  have p383 := p382.lift 5
  have p384 := p383.lift 5
  have p385 := p356.add p384 (by decide +kernel)
  have p386 := QR.atom (x:=t) (s:=s) (b:=b) I7 1 (↑I7) (by simp)
  have p387 := p386.mul p17
  have p388 := p334.mul p26
  have p389 := p388.mul p1
  have p390 := QR.atom (x:=t) (s:=s) (b:=b) 5 1 5 (by norm_num)
  have p391 := p390.mul p19
  have p392 := p331.scale 200
  have p393 := p392.lift 1
  have p394 := p393.sub p391 (by decide +kernel)
  have p395 := p394.scale 100
  have p396 := p395.lift 6
  have p397 := p342.lift 1
  have p398 := p396.sub p397 (by decide +kernel)
  have p399 := p389.mul p398
  have p400 := p387.mul p399
  have p401 := p385.scale 100
  have p402 := p400.lift 0
  have p403 := p402.lift 3
  have p404 := p401.add p403 (by decide +kernel)
  have p405 := QR.atom (x:=t) (s:=s) (b:=b) I8 1 (↑I8) (by simp)
  have p406 := p405.mul p17
  have p407 := QR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p408 := p407.mul p1
  have p409 := p395.lift 5
  have p410 := p408.lift 1
  have p411 := p409.sub p410 (by decide +kernel)
  have p412 := p389.mul p411
  have p413 := p406.mul p412
  have p414 := p404.lift 5
  have p415 := p413.lift 0
  have p416 := p415.lift 3
  have p417 := p416.lift 6
  have p418 := p414.add p417 (by decide +kernel)
  have p419 := p235.lift 5
  have p420 := p419.lift 5
  have p421 := p418.scale 100000000
  have p422 := p421.lift 0
  have p423 := p422.lift 2
  have p424 := p423.lift 4
  have p425 := p420.add p424 (by decide +kernel)
  have p426 := p45.mul p425
  have p427 := p187.lift 2
  have p428 := p426.lift 3
  have p429 := p428.lift 6
  have p430 := p427.sub p429 (by decide +kernel)
  refine p430.yes (m:=5760) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1440) rfl ?_
  refine Grid.next (n:=360) rfl ?_
  refine Grid.next (n:=120) rfl ?_
  refine Grid.next (n:=40) rfl ?_
  refine Grid.next (n:=20) rfl ?_
  refine Grid.next (n:=4) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
structure Rule where
  S0 : ℕ
  M0 : ℕ
  M1 : ℕ
  Gz : ℕ
  P0 : ℕ
  PT : ℕ
  PZ : ℕ
  Reg : ℕ
structure Move where
  Pval : ℕ
  q0 : ℕ
  l0 : ℕ
  o0 : ℕ
  I0 : ℕ
  I1 : ℕ
  I2 : ℕ
  I3 : ℕ
  I4 : ℕ
  I5 : ℕ
  I6 : ℕ
  I7 : ℕ
  I8 : ℕ
def move (n : ℕ) : Move :=
  ⟨n &&& 1048575,(n >>> 20) &&& 1048575,(n >>> 40) &&& 1048575,(n >>> 60) &&& 1048575,(n >>> 80) &&& 1048575,(n >>> 100) &&& 1048575,(n >>> 120) &&& 1048575,(n >>> 140) &&& 1048575,(n >>> 160) &&& 1048575,(n >>> 180) &&& 1048575,(n >>> 200) &&& 1048575,(n >>> 220) &&& 1048575,(n >>> 240) &&& 1048575⟩
def allowed (v : Move) : Bool :=
  decide (v.Pval ≤ v.q0 ∧ 0 < v.q0 ∧ v.q0 ≤ 100000 ∧ v.l0 ≤ 100000 ∧ v.o0 ≤ 100000 ∧
    v.I7 + v.I8 ≤ 156000)
def check (c : Rule) (B : Block 7) (n : ℕ) : Bool :=
  if n=0 then skip0 c.Reg B else
  if n=1 then skip1 c.Reg B else
  if n=2 then skip2 B else
  if n=3 then skip3 c.Gz B else
  if n=4 then skip4 c.Gz B else
  if n=5 then skip5 c.Gz B else
  let v := move n
  allowed v && wing c.Gz v.q0 c.S0 c.P0 c.PT c.PZ c.M0 c.M1 v.l0 v.Pval v.o0 v.I0 v.I1 v.I2 v.I3 v.I4 v.I5 c.Reg v.I6 v.I7 v.I8 B
end
end Wren.Lynx
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Wren.Lynx
open Bits
variable {a z t e w d T k c s m G L L₀ p q x o u : ℝ}
def real (n : ℕ) : ℝ := ↑n*0.00001
lemma nn (n : ℕ) : 0 ≤ real n := by unfold real;positivity
structure Dues (a z e d T G u L₀ L : ℝ) : Prop where
  affordable : 0 ≤ 1-0.24999*a-e
  total : 0 ≤ d*G*T-z*e
  least : 0 ≤ z*e-d*G*(d+(1-a)*z)
  linear : 0 ≤ e*(1.04*d+2+T)-G*(1-a)
  square : 0 ≤ e*(d*G*(1.04*d+2)+z)-d*G*G*(1-a)
  budget : 0 ≤ 1.026-(3+u)*z-1.53*T
  early : 0 ≤ (1-u)*(d*((3.117+T)*(3.117+T)-3.117)-3*z)
  late : ∀ i j : ℝ, 0 ≤ i → 0 ≤ j → i+j ≤ 1.56 →
    0 ≤ (1-d)*G*d*(L-L₀)+i*(u*((1-d)*G)*d*(1.026-5*z-1.53*T))+
      j*(u*((1-d)*G)*d*(1.026-5*z-2.53*d))
def tax (v : Move) (a z e d T G u : ℝ) :=
  real v.I0*(1-0.24999*a-e)+real v.I1*(d*G*T-z*e)+
  real v.I2*(z*e-d*G*(d+(1-a)*z))+real v.I3*(e*(1.04*d+2+T)-G*(1-a))+
  real v.I4*(e*(d*G*(1.04*d+2)+z)-d*G*G*(1-a))+
  real v.I5*(1.026-(3+u)*z-1.53*T)+real v.I6*((1-u)*(d*((3.117+T)*(3.117+T)-3.117)-3*z))+
  real v.I7*(u*((1-d)*G)*d*(1.026-5*z-1.53*T))+
  real v.I8*(u*((1-d)*G)*d*(1.026-5*z-2.53*d))
lemma Dues.good (h : Dues a z e d T G u L₀ L) (v : Move) (ok : allowed v = true) :
    0 ≤ (1-d)*G*d*(L-L₀)+tax v a z e d T G u := by
  obtain ⟨_,_,_,_,_,b⟩ := of_decide_eq_true ok
  have ub : real v.I7+real v.I8 ≤ 1.56 := by
    have z : (v.I7:ℝ)+v.I8 ≤ 156000 := by exact_mod_cast b
    unfold real
    linarith only [z]
  have h₀ := h.late _ _ (nn _) (nn _) ub
  unfold tax
  linarith only [h₀,mul_nonneg (nn v.I0) h.affordable,mul_nonneg (nn v.I1) h.total,
    mul_nonneg (nn v.I2) h.least,mul_nonneg (nn v.I3) h.linear,mul_nonneg (nn v.I4) h.square,
    mul_nonneg (nn v.I5) h.budget,mul_nonneg (nn v.I6) h.early]
def Sheet (a z t e w d T k c s m G u L₀ : ℝ) (v : Move) : Prop :=
  let p := real v.Pval
  let q := real v.q0
  let x := real v.l0
  let o := real v.o0
  0 ≤ (1-d)*G*(denom c q k t * (bank a z e d T c s m G L₀ +
    a*(s*x*(2*c-x)+m*z*w-(1-p)*alt w o))-a*p*share q k t*(1-w)-p*k*e) -
    denom c q k t*(fee e c k T a z t w d s G x+tax v a z e d T G u)
lemma Sheet.works {v : Move} (h : Sheet a z t e w d T k c s m G u L₀ v)
    (r : Dues a z e d T G u L₀ L) (ok : allowed v = true)
    (nk : 0 ≤ k) (nc : 0 ≤ c) (nt : 0 ≤ t) (ut : t ≤ 1) :
    Works a z t e w d T k c s m G L (real v.Pval) (real v.q0) (real v.l0) (real v.o0) := by
  obtain ⟨pq,nq,uq,ux,uo,_⟩ := of_decide_eq_true ok
  have top (i : ℕ) (p : i ≤ 100000) : real i ≤ 1 := by
    have z : (i:ℝ) ≤ 100000 := by exact_mod_cast p
    unfold real
    linarith only [z]
  have n : 0 < real v.q0 := by unfold real; positivity
  refine ⟨nn _,mul_le_mul_of_nonneg_right (by exact_mod_cast pq) (by norm_num : (0:ℝ) ≤ 0.00001),
    n,top _ uq,nn _,top _ ux,nn _,top _ uo,?_⟩
  have nd : 0 ≤ denom c (real v.q0) k t :=
    add_nonneg (mul_nonneg nc nt) (mul_nonneg (mul_nonneg n.le nk) (sub_nonneg.mpr ut))
  dsimp only [Sheet] at h
  unfold profit
  have eq : bank a z e d T c s m G L = bank a z e d T c s m G L₀+d*(L-L₀) := by
    unfold bank
    ring
  rw [eq]
  linarith only [h,mul_nonneg nd (r.good v ok)]
def Rule.factor (b : Rule) (z d T : ℝ) := 2+1.04*d+T+real b.Gz*z
def Rule.base (b : Rule) (z T : ℝ) := real b.P0+real b.PT*T+real b.PZ*z
def Rule.charge (b : Rule) (e : ℝ) := real b.M0+real b.M1*e
lemma read (b : Rule) (v : Move) (y : Fin 7 → ℝ) (B : Block 7)
    (h : Inside 100000 B y)
    (ok : wing b.Gz v.q0 b.S0 b.P0 b.PT b.PZ b.M0 b.M1 v.l0 v.Pval v.o0 v.I0 v.I1 v.I2
      v.I3 v.I4 v.I5 b.Reg v.I6 v.I7 v.I8 B = true) :
    Sheet (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6) (y 0*y 1) (1+(1-y 0)*y 1)
      (real b.S0) (b.charge (y 3)) (b.factor (y 1) (y 5) (y 6)) (real b.Reg) (b.base (y 1) (y 6)) v :=
  wing_ok _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ y B h ok
def Ready (b : Rule) (L : ℝ) (y : Fin 7 → ℝ) : Prop :=
  Dues (y 0) (y 1) (y 3) (y 5) (y 6) (b.factor (y 1) (y 5) (y 6))
    (real b.Reg) (b.base (y 1) (y 6)) L →
  0 ≤ y 0*y 1 → 0 ≤ 1+(1-y 0)*y 1 → 0 ≤ y 2 → y 2 ≤ 1 →
  ∃ p q x o, Works (y 0) (y 1) (y 2) (y 3) (y 4) (y 5) (y 6)
    (y 0*y 1) (1+(1-y 0)*y 1) (real b.S0) (b.charge (y 3))
    (b.factor (y 1) (y 5) (y 6)) L p q x o
lemma reject {x : ℝ} (h : 0 ≤ x) (e : 0 ≤ 0-x-0.00000000000001) : False := by
  linarith
theorem sound (b : Rule) (L : ℝ) (y : Fin 7 → ℝ) (B : Block 7) (n : ℕ)
    (h : Inside 100000 B y) (ok : check b B n = true) : Ready b L y := by
  intro r nk nc nt ut
  unfold check at ok
  split at ok
  · exact (reject r.budget (skip0_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.early (skip1_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.affordable (skip2_ok y B h ok)).elim
  split at ok
  · exact (reject r.total (skip3_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.least (skip4_ok _ y B h ok)).elim
  split at ok
  · exact (reject r.linear (skip5_ok _ y B h ok)).elim
  obtain ⟨v₀,v₁⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨_,_,_,_,(read b (move n) y B h v₁).works r v₀ nk nc nt ut⟩
theorem use_tree (b : Rule) (B : Block 7) (tree : Tree 7)
    (valid : tree.run (check b) B = true)
    (hs : b.S0 ≤ 94000) (ne : 0 ≤ e)
    (cover : ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,e,w,d,T])
    (r : Dues a z e d T (b.factor z d T) (real b.Reg) (b.base z T) L)
    (nk : 0 ≤ a*z) (nc : 0 ≤ 1+(1-a)*z) :
    Table a z e d T (real b.S0) (b.charge e) (b.factor z d T) L := by
  have t₀ : (b.S0:ℝ) ≤ 94000 := by exact_mod_cast hs
  refine ⟨nn _,by unfold real; linarith only [t₀],add_nonneg (nn _) (mul_nonneg (nn _) ne),?_⟩
  intro t w nt ut nw uw
  have p : Ready b L ![a,z,t,e,w,d,T] :=
    Tree.good (P:=Ready b L) (sound b L) _ (cover t w nt ut nw uw) valid
  exact p r nk nc nt ut
end Wren.Lynx
end
end Packet617
namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section
def lynx3Rule : Rule := ⟨0x16378,0x3d54,0,0xa73c8,0x8ca0,0,0x3e80,0x186a0⟩
def lynx3Box : Block 7 := ![(0,0x186a0),(0,0x4ee8),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]
def lynx3LBox : Block 7 := Tree.lower lynx3Box 2 0xc350
def lynx3LLBox : Block 7 := Tree.lower lynx3LBox 2 0x61a8
def lynx3LLLBox : Block 7 := Tree.lower lynx3LLBox 2 0x30d4
def lynx3LLLLBox : Block 7 := Tree.lower lynx3LLLBox 1 0x2774
def lynx3LLLLLBox : Block 7 := Tree.lower lynx3LLLLBox 2 0x186a
def lynx3LLLLLLBox : Block 7 := Tree.lower lynx3LLLLLBox 1 0x13ba
def lynx3LLLLLLLBox : Block 7 := Tree.lower lynx3LLLLLLBox 2 0xc35
def lynx3LLLLLLLLBox : Block 7 := Tree.lower lynx3LLLLLLLBox 4 0xc350
def lynx3LLLLLLLLTree : Tree 7 :=
  (Bits.readTree 5 0x2c09000000000003a2200def67b310000000000013ae101d0186a0007540adfa000000000004c9c000009a8f6000000000004434203a030d40065e2157400000000000dcf2000009b5b4000000000001d40203a030d4008ce8001d80186a09584000000000000000100d84464061a8016c740026c020c39eb8f000000000000000017f2b68ef000000000001b93101d0186a00031d000ee00061a3ea800000000001aabc00001546b6000000000004414203a030d4000b92148a600daf6372c00000000000901821f0630d4000a680016801061cff6800076556a3200000000000d6c023a5030d40003280016800c3503bdef00000c3118000000000007bb611d28186a000b4e000b500c3504038c00c350107a00009dd2)
def lynx3LLLLLLLLRun : lynx3LLLLLLLLTree.run (check lynx3Rule) lynx3LLLLLLLLBox = true :=
  by
    decide +kernel
def lynx3LLLLLLLHBox : Block 7 := Tree.upper lynx3LLLLLLLBox 4 0xc350
def lynx3LLLLLLLHTree : Tree 7 :=
  (Bits.readTree 7 0x17d7a0387f86230000000000030d4015d4e30d4000000181c4016197560600000008da30d401c13830d40000001602800000000001d08806f8b3d9d00000000000c350080e80c350003a9856fb00000000000264e000004d4750000000000186a0101d0186a0032f10ab5000000000006e7d000004dad00000000000186a0101d0186a004673000ec00c3504ac400000000000000030d402232630d400b6360013601061cf5c580000000000000000bf9db48e80000000000c350080e80c3500018e8007700030d1f5100000000000d56100000aa35e0000000000186a0101d0186a0005c90a44f006d8b1b8e00000000001869f10f83186a000533000b400830e7fb3e003b2ab51f0000000000186a011d28186a000194000b40061a81f1fd00df3c31180000000000186a011d28186a000b4e000b400c3504038b00c3501079f0009dd208b900f424509990124f85)
def lynx3LLLLLLLHRun : lynx3LLLLLLLHTree.run (check lynx3Rule) lynx3LLLLLLLHBox = true :=
  by
    decide +kernel
def lynx3LLLLLLLTree : Tree 7 :=
  .fork 4 0xc350 lynx3LLLLLLLLTree lynx3LLLLLLLHTree
theorem lynx3LLLLLLLRun : lynx3LLLLLLLTree.run (check lynx3Rule) lynx3LLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLLLRun,lynx3LLLLLLLHRun⟩
def lynx3LLLLLLHBox : Block 7 := Tree.upper lynx3LLLLLLBox 2 0xc35
def lynx3LLLLLLHLBox : Block 7 := Tree.lower lynx3LLLLLLHBox 4 0xc350
def lynx3LLLLLLHLTree : Tree 7 :=
  (Bits.readTree 9 0x18b4400000000000000000000000000000000000000004350461a801d07834db8000000000000b0000000000000000000000000004534c61a802d430003c0030d41217d830d40119260007a01061cfabd8000000000000000000000000000000000000a6d44074061a80217b4246d00000000000a60f0000000000000000000004ce2101d0186a008c22000ee00927c1f2000000000001a5320000000000000000000004186203a030d400ea78001d60027f6d7b5600000000000000000000021e2101d0186a006ea4000b50124f84c1eb0000000000000000000002bf6101d0186a007998000b400c4957c1100000000000ad8500000000000000000000000001368c186a007607000ec0061a85bc0c800000000000000018f782e5e44074061a802c0c0002d80186a070c46189a3f0c4600000000000000004074061a8061a80002e0030d41246a0063580000000000000001cf7880e80c350044db05e6b8049fcaabd00000000000236a084188c350017420005a0030d40d652dc3118000000000000000101d0186a0186a0000a300c3504026200830e70a4d00c3501)
def lynx3LLLLLLHLRun : lynx3LLLLLLHLTree.run (check lynx3Rule) lynx3LLLLLLHLBox = true :=
  by
    decide +kernel
def lynx3LLLLLLHHBox : Block 7 := Tree.upper lynx3LLLLLLHBox 4 0xc350
def lynx3LLLLLLHHTree : Tree 7 :=
  (Bits.readTree 9 0x88ee0000000000000000000000000000000000030d40203a030d40104241185e00000988ba0000000000186a00e09c186a002f0b0d5ea0000000000000000000000000000000000030d40203a030d4010bdc1236000000000005307800000000000000000000c350080e80c350046110007700493e0f8f00000000000d29900000000000000000000186a0101d0186a00753d000eb0013fb6bdad000000000000000000000c350080e80c350037520005a80927c260f5800000000000000000000c350080e80c35003ccc8005a00624ab827080927c2dbff60000000000000000c0de30d401e4e030d4015d4c0016c00c350386230777e186230000000000030d4016b4830d401d4b4001700186a09234c031ac00000000000000061a804074061a80226dc2f358024fe55644000000000061a80420c461a800ba08002d00186a071041c31180000000000186a00b5a4186a00dda4000a200c3504026100830e70a1500c3501)
def lynx3LLLLLLHHRun : lynx3LLLLLLHHTree.run (check lynx3Rule) lynx3LLLLLLHHBox = true :=
  by
    decide +kernel
def lynx3LLLLLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx3LLLLLLHLTree lynx3LLLLLLHHTree
theorem lynx3LLLLLLHRun : lynx3LLLLLLHTree.run (check lynx3Rule) lynx3LLLLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLHLRun,lynx3LLLLLLHHRun⟩
def lynx3LLLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx3LLLLLLLTree lynx3LLLLLLHTree
theorem lynx3LLLLLLRun : lynx3LLLLLLTree.run (check lynx3Rule) lynx3LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLLRun,lynx3LLLLLLHRun⟩
def lynx3LLLLLHBox : Block 7 := Tree.upper lynx3LLLLLBox 1 0x13ba
def lynx3LLLLLHTree : Tree 7 :=
  (Bits.readTree 3 0x2a8b8000000000000000077d0000000000000000c350080e80c3500292f0714c00000000000000000cdd00000000000000000000115f0186a0055f1000ef00c3505c2b4000000000000000094b041a1861a800872000278030d407a9f00000000000000000d428ee3e00000000000330f11d28186a0005e1000ee000c353)
def lynx3LLLLLHRun : lynx3LLLLLHTree.run (check lynx3Rule) lynx3LLLLLHBox = true :=
  by
    decide +kernel
def lynx3LLLLLTree : Tree 7 :=
  .fork 1 0x13ba lynx3LLLLLLTree lynx3LLLLLHTree
theorem lynx3LLLLLRun : lynx3LLLLLTree.run (check lynx3Rule) lynx3LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLLRun,lynx3LLLLLHRun⟩
def lynx3LLLLHBox : Block 7 := Tree.upper lynx3LLLLBox 2 0x186a
def lynx3LLLLHLBox : Block 7 := Tree.lower lynx3LLLLHBox 4 0xc350
def lynx3LLLLHLTree : Tree 7 :=
  (Bits.readTree 6 0x3bae800000000000000000000000000000000000000008e940c3500525e84f71000000000000000000000000000000000000000011d2813bea0dc3e000ef00c3504ba980000000000000000000000fcb101d0186a00d8630990c200000000000000018f9e30d40203a030d402a1820016e00c35038623057def862300000000000000001c13830d4030d40001700186a092fd0085280000000000000001a8a880e80c35007f8207d94059500000000000000000ea1e203a030d400bf9817c840123d20fa000000000001216a203a030d400d6b00016800277451db007c14000000000000000000004da3022788226fc2e2ec026728da080000000000000004da301955419348002d0004ee88064c0186a140d440186a06835dc31180000000000000000e09c186a0186a0000a200c350404fd00830e707a400c3501)
def lynx3LLLLHLRun : lynx3LLLLHLTree.run (check lynx3Rule) lynx3LLLLHLBox = true :=
  by
    decide +kernel
def lynx3LLLLHHBox : Block 7 := Tree.upper lynx3LLLLHBox 4 0xc350
def lynx3LLLLHHTree : Tree 7 :=
  (Bits.readTree 6 0x450c000000000000000000000000000000000001869f0e09c186a00a8780c67300000000000000001540000000000000000186a00e09c186a00c007000f000c3504b84000000c35006f160c35005b18061d400000000000000061a7c37de461a802dae400274030d41004f8020c39f12340000000000000000000061a803557461a80331f82f1a10000037ef2000000642b186a00b5a4186a00e8dc000b60061a81c311823945c31180000000000186a007ef4186a011bed000b800c3504b3e80f9280000000000c35005ad20c3500746e0412f000000182100000186a00b5a4186a0000000b4d0009f5b0cf90000000000186a00b5a4186a0011b8000b40013ba2fb240b2a000000000000000061a804074061a8017f302f9080247a41f64000000000061a804074061a801ad5c002d0004ee8806480493e140cf40186a0608e7c311800000000001869f07ef4186a011084000a200c350404d400830e7077a00c3501)
def lynx3LLLLHHRun : lynx3LLLLHHTree.run (check lynx3Rule) lynx3LLLLHHBox = true :=
  by
    decide +kernel
def lynx3LLLLHTree : Tree 7 :=
  .fork 4 0xc350 lynx3LLLLHLTree lynx3LLLLHHTree
theorem lynx3LLLLHRun : lynx3LLLLHTree.run (check lynx3Rule) lynx3LLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLHLRun,lynx3LLLLHHRun⟩
def lynx3LLLLTree : Tree 7 :=
  .fork 2 0x186a lynx3LLLLLTree lynx3LLLLHTree
theorem lynx3LLLLRun : lynx3LLLLTree.run (check lynx3Rule) lynx3LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLLRun,lynx3LLLLHRun⟩
def lynx3LLLHBox : Block 7 := Tree.upper lynx3LLLBox 1 0x2774
def lynx3LLLHTree : Tree 7 :=
  (Bits.readTree 3 0x25d8c0000000000000000000000000000000000061a7c4074061a802844026160000000000000000000000000006a34000000000023a502441a11e1a001e20186a0b30b0000000000000000061f000000000000000000696101d0186a00436c000f100c3501ff9a00000000000000000db538bd700000000000000011d28166300377b000f000186a3)
def lynx3LLLHRun : lynx3LLLHTree.run (check lynx3Rule) lynx3LLLHBox = true :=
  by
    decide +kernel
def lynx3LLLTree : Tree 7 :=
  .fork 1 0x2774 lynx3LLLLTree lynx3LLLHTree
theorem lynx3LLLRun : lynx3LLLTree.run (check lynx3Rule) lynx3LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLLRun,lynx3LLLHRun⟩
def lynx3LLHBox : Block 7 := Tree.upper lynx3LLBox 2 0x30d4
def lynx3LLHTree : Tree 7 :=
  (Bits.readTree 4 0x23d9400000000000000000e82000000e7980000030d3e1c13830d40204e01e08800000000000000003df400000000000000061a803827061a8039d942f8c00000000000000030d32135a62f7922f74c1aaec00e1cd4a2c000000000030d4016f30277aa23fa0001680186a0202fa00277440530004ee8530b0000000fb390000000000000007c7370000000000101d013a0a139a0098580000000fad80000000000000000000000000000008e9408eda88eda800788061a824c2c000000000000000000000000000000000000000003db2c61a8051ff02dee00000000001e88430d402859e000ea01061ce0324004ee8530b000000000000000002502000000000000000159510e09c186a0137240df080063444f40000000000002e5c0d7d2186a00eb5f000b4002774201d100c350105c900c3505)
def lynx3LLHRun : lynx3LLHTree.run (check lynx3Rule) lynx3LLHBox = true :=
  by
    decide +kernel
def lynx3LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx3LLLTree lynx3LLHTree
theorem lynx3LLRun : lynx3LLTree.run (check lynx3Rule) lynx3LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLLRun,lynx3LLHRun⟩
def lynx3LHBox : Block 7 := Tree.upper lynx3LBox 2 0x61a8
def lynx3LHLBox : Block 7 := Tree.lower lynx3LHBox 4 0xc350
def lynx3LHLTree : Tree 7 :=
  (Bits.readTree 2 0x9858000000000000000004b00000008ff20000000000043018c3500c35004c2c000000181fc00000058c4000010bcf0000000000035f4861a8061a80003c40249f0e830000000000000000142300000000000000000000087a4186a0186a00d666006f966aa40000000000000000943c186a0186a0000b400c350101ca0027742)
def lynx3LHLRun : lynx3LHLTree.run (check lynx3Rule) lynx3LHLBox = true :=
  by
    decide +kernel
def lynx3LHHBox : Block 7 := Tree.upper lynx3LHBox 4 0xc350
def lynx3LHHTree : Tree 7 :=
  (Bits.readTree 5 0x9858000000345580000000000000009e9b800000c350032498c3500b5d684c2c000000278a40000005884000000000000000000001482061a8061a802800038061a8080920061a824c2c0000000bbdc000000000000000b6a380000061a6c18c705a9945a994285400000063ec00000000000a0fc30d4030d401ea8400000000000000003da20000032e7600000000000fde830d4030d40001e00124f8740001c030d40407b0030d4100c24020c39e4e800000000000000000000000000000000000000002fa90c3500c350056300000000000000000000012b4c61a8061a8030c4630c460000019c8540000061a800c5985c6545c57c002e0030d4040604030d41204800000000000000001a8a0000000000000000000003e8a186a0186a00cee800000000000000000000192c0c3500c3500004e8041873d30c076e800000000000000061a4c091e45f1485f0b4002c4030d406b390000044fe50000000000000000110d8c3500c35006ec4026571bdd20000000000000000393c30d4030d40001640186a0907a4000006100d0000000000186930247917c5217c2d0b0d4009e86c9bf0000000000186a002436179611794d000b400830e7019500c350103520009dd206120013ba208d60027742)
def lynx3LHHRun : lynx3LHHTree.run (check lynx3Rule) lynx3LHHBox = true :=
  by
    decide +kernel
def lynx3LHTree : Tree 7 :=
  .fork 4 0xc350 lynx3LHLTree lynx3LHHTree
theorem lynx3LHRun : lynx3LHTree.run (check lynx3Rule) lynx3LHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LHLRun,lynx3LHHRun⟩
def lynx3LTree : Tree 7 :=
  .fork 2 0x61a8 lynx3LLTree lynx3LHTree
theorem lynx3LRun : lynx3LTree.run (check lynx3Rule) lynx3LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LLRun,lynx3LHRun⟩
def lynx3HBox : Block 7 := Tree.upper lynx3Box 2 0xc350
def lynx3HLBox : Block 7 := Tree.lower lynx3HBox 0 0xc350
def lynx3HLLBox : Block 7 := Tree.lower lynx3HLBox 0 0x61a8
def lynx3HLLTree : Tree 7 :=
  (Bits.readTree 8 0x130b00000029f20000006fdde00000c3118c311800000002f7186a0186a00a891000004c414800000060200000000000c3500c35006fd00e070000000000000000000000000061a8061a802ea30025ce74bb80000000000000000000061a8061a80002d0004ee8b79e07044000000000000000000000000030d4030d4017588012dd38dd60000000000000000000030d4030d4000168002774403220249f0bbbc037300000000000000000000000000186a0186a00bb6d0095f9a2ce00000000000000000000186a0186a0000b40013ba2dc701b9b80000000000000000000000000c3500c35005dd9804accc9f7000000000000000000000c3500c3500005a0009dd100c880927c281a700aae61d0000700c350406fb00830e707dc002774298580000014f650000037fba000006188c6188c00000007800c3500c35006473804164dafb000000000000000002180c3500c3500005a0013ba100e88061a82cc2c000000a746400001bf450000030c4630c46061a800ac9c5e8b45e84c32d1c01fda48624000000000000000016a461a8061a80002d0009dd0a61600000053afe00000df8c4000018623186230000000646a30d4030d4015086000008ac510000000be300000007d0186a0186a00bb980095b999a300000000000000002bb3186a0186a0000b400830e70195002774202b200c350504af0124f83)
def lynx3HLLRun : lynx3HLLTree.run (check lynx3Rule) lynx3HLLBox = true :=
  by
    decide +kernel
def lynx3HLHBox : Block 7 := Tree.upper lynx3HLBox 0 0x61a8
def lynx3HLHTree : Tree 7 :=
  (Bits.readTree 4 0x2060000000000066ed8000021fe3000000000000000000000c3500c35004c2c0000000000000000198b800000000000000000000018a861a8061a802254e00000da31c0000000000000000000030d4030d400016a004ee8530b0000000000000000065600000000000000000000000ab4186a0186a00888e80000331ef800000000000000000000c3500c3500005a8013ba100e90061a82cc2c0000000000000000192a00000000000000000000009e0461a8061a802173c000009b7920000000000000000000030d4030d400016a004ee850bfc0000044672000000000000000007d0186a0186a0000b500c350502b30124f8306af0013fb6)
def lynx3HLHRun : lynx3HLHTree.run (check lynx3Rule) lynx3HLHBox = true :=
  by
    decide +kernel
def lynx3HLTree : Tree 7 :=
  .fork 0 0x61a8 lynx3HLLTree lynx3HLHTree
theorem lynx3HLRun : lynx3HLTree.run (check lynx3Rule) lynx3HLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HLLRun,lynx3HLHRun⟩
def lynx3HHBox : Block 7 := Tree.upper lynx3HBox 0 0xc350
def lynx3HHLBox : Block 7 := Tree.lower lynx3HHBox 2 0x124f8
def lynx3HHLLBox : Block 7 := Tree.lower lynx3HHLBox 4 0xc350
def lynx3HHLLLBox : Block 7 := Tree.lower lynx3HHLLBox 2 0xf424
def lynx3HHLLLTree : Tree 7 :=
  (Bits.readTree 2 0x130b00000002460000000092a1bed600000000000000005208186a0186a00cd5c000000000000000012207133c000000000000000189e061a8061a80003b8020c39eeae00000000000000000000567ba000000000000000045a3186a0186a00b82a008a209b5d00000000000000003e82186a0186a0000b400c350401ce0027742)
def lynx3HHLLLRun : lynx3HHLLLTree.run (check lynx3Rule) lynx3HHLLLBox = true :=
  by
    decide +kernel
def lynx3HHLLHBox : Block 7 := Tree.upper lynx3HHLLBox 2 0xf424
def lynx3HHLLHLBox : Block 7 := Tree.lower lynx3HHLLHBox 1 0x2774
def lynx3HHLLHLTree : Tree 7 :=
  (Bits.readTree 3 0xff8200000000000748a0000000000000000000000000036b030d4030d4019dfc000000000000000049a0e33d400000000000000008a6061a8061a80003bc030d4123c485a50000000000000000044e030d4030d400013a01061cf485c0000000000065f4000025cc5800000000000000005b2461a8061a8039bf0000000000006c70177d57d71000000000000000015fc186a0186a00d4810055d57fc3000000000000000011d8186a0186a0000b40124f8101ce00c350402e90013ba2)
def lynx3HHLLHLRun : lynx3HHLLHLTree.run (check lynx3Rule) lynx3HHLLHLBox = true :=
  by
    decide +kernel
def lynx3HHLLHHBox : Block 7 := Tree.upper lynx3HHLLHBox 1 0x2774
def lynx3HHLLHHTree : Tree 7 :=
  (Bits.readTree 11 0x130b0000000071e0000000000000000f41c0000000000034bc186a0186a00ff2d0000000000000000000000000000000000000000034bc186a0186a009858000000000000000007bb991e1800000000000000016360c3500c35004c2c0000000000000000015e1163a00000000000000000bce861a8061a80226c1e4a00000000000000000113518e5c0000000000000000d2f061a8061a800040001061dfea0800000000000000001049f6c6800000000000000022d80c3500c350000778086471ee2e00000000000000001cba7f29400000000000000005b8630d4030d40001dc00765c408a401061cf30b00000000000000000000047349000000000000000041aa186a0186a00e3681eed4000000000000000000011469000000000000000010fa461a8061a8020c7c21d18000000000000000000011f3880000000000000000f19061a8061a80376902183c000000000000000000013142c0000000000000001482061a8061a800041000c351408d0004fed80d8801061dc11fc020c39fc0400000000000000000224a34a500000000000000001a920c3500c35000077801d97177b980000000000000000082a1c46000000000000000029040c3500c35000078008647183710030d42da6180000000000000002d3500000000000000000000017368c3500c3500007800aae60d000070124f810dcc0061a840ee800c3504)
def lynx3HHLLHHRun : lynx3HHLLHHTree.run (check lynx3Rule) lynx3HHLLHHBox = true :=
  by
    decide +kernel
def lynx3HHLLHTree : Tree 7 :=
  .fork 1 0x2774 lynx3HHLLHLTree lynx3HHLLHHTree
theorem lynx3HHLLHRun : lynx3HHLLHTree.run (check lynx3Rule) lynx3HHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLLHLRun,lynx3HHLLHHRun⟩
def lynx3HHLLTree : Tree 7 :=
  .fork 2 0xf424 lynx3HHLLLTree lynx3HHLLHTree
theorem lynx3HHLLRun : lynx3HHLLTree.run (check lynx3Rule) lynx3HHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLLLRun,lynx3HHLLHRun⟩
def lynx3HHLHBox : Block 7 := Tree.upper lynx3HHLBox 4 0xc350
def lynx3HHLHTree : Tree 7 :=
  (Bits.readTree 6 0x579c8000000000000000000000000000000000000000010918c3500c35004c2c0000000000000000023b9015c000000000000000006d6061a8061a80003c4030d412123186a0186a00edb800000000000000002576638fc0000000000000000368630d4030d40138fc000000000000000000000588c61a8061a800027c0493e0406e8030d4100880020c39e616000000000000000001fbc3160c000000000000000059e030d4030d4012f1800000000000000005f98e92d0000000000000000189e0c3500c3500007700418738105807a121fb780000000000000000152233b3c00000000000000000f8f186a0186a009f4211c3800000000000000008c10c3500c3500004e8041873c54a00000000000000002eda25206000000000000000038d230d4030d40001dc01e8487776c00000000000000000000af240000000000000000002ec61a8061a802eff0000000000035808000023726800000000000000000000c3500c3500007780927c0f09000000000000000001b562db0500000000000000000801186a0186a00a8a6000000000000000036c043074000000000000000024d630d4030d40001de01e8487a482b88400000000000000000aa5186a0186a00009d00830e7e0e8000000000015e280413df43b800000000000000001f4061a8061a802c37000000000004e42011237e85c00000000000000000d05186a0186a0000ee00f424302080009dd2050700c3504073d0013ba20a3b0027742)
def lynx3HHLHRun : lynx3HHLHTree.run (check lynx3Rule) lynx3HHLHBox = true :=
  by
    decide +kernel
def lynx3HHLTree : Tree 7 :=
  .fork 4 0xc350 lynx3HHLLTree lynx3HHLHTree
theorem lynx3HHLRun : lynx3HHLTree.run (check lynx3Rule) lynx3HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLLRun,lynx3HHLHRun⟩
def lynx3HHHBox : Block 7 := Tree.upper lynx3HHBox 2 0x124f8
def lynx3HHHLBox : Block 7 := Tree.lower lynx3HHHBox 4 0xc350
def lynx3HHHLLBox : Block 7 := Tree.lower lynx3HHHLBox 1 0x2774
def lynx3HHHLLTree : Tree 7 :=
  (Bits.readTree 6 0x1002200000000000000002768ae8780000000000000000109c30d4030d40101a20000000000095a600000000000000000000000000136430d4030d40110b000000000000000002d3e8d08000000000000000001ef030d4030d401adf400000000000000006bf0000000000000000000000100430d4030d40001e00249f0204180186a091485663f0000000000000000129c186a0186a00009d00830e7834c000000000004874000000000000000000000000000c9c186a0186a00e33200000000000000002c788be2c0000000000000000347430d4030d401a702000000000000000070700000000000000000000001f1830d4030d40001e00249f0204160186a090ae563a60000000000000000199c186a0186a00009d00830e703f00061a85080d0155cc3e186000000000003e5e00001145360000000000000000000030d4030d401691800000000000391805e69219880000000000000000226861a8061a803e1700000000000645e00f2b84577000000000000000006e4186a0186a0000ee0009dd2020900c350403240013ba2)
def lynx3HHHLLRun : lynx3HHHLLTree.run (check lynx3Rule) lynx3HHHLLBox = true :=
  by
    decide +kernel
def lynx3HHHLHBox : Block 7 := Tree.upper lynx3HHHLBox 1 0x2774
def lynx3HHHLHLBox : Block 7 := Tree.lower lynx3HHHLHBox 3 0xc350
def lynx3HHHLHLLBox : Block 7 := Tree.lower lynx3HHHLHLBox 0 0x124f8
def lynx3HHHLHLLTree : Tree 7 :=
  (.leaf 0x11af3000000000000000061050000000000000000000000e95186a0186a0)
def lynx3HHHLHLLRun : lynx3HHHLHLLTree.run (check lynx3Rule) lynx3HHHLHLLBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHBox : Block 7 := Tree.upper lynx3HHHLHLBox 0 0x124f8
def lynx3HHHLHLHLBox : Block 7 := Tree.lower lynx3HHHLHLHBox 3 0x61a8
def lynx3HHHLHLHLLBox : Block 7 := Tree.lower lynx3HHHLHLHLBox 2 0x155cc
def lynx3HHHLHLHLLLBox : Block 7 := Tree.lower lynx3HHHLHLHLLBox 0 0x155cc
def lynx3HHHLHLHLLLTree : Tree 7 :=
  (.leaf 0xc4860000000000000000640900000000000000000000018b5186a0186a0)
def lynx3HHHLHLHLLLRun : lynx3HHHLHLHLLLTree.run (check lynx3Rule) lynx3HHHLHLHLLLBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLLHBox : Block 7 := Tree.upper lynx3HHHLHLHLLBox 0 0x155cc
def lynx3HHHLHLHLLHLBox : Block 7 := Tree.lower lynx3HHHLHLHLLHBox 3 0x30d4
def lynx3HHHLHLHLLHLLBox : Block 7 := Tree.lower lynx3HHHLHLHLLHLBox 4 0x61a8
def lynx3HHHLHLHLLHLLTree : Tree 7 :=
  (Bits.readTree 9 0x318cc4c2c000000000000000000001750340000000000000000a29c61a8061a80261601175000000000000000000000b451e00000000000000004f4a30d4030d400020a00830ef22e000000000000000000000b58c80000000000000000493630d4030d40001e0008a16530b0130b0000000000000000000005a6c4000000000000000034bc186a0186a00985804382000000000000000000002af06000000000000000016e78c3500c35006d8489858000000000000000000002c0aa0000000000000000173f8c3500c35004c2c01bb9c000000000000000000014c5340000000000000000b9fc61a8061a800041400830dc08d4004feda61600fac200000000000000000000ac0bc0000000000000000697830d4030d40130b0092cb000000000000000000004f680000000000000000036db186a0186a00010501312d302360030d4505c80041877985800000000000000000158b040d000000000000000019ca0c3500c3500686d000000000000000000005befd0000000000000000343a186a0186a0000ef0041877020c00450b20931013d623cde70000000000000000821b0000000000000000000002953186a0186a0000f0016e3610dca00830e798580000000000000000079fa67bd000000000000000010530c3500c35004390800000000000000007632a0c900000000000000000f1e0c3500c35006e1600000000000000000ae65638800000000000000002d0b186a0186a0000ef013d623020b00830e70328003b2e2)
def lynx3HHHLHLHLLHLLRun : lynx3HHHLHLHLLHLLTree.run (check lynx3Rule) lynx3HHHLHLHLLHLLBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLLHLHBox : Block 7 := Tree.upper lynx3HHHLHLHLLHLBox 4 0x61a8
def lynx3HHHLHLHLLHLHTree : Tree 7 :=
  (Bits.readTree 4 0x15bd600000000000000001bb89af980000000000000000213630d4030d40130b00000000000000000041a519f200000000000000002336186a0186a008af707fa7000000000000000006064d84700000000000000002336186a0186a0001040041877022100830e7a53a00000000000000000ee95638500000000000000001ad9186a0186a0000f0003b2e20369013d623)
def lynx3HHHLHLHLLHLHRun : lynx3HHHLHLHLLHLHTree.run (check lynx3Rule) lynx3HHHLHLHLLHLHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLLHLTree : Tree 7 :=
  .fork 4 0x61a8 lynx3HHHLHLHLLHLLTree lynx3HHHLHLHLLHLHTree
theorem lynx3HHHLHLHLLHLRun : lynx3HHHLHLHLLHLTree.run (check lynx3Rule) lynx3HHHLHLHLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLHLLRun,lynx3HHHLHLHLLHLHRun⟩
def lynx3HHHLHLHLLHHBox : Block 7 := Tree.upper lynx3HHHLHLHLLHBox 3 0x30d4
def lynx3HHHLHLHLLHHTree : Tree 7 :=
  (.leaf 0xe5a0000000000000000000000000000000000000000001a55186a0186a0)
def lynx3HHHLHLHLLHHRun : lynx3HHHLHLHLLHHTree.run (check lynx3Rule) lynx3HHHLHLHLLHHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLLHTree : Tree 7 :=
  .fork 3 0x30d4 lynx3HHHLHLHLLHLTree lynx3HHHLHLHLLHHTree
theorem lynx3HHHLHLHLLHRun : lynx3HHHLHLHLLHTree.run (check lynx3Rule) lynx3HHHLHLHLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLHLRun,lynx3HHHLHLHLLHHRun⟩
def lynx3HHHLHLHLLTree : Tree 7 :=
  .fork 0 0x155cc lynx3HHHLHLHLLLTree lynx3HHHLHLHLLHTree
theorem lynx3HHHLHLHLLRun : lynx3HHHLHLHLLTree.run (check lynx3Rule) lynx3HHHLHLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLLRun,lynx3HHHLHLHLLHRun⟩
def lynx3HHHLHLHLHBox : Block 7 := Tree.upper lynx3HHHLHLHLBox 2 0x155cc
def lynx3HHHLHLHLHTree : Tree 7 :=
  (Bits.readTree 3 0x4c2c000000000000000003f355d7d400000000000000003ee861a8061a80337d800000000000000006b22a822800000000000000000000c3500c3500478009243000000000000000007165630700000000000000001afb186a0186a0081cd00000000000000000ee25ad7600000000000000001383186a0186a0000f0003b2e2021f0061a85033a00830e7)
def lynx3HHHLHLHLHRun : lynx3HHHLHLHLHTree.run (check lynx3Rule) lynx3HHHLHLHLHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHLTree : Tree 7 :=
  .fork 2 0x155cc lynx3HHHLHLHLLTree lynx3HHHLHLHLHTree
theorem lynx3HHHLHLHLRun : lynx3HHHLHLHLTree.run (check lynx3Rule) lynx3HHHLHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLLRun,lynx3HHHLHLHLHRun⟩
def lynx3HHHLHLHHBox : Block 7 := Tree.upper lynx3HHHLHLHBox 3 0x61a8
def lynx3HHHLHLHHTree : Tree 7 :=
  (.leaf 0xfe420000000000000000000000000000000000000000011f7186a0186a0)
def lynx3HHHLHLHHRun : lynx3HHHLHLHHTree.run (check lynx3Rule) lynx3HHHLHLHHBox = true :=
  by
    decide +kernel
def lynx3HHHLHLHTree : Tree 7 :=
  .fork 3 0x61a8 lynx3HHHLHLHLTree lynx3HHHLHLHHTree
theorem lynx3HHHLHLHRun : lynx3HHHLHLHTree.run (check lynx3Rule) lynx3HHHLHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLHLRun,lynx3HHHLHLHHRun⟩
def lynx3HHHLHLTree : Tree 7 :=
  .fork 0 0x124f8 lynx3HHHLHLLTree lynx3HHHLHLHTree
theorem lynx3HHHLHLRun : lynx3HHHLHLTree.run (check lynx3Rule) lynx3HHHLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLLRun,lynx3HHHLHLHRun⟩
def lynx3HHHLHHBox : Block 7 := Tree.upper lynx3HHHLHBox 3 0xc350
def lynx3HHHLHHTree : Tree 7 :=
  (.leaf 0xc3bc0000000000000000000000000000000000000000019c6186a0186a0)
def lynx3HHHLHHRun : lynx3HHHLHHTree.run (check lynx3Rule) lynx3HHHLHHBox = true :=
  by
    decide +kernel
def lynx3HHHLHTree : Tree 7 :=
  .fork 3 0xc350 lynx3HHHLHLTree lynx3HHHLHHTree
theorem lynx3HHHLHRun : lynx3HHHLHTree.run (check lynx3Rule) lynx3HHHLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLHLRun,lynx3HHHLHHRun⟩
def lynx3HHHLTree : Tree 7 :=
  .fork 1 0x2774 lynx3HHHLLTree lynx3HHHLHTree
theorem lynx3HHHLRun : lynx3HHHLTree.run (check lynx3Rule) lynx3HHHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLLRun,lynx3HHHLHRun⟩
def lynx3HHHHBox : Block 7 := Tree.upper lynx3HHHBox 4 0xc350
def lynx3HHHHTree : Tree 7 :=
  (Bits.readTree 3 0x1e3d4000000000000000019f1128f400000000000000001f4061a8061a80214e0000000000059868000018088000000000000000000000c3500c35005eb30000000000021150152743cb000000000000000000000186a0186a00a70000000000107db000004f06000000000000000000000186a0186a0000e80124f81020300c3504031e0027742)
def lynx3HHHHRun : lynx3HHHHTree.run (check lynx3Rule) lynx3HHHHBox = true :=
  by
    decide +kernel
def lynx3HHHTree : Tree 7 :=
  .fork 4 0xc350 lynx3HHHLTree lynx3HHHHTree
theorem lynx3HHHRun : lynx3HHHTree.run (check lynx3Rule) lynx3HHHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHHLRun,lynx3HHHHRun⟩
def lynx3HHTree : Tree 7 :=
  .fork 2 0x124f8 lynx3HHLTree lynx3HHHTree
theorem lynx3HHRun : lynx3HHTree.run (check lynx3Rule) lynx3HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HHLRun,lynx3HHHRun⟩
def lynx3HTree : Tree 7 :=
  .fork 0 0xc350 lynx3HLTree lynx3HHTree
theorem lynx3HRun : lynx3HTree.run (check lynx3Rule) lynx3HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3HLRun,lynx3HHRun⟩
def lynx3Tree : Tree 7 :=
  .fork 2 0xc350 lynx3LTree lynx3HTree
theorem lynx3Run : lynx3Tree.run (check lynx3Rule) lynx3Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx3LRun,lynx3HRun⟩
end
end Wren.Lynx
end Packet617
namespace Packet617
namespace Wren.Lynx
open Bits
open scoped Classical
noncomputable section
def lynx4Rule : Rule := ⟨0x1449c,0x2ee0,0,0xa73c8,0x8ca0,0,0x3e80,0x186a0⟩
def lynx4Box : Block 7 := ![(0x186a0,0x1b580),(0,0x4ee8),(0,0x186a0),(0,0x186a0),(0,0x186a0),(0x10fb,0x16fb),(0,0x1061c)]
def lynx4LBox : Block 7 := Tree.lower lynx4Box 2 0xc350
def lynx4LLBox : Block 7 := Tree.lower lynx4LBox 2 0x61a8
def lynx4LLLBox : Block 7 := Tree.lower lynx4LLBox 2 0x30d4
def lynx4LLLLBox : Block 7 := Tree.lower lynx4LLLBox 4 0xc350
def lynx4LLLLLBox : Block 7 := Tree.lower lynx4LLLLBox 2 0x186a
def lynx4LLLLLLBox : Block 7 := Tree.lower lynx4LLLLLBox 3 0xc350
def lynx4LLLLLLLBox : Block 7 := Tree.lower lynx4LLLLLLBox 1 0x2774
def lynx4LLLLLLLLBox : Block 7 := Tree.lower lynx4LLLLLLLBox 2 0xc35
def lynx4LLLLLLLLLBox : Block 7 := Tree.lower lynx4LLLLLLLLBox 4 0x61a8
def lynx4LLLLLLLLLTree : Tree 7 :=
  (Bits.readTree 2 0xc5bc0000000000000000000081cd40000000000000001368c11d2802977095ee00000000000000000000c31180000000000000001368c0e9fe0167c000f00013ba2b4974000000000000000153d8186a00189b0009000830e7)
def lynx4LLLLLLLLLRun : lynx4LLLLLLLLLTree.run (check lynx4Rule) lynx4LLLLLLLLLBox = true :=
  by
    decide +kernel
def lynx4LLLLLLLLHBox : Block 7 := Tree.upper lynx4LLLLLLLLBox 4 0x61a8
def lynx4LLLLLLLLHTree : Tree 7 :=
  (Bits.readTree 14 0x2b0d4000000000000000000000000000000000000000045fcc61a800a09028d500000000000000000000a0d44000000000000000117f8186a001445000ee0013ba2bb1dd00000000000000011d28186a0014a50009000830e7fa60000000000000000000012ccae00000000000000023a502ee000630a11c1200000000000000000000c36440000000000000002473823bd8092d01271c000000000000000000030c46000000000000039c474a0521d8090c03b4200000000000000000000c31180000000000000001070a186a000b840e084000000000000000000030c460000000000000000418dc61a8002dbc22f9800000000000000000006188c000000000000000085298c350005d9844f600000000000000000000c311800000000000000010d76186a00150f080000e0009dc59d78000000000000000000030c460000000000000000474a061a8002d08003bc02ab99408f406784040d600049edb0c4600000000000000004192861a8002d9000240039561ee2f000000000000000000006188c00000000000000008e94084d0004f98007780493e283248009fdb6188c00000000000163188e940c350006310004800624abe188c000000000001c4808e940c35000631000480041873c000070030d44090e0009dd20a2900061a30b450013ba20c600061a84)
def lynx4LLLLLLLLHRun : lynx4LLLLLLLLHTree.run (check lynx4Rule) lynx4LLLLLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLLLLTree : Tree 7 :=
  .fork 4 0x61a8 lynx4LLLLLLLLLTree lynx4LLLLLLLLHTree
theorem lynx4LLLLLLLLRun : lynx4LLLLLLLLTree.run (check lynx4Rule) lynx4LLLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLLLLRun,lynx4LLLLLLLLHRun⟩
def lynx4LLLLLLLHBox : Block 7 := Tree.upper lynx4LLLLLLLBox 2 0xc35
def lynx4LLLLLLLHTree : Tree 7 :=
  (Bits.readTree 2 0x4c2c000000000000000000000000000000000000000004cb98520801fe4c26160000000104200000000000000000000000000000026fd414f680b122001e200c350b368c10f0306eb80003d00830e7)
def lynx4LLLLLLLHRun : lynx4LLLLLLLHTree.run (check lynx4Rule) lynx4LLLLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx4LLLLLLLLTree lynx4LLLLLLLHTree
theorem lynx4LLLLLLLRun : lynx4LLLLLLLTree.run (check lynx4Rule) lynx4LLLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLLLRun,lynx4LLLLLLLHRun⟩
def lynx4LLLLLLHBox : Block 7 := Tree.upper lynx4LLLLLLBox 1 0x2774
def lynx4LLLLLLHTree : Tree 7 :=
  (Bits.readTree 1 0x22694000000000000000000000000000000000000000026d180d4c8081a010c9d000000000000000000005855800000000000000013dac0753001ae0000f1000c353)
def lynx4LLLLLLHRun : lynx4LLLLLLHTree.run (check lynx4Rule) lynx4LLLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLLTree : Tree 7 :=
  .fork 1 0x2774 lynx4LLLLLLLTree lynx4LLLLLLHTree
theorem lynx4LLLLLLRun : lynx4LLLLLLTree.run (check lynx4Rule) lynx4LLLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLLRun,lynx4LLLLLLHRun⟩
def lynx4LLLLLHBox : Block 7 := Tree.upper lynx4LLLLLBox 3 0xc350
def lynx4LLLLLHTree : Tree 7 :=
  (.leaf 0x2c9800000000000000000000341c1000000000000000108af186a001d36)
def lynx4LLLLLHRun : lynx4LLLLLHTree.run (check lynx4Rule) lynx4LLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLLTree : Tree 7 :=
  .fork 3 0xc350 lynx4LLLLLLTree lynx4LLLLLHTree
theorem lynx4LLLLLRun : lynx4LLLLLTree.run (check lynx4Rule) lynx4LLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLLRun,lynx4LLLLLHRun⟩
def lynx4LLLLHBox : Block 7 := Tree.upper lynx4LLLLBox 2 0x186a
def lynx4LLLLHTree : Tree 7 :=
  (Bits.readTree 4 0x9858000000000000000000000000000ec700000000000898282b3f81dba84c2c0000002ca3c000000000000000000000000000000426002c2841ccec26160000000000000000000000000003d7c000000000023a500ac220a6dc001e201061cf30b000000009bf00000000000000000000000000000011d2809ba209b8c09858000000067900000000000000000000000000000009f3783e3803e38000788030d4281070030d4202240061a824c2c00000001d140000000000000000000000000000004c27854d5025b80261600000000ece00000000000000000000000000000024150170ae16fae001e20186a091d281114e0991e0003d00830e702770027742)
def lynx4LLLLHRun : lynx4LLLLHTree.run (check lynx4Rule) lynx4LLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLLTree : Tree 7 :=
  .fork 2 0x186a lynx4LLLLLTree lynx4LLLLHTree
theorem lynx4LLLLRun : lynx4LLLLTree.run (check lynx4Rule) lynx4LLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLLRun,lynx4LLLLHRun⟩
def lynx4LLLHBox : Block 7 := Tree.upper lynx4LLLBox 4 0xc350
def lynx4LLLHLBox : Block 7 := Tree.lower lynx4LLLHBox 2 0x186a
def lynx4LLLHLLBox : Block 7 := Tree.lower lynx4LLLHLBox 1 0x2774
def lynx4LLLHLLLBox : Block 7 := Tree.lower lynx4LLLHLLBox 3 0xc350
def lynx4LLLHLLLLBox : Block 7 := Tree.lower lynx4LLLHLLLBox 2 0xc35
def lynx4LLLHLLLLLBox : Block 7 := Tree.lower lynx4LLLHLLLLBox 4 0x124f8
def lynx4LLLHLLLLLTree : Tree 7 :=
  (Bits.readTree 14 0x76b20000000000000000000087b520000000000186a011d28186a003aca09a17d0000000000186a011592186a0014180c31180000000000186a0101d014a20025540c31180000000000186a011d2810e19023640995f000000000000000000003fc870000000000186a011d28186a0063b5093820000000000000000000186230000000000030d4023a50290ec048601969000000000000000000006188c00000000000c350080e80c350005a4861fe0000000000000000000186230000000000030d40203a030d400167c1d53800000000000000000006188c00000000000c350080e80c350005be063ec0000000000000000000186230000000000030d40203a030d400284c100001c0013b880484067840408ec0049edb0c460000000000061a804074061a8002cf830c460000000000061a80408b861a800332830c460000000000061a80474a061a80059282000038002771006180cf08080bf80093db011d8072ac382de0009fdb6188c00000000000c35008e940c350006310004800624abe188c00000000000c35008e940c35000631000480041873c000070030d4408810009dd2099c00061a30ab800dbba50b7400f42450c300061a840cec0013ba2)
def lynx4LLLHLLLLLRun : lynx4LLLHLLLLLTree.run (check lynx4Rule) lynx4LLLHLLLLLBox = true :=
  by
    decide +kernel
def lynx4LLLHLLLLHBox : Block 7 := Tree.upper lynx4LLLHLLLLBox 4 0x124f8
def lynx4LLLHLLLLHTree : Tree 7 :=
  (.leaf 0xc31180000000000186a00e09c163780357a)
def lynx4LLLHLLLLHRun : lynx4LLLHLLLLHTree.run (check lynx4Rule) lynx4LLLHLLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLLLLTree : Tree 7 :=
  .fork 4 0x124f8 lynx4LLLHLLLLLTree lynx4LLLHLLLLHTree
theorem lynx4LLLHLLLLRun : lynx4LLLHLLLLTree.run (check lynx4Rule) lynx4LLLHLLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLLLLRun,lynx4LLLHLLLLHRun⟩
def lynx4LLLHLLLHBox : Block 7 := Tree.upper lynx4LLLHLLLBox 2 0xc35
def lynx4LLLHLLLHTree : Tree 7 :=
  (.leaf 0x785f00000000000000000000000000000000000186a0101d0186a0096b1)
def lynx4LLLHLLLHRun : lynx4LLLHLLLHTree.run (check lynx4Rule) lynx4LLLHLLLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLLLTree : Tree 7 :=
  .fork 2 0xc35 lynx4LLLHLLLLTree lynx4LLLHLLLHTree
theorem lynx4LLLHLLLRun : lynx4LLLHLLLTree.run (check lynx4Rule) lynx4LLLHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLLLRun,lynx4LLLHLLLHRun⟩
def lynx4LLLHLLHBox : Block 7 := Tree.upper lynx4LLLHLLBox 3 0xc350
def lynx4LLLHLLHTree : Tree 7 :=
  (.leaf 0x844b40000000000186a0101d0186a001bff)
def lynx4LLLHLLHRun : lynx4LLLHLLHTree.run (check lynx4Rule) lynx4LLLHLLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLLTree : Tree 7 :=
  .fork 3 0xc350 lynx4LLLHLLLTree lynx4LLLHLLHTree
theorem lynx4LLLHLLRun : lynx4LLLHLLTree.run (check lynx4Rule) lynx4LLLHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLLRun,lynx4LLLHLLHRun⟩
def lynx4LLLHLHBox : Block 7 := Tree.upper lynx4LLLHLBox 1 0x2774
def lynx4LLLHLHTree : Tree 7 :=
  (.leaf 0x8fdc00000000000000000000000000000000000186a0101d0186a0075e6)
def lynx4LLLHLHRun : lynx4LLLHLHTree.run (check lynx4Rule) lynx4LLLHLHBox = true :=
  by
    decide +kernel
def lynx4LLLHLTree : Tree 7 :=
  .fork 1 0x2774 lynx4LLLHLLTree lynx4LLLHLHTree
theorem lynx4LLLHLRun : lynx4LLLHLTree.run (check lynx4Rule) lynx4LLLHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLLRun,lynx4LLLHLHRun⟩
def lynx4LLLHHBox : Block 7 := Tree.upper lynx4LLLHBox 2 0x186a
def lynx4LLLHHTree : Tree 7 :=
  (Bits.readTree 1 0x4daf800000000000000000000000000000000000c350080e80c35005ea787b0400000000000000000000000000000000000186a00f9ef186a00bb22000ef0027742)
def lynx4LLLHHRun : lynx4LLLHHTree.run (check lynx4Rule) lynx4LLLHHBox = true :=
  by
    decide +kernel
def lynx4LLLHTree : Tree 7 :=
  .fork 2 0x186a lynx4LLLHLTree lynx4LLLHHTree
theorem lynx4LLLHRun : lynx4LLLHTree.run (check lynx4Rule) lynx4LLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLHLRun,lynx4LLLHHRun⟩
def lynx4LLLTree : Tree 7 :=
  .fork 4 0xc350 lynx4LLLLTree lynx4LLLHTree
theorem lynx4LLLRun : lynx4LLLTree.run (check lynx4Rule) lynx4LLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLLRun,lynx4LLLHRun⟩
def lynx4LLHBox : Block 7 := Tree.upper lynx4LLBox 2 0x30d4
def lynx4LLHTree : Tree 7 :=
  (Bits.readTree 7 0x261600000011e060000000000000003d4400000030d3c1c13830d40285e2130b00000004bb10000000000000005863000000186a00b5a4186a016e5e000f100830e7c350056f68c35008554800288013ba14c2c00000075a1800000000000000195738000000000040740500705007026160000002aa0c0000000000000017c3900000000000203a02803828038001e201061cf30b00000029f1e0000000000000000000000000000001066c15a1c15a1c09858098580000003e55000000000000000278ca8000000000080e80bb800bb8004b0909858000000531c8000000000000002ffc60000000000080e809b2c09b2c04c2c04c2c000000257980000000000000012ebb40000000000474a0405d8405d8004140186a1661600000000000000000000000000182be000000000023a501cf321cf32001e200765c406a400927c6090601061ce0b400186a0930b00000000000000000000000000000000000000000101d0133cc12b94000f1002774208f700c3505)
def lynx4LLHRun : lynx4LLHTree.run (check lynx4Rule) lynx4LLHBox = true :=
  by
    decide +kernel
def lynx4LLTree : Tree 7 :=
  .fork 2 0x30d4 lynx4LLLTree lynx4LLHTree
theorem lynx4LLRun : lynx4LLTree.run (check lynx4Rule) lynx4LLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLLRun,lynx4LLHRun⟩
def lynx4LHBox : Block 7 := Tree.upper lynx4LBox 2 0x61a8
def lynx4LHTree : Tree 7 :=
  (Bits.readTree 4 0x3f4c0000000000000000000000d8500000000000000004cce186a0186a009858000000060e8000000000000000ff59800000c34f03f7a0c3500b6a58007880493e1fe5f80000000000000000480a30d4030d401f0c8c3500c3500001d00493e1807a0013ba17f80800000000000000000000000004f09000000000004a098c3500c35004c2c00000089df40000000000000000000000000000002d69061a8061a80261600000006034000000000000000638f400000000001b33430d4030d40001e201061ce041c0124f870b3f00000000000000007ef4186a0186a00008d002774203e300c3505)
def lynx4LHRun : lynx4LHTree.run (check lynx4Rule) lynx4LHBox = true :=
  by
    decide +kernel
def lynx4LTree : Tree 7 :=
  .fork 2 0x61a8 lynx4LLTree lynx4LHTree
theorem lynx4LRun : lynx4LTree.run (check lynx4Rule) lynx4LBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LLRun,lynx4LHRun⟩
def lynx4HBox : Block 7 := Tree.upper lynx4Box 2 0xc350
def lynx4HLBox : Block 7 := Tree.lower lynx4HBox 2 0x124f8
def lynx4HLLBox : Block 7 := Tree.lower lynx4HLBox 4 0xc350
def lynx4HLLLBox : Block 7 := Tree.lower lynx4HLLBox 1 0x2774
def lynx4HLLLTree : Tree 7 :=
  (.leaf 0xb1c00000000000000000000634ab00000000000000002d74186a0186a0)
def lynx4HLLLRun : lynx4HLLLTree.run (check lynx4Rule) lynx4HLLLBox = true :=
  by
    decide +kernel
def lynx4HLLHBox : Block 7 := Tree.upper lynx4HLLBox 1 0x2774
def lynx4HLLHTree : Tree 7 :=
  (Bits.readTree 12 0x98580000002e488000000000000001ec2b8000000000029040c3500c35004c2c000000000000000000000000001c32800000000000e4c061a8061a802f85c00000000000000000000000000000000000000001022461a8061a80261600fe7000000000000000000000c64d000000000000000006f1c30d4030d401c9e8000000000000000000019a6940000000000000000cc5861a8061a80003bc01142ca08e8000000000000000000015dfa40000000000000001292c61a8061a80003c0043238f0a1000000000000000000006ec46000000000000000034bc186a0186a0000ee003b2e29858000000116f00000000002785900000000000000001a5e0c3500c35004c2c000000000000000000001438f4000000000000000116f461a8061a802d748182b00000000000000000000176f400000000000000000ee4861a8061a8035f1019cdc0000000000000000000177fb8000000000000000108bc61a8061a80004100124f97325c15fc8000000000000000000016ec2c00000000000000013ab461a8061a800041004630ce5c309858000000000000000000002ed5b800000000000000029040c3500c35004bd84157d80000000000000000000150900000000000000000128e061a8061a800041400830dc08d000c3514171001061de2c7000000000000000000003a49c80000000000000001c338c3500c35000077801d97103fe0041873d8898531a00000000000000000000235ec00000000000000002bbc0c3500c35000082008647185248030d42876580186a207f38030d424a790688800000000000000000000213b7000000000000000053af186a0186a00f6d206a5300000000000000000000239ea00000000000000007ef4186a0186a0001040061a85023300f4243136300c3504)
def lynx4HLLHRun : lynx4HLLHTree.run (check lynx4Rule) lynx4HLLHBox = true :=
  by
    decide +kernel
def lynx4HLLTree : Tree 7 :=
  .fork 1 0x2774 lynx4HLLLTree lynx4HLLHTree
theorem lynx4HLLRun : lynx4HLLTree.run (check lynx4Rule) lynx4HLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HLLLRun,lynx4HLLHRun⟩
def lynx4HLHBox : Block 7 := Tree.upper lynx4HLBox 4 0xc350
def lynx4HLHTree : Tree 7 :=
  (Bits.readTree 2 0xc884000000000000000000008676000000000000000003df230d4030d40155bc000000000000000000009a6400000000000000000ca0c61a8061a80003bc03d090e9e90000000000000000000045cb0800000000000000003f88c3500c35006c01e000000000000000017cb186a0186a00008f00f424301aa0027742)
def lynx4HLHRun : lynx4HLHTree.run (check lynx4Rule) lynx4HLHBox = true :=
  by
    decide +kernel
def lynx4HLTree : Tree 7 :=
  .fork 4 0xc350 lynx4HLLTree lynx4HLHTree
theorem lynx4HLRun : lynx4HLTree.run (check lynx4Rule) lynx4HLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HLLRun,lynx4HLHRun⟩
def lynx4HHBox : Block 7 := Tree.upper lynx4HBox 2 0x124f8
def lynx4HHLBox : Block 7 := Tree.lower lynx4HHBox 4 0xc350
def lynx4HHLLBox : Block 7 := Tree.lower lynx4HHLBox 3 0xc350
def lynx4HHLLLBox : Block 7 := Tree.lower lynx4HHLLBox 3 0x61a8
def lynx4HHLLLLBox : Block 7 := Tree.lower lynx4HHLLLBox 1 0x2774
def lynx4HHLLLLTree : Tree 7 :=
  (.leaf 0x2d06000000000000000000009caa500000000000000001049186a0186a0)
def lynx4HHLLLLRun : lynx4HHLLLLTree.run (check lynx4Rule) lynx4HHLLLLBox = true :=
  by
    decide +kernel
def lynx4HHLLLHBox : Block 7 := Tree.upper lynx4HHLLLBox 1 0x2774
def lynx4HHLLLHLBox : Block 7 := Tree.lower lynx4HHLLLHBox 2 0x155cc
def lynx4HHLLLHLTree : Tree 7 :=
  (Bits.readTree 13 0x2bad0000000000000000000000000000000000000000008af861a8061a802616000000059a80000000000c3c54000000000000000030ec30d4030d40130b0074be000000000000000000006b34a0000000000000000268d186a0186a00b98200000000000000000000d66540000000000000000472e30d4030d40001de008a16527380000000000000000000000000000000000000000068ee30d4030d40130b007b1800000000000000000000702e8000000000000000029c9186a0186a00e54600000000000000000000e740a000000000000000050e630d4030d40001de008a16530b0130b0000000000000000000006e65b000000000000000034bc186a0186a0098580525f800000000000000000003a8740254b800000000001a5e0c3500c35004c2c0377b800000000000000000001eba3c2624800000000000d2f061a8061a80261600f92600000000000000000000bcc520000000000000000736830d4030d40130b006b620000000000000000000072c780000000000000000309a186a0186a00985803702800000000000000000003796080000000000000001c150c3500c350000828098969cc2c01def800000000000000000001ad4980000000000000000d2f061a8061a80261600f4cc00000000000000000000dc96a0000000000000000813c30d4030d400020a02625a6046c0061a8a0930033c2020b920024f6c0df40027f6c105600830efb22400000000000000000001c96640000000000000000d2f061a8061a80003bc01142c829dc04f588c330c0061a90377c0186a16795000000000000000000003bcc280000000000000000dac0c3500c350043dc000000000000000000007625900000000000000002949186a0186a0000ef0061a85020a003b2e2126100830e7137e0030d44)
def lynx4HHLLLHLRun : lynx4HHLLLHLTree.run (check lynx4Rule) lynx4HHLLLHLBox = true :=
  by
    decide +kernel
def lynx4HHLLLHHBox : Block 7 := Tree.upper lynx4HHLLLHBox 2 0x155cc
def lynx4HHLLLHHTree : Tree 7 :=
  (.leaf 0x49e60925c0000000000000000000072a9200000000000000000ece186a0186a0)
def lynx4HHLLLHHRun : lynx4HHLLLHHTree.run (check lynx4Rule) lynx4HHLLLHHBox = true :=
  by
    decide +kernel
def lynx4HHLLLHTree : Tree 7 :=
  .fork 2 0x155cc lynx4HHLLLHLTree lynx4HHLLLHHTree
theorem lynx4HHLLLHRun : lynx4HHLLLHTree.run (check lynx4Rule) lynx4HHLLLHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLLHLRun,lynx4HHLLLHHRun⟩
def lynx4HHLLLTree : Tree 7 :=
  .fork 1 0x2774 lynx4HHLLLLTree lynx4HHLLLHTree
theorem lynx4HHLLLRun : lynx4HHLLLTree.run (check lynx4Rule) lynx4HHLLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLLLRun,lynx4HHLLLHRun⟩
def lynx4HHLLHBox : Block 7 := Tree.upper lynx4HHLLBox 3 0x61a8
def lynx4HHLLHTree : Tree 7 :=
  (.leaf 0xc7db000000000000000000000000000000000000000000000186a0186a0)
def lynx4HHLLHRun : lynx4HHLLHTree.run (check lynx4Rule) lynx4HHLLHBox = true :=
  by
    decide +kernel
def lynx4HHLLTree : Tree 7 :=
  .fork 3 0x61a8 lynx4HHLLLTree lynx4HHLLHTree
theorem lynx4HHLLRun : lynx4HHLLTree.run (check lynx4Rule) lynx4HHLLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLLRun,lynx4HHLLHRun⟩
def lynx4HHLHBox : Block 7 := Tree.upper lynx4HHLBox 3 0xc350
def lynx4HHLHTree : Tree 7 :=
  (.leaf 0x3986000000000000000000000000000000000000000000000186a0186a0)
def lynx4HHLHRun : lynx4HHLHTree.run (check lynx4Rule) lynx4HHLHBox = true :=
  by
    decide +kernel
def lynx4HHLTree : Tree 7 :=
  .fork 3 0xc350 lynx4HHLLTree lynx4HHLHTree
theorem lynx4HHLRun : lynx4HHLTree.run (check lynx4Rule) lynx4HHLBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLLRun,lynx4HHLHRun⟩
def lynx4HHHBox : Block 7 := Tree.upper lynx4HHBox 4 0xc350
def lynx4HHHTree : Tree 7 :=
  (.leaf 0x7603000000000000000000005b67d00000000000000000088186a0186a0)
def lynx4HHHRun : lynx4HHHTree.run (check lynx4Rule) lynx4HHHBox = true :=
  by
    decide +kernel
def lynx4HHTree : Tree 7 :=
  .fork 4 0xc350 lynx4HHLTree lynx4HHHTree
theorem lynx4HHRun : lynx4HHTree.run (check lynx4Rule) lynx4HHBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HHLRun,lynx4HHHRun⟩
def lynx4HTree : Tree 7 :=
  .fork 2 0x124f8 lynx4HLTree lynx4HHTree
theorem lynx4HRun : lynx4HTree.run (check lynx4Rule) lynx4HBox = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4HLRun,lynx4HHRun⟩
def lynx4Tree : Tree 7 :=
  .fork 2 0xc350 lynx4LTree lynx4HTree
theorem lynx4Run : lynx4Tree.run (check lynx4Rule) lynx4Box = true :=
  Bool.and_eq_true_iff.mpr ⟨lynx4LRun,lynx4HRun⟩
end
end Wren.Lynx
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Ivy
open Arcs Soft Infer Track Forest
variable {a Q T z m H γ ν β c k E e P J N r F L : ℝ}
lemma system (h : Survey G X Y w l t δ c k (1+e) T) :
    System G (part Y t) (main w t) l δ 1 := by
  have p := h.pos.mono h.sub
  have u := main_pos p t
  have s := (part_sub Y t).trans h.sub
  refine ⟨u,fun _ hi => h.len _ (s hi),?_,?_⟩
  · intro I i n
    rw [card_le_one]
    intro x hx y hy
    by_contra ne
    exact n _ hx _ hy ne (h.cl _ (i hx) _ (i hy))
  intro v nv
  apply (h.pal.subset s v nv).trans
  refine add_le_add (mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr h.hi)) le_rfl
  exact sum_le_sum fun i hi => div_le_div_of_nonneg_left (sq_nonneg _) (u _ hi)
    (main_le h.cut p.nn (part_sub _ _ hi))
lemma bill (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z γ ν β c k e T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ) :
    δ+z-k ≤ E ∧ z-k ≤ δ*(2+1.04*δ+E)*E := by
  have h := p.survey
  have s := system h
  have lo := ir.lower h.sub h.cl (part_sub Y t) p.wc.nn fun _ hi =>
    main_le h.cut p.pos.nn (part_sub _ _ hi)
  have hi := Sharp.last s (gap.mono ((part_sub Y t).trans h.sub)) v.pd.le
    (by linarith only [v.ud]) p.len
  rw [h.mass] at hi lo
  rw [p.len] at lo
  constructor <;> linarith only [lo,hi,p.edge]
lemma small (v : Board δ H m T z Q 3) : z ≤ 0.173 := by
  by_contra! b
  have t : T ≤ 0.332 := by linarith only [v.top,v.base,b]
  have u := v.inc
  norm_num at u
  have l := v.slope (c:=0.111) (by linarith only [t,v.floor])
  linarith only [l,v.ud,b,mul_le_mul_of_nonneg_left
    (show m-1+(2+0.111)*T ≤ 2.819 by linarith only [u,t]) v.pd.le]
def factor (b : ℕ) (δ z T : ℝ) :=
  2+1.04*δ+T+(if b=3 then 3.6 else 6.85)*z
def base (b : ℕ) (z T : ℝ) :=
  if b=3 then 0.305+0.71*T else if b=4 then 0.36+1.72*z else 0.36+0.16*z
def limit (b : ℕ) : ℝ := if b=3 then 1.1 else 1.12
lemma positive (v : Board δ H m T z Q b) :
    2+1.04*δ+T+2*z ≤ factor b δ z T ∧ 0 < factor b δ z T ∧
    0.94*(2+2*z+T) ≤ (1-δ)*factor b δ z T ∧ 0 < base b z T := by
  have q : 2+1.04*δ+T+2*z ≤ factor b δ z T := by
    unfold factor
    split <;> linarith only [v.pz]
  have n : 0 < factor b δ z T := by linarith only [q,v.nt,v.pd,v.pz]
  refine ⟨q,n,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_right v.ud n.le,n,q,v.pd]
  unfold base
  split
  · linarith only [v.nt]
  split <;> linarith only [v.pz]
structure Input (a z r δ T N : ℝ) : Prop where
  na : 0 ≤ a
  nr : 0 ≤ r
  ur : 0.24999*a+r ≤ 1
  maxCost : z*r ≤ δ*N*T
  minCost : δ*N*(δ+(1-a)*z) ≤ z*r
  line : N*(1-a) ≤ r*(1.04*δ+2+T)
  tilted : δ*N*N*(1-a) ≤ r*(δ*N*(1.04*δ+2)+z)
def Valid := ∀ {b : ℕ} {δ H m T z Q a r : ℝ}, b ≠ 3 → Board δ H m T z Q b →
  Input a z r δ T (factor b δ z T) → a ≤ limit b →
  ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T)
lemma normalize (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z (δ*N) ν β c k e T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (pn : 0 < N) (ak : a*z=k) (zr : z*r=δ*N*E) :
    Input a z r δ T N := by
  have na := nonneg_of_mul_nonneg_left (ak.trans_ge p.nk) v.pz
  have nr := nonneg_of_mul_nonneg_right (zr.trans_ge (mul_nonneg p.nγ p.nE)) v.pz
  have ur : 0.24999*a+r ≤ 1 := by
    apply le_of_mul_le_mul_right _ v.pz
    linarith only [ak,zr,p.budget,p.nP,mul_nonneg p.nν p.nJ]
  obtain ⟨lo,hi⟩ := bill v p gap ir
  have sharp : N*(1-a) ≤ r*(1.04*δ+2+E) := by
    apply le_of_mul_le_mul_left _ v.pz
    linarith only [mul_le_mul_of_nonneg_left hi pn.le,congrArg (N*·) ak,
      congrArg (· * (1.04*δ+2+E)) zr]
  refine ⟨na,nr,ur,?_,?_,?_,?_⟩
  · rw [zr]
    exact mul_le_mul_of_nonneg_left p.et p.nγ
  · rw [zr]
    exact mul_le_mul_of_nonneg_left (by linarith only [ak,lo]) p.nγ
  · exact sharp.trans (mul_le_mul_of_nonneg_left (by linarith only [p.et]) nr)
  have cost : δ*N*E ≤ z := by linarith only [zr,mul_le_mul_of_nonneg_left (show r ≤ 1 by linarith only [ur,na]) v.pz.le]
  linarith only [mul_le_mul_of_nonneg_left sharp p.nγ,
    mul_le_mul_of_nonneg_left cost nr]
lemma limit_le (b : ℕ) : limit b ≤ 1.12 := by unfold limit; split <;> norm_num
lemma capacity (v : Board δ H m T z Q b) (ak : a ≤ limit b)
    (eq : c+a*z=1+z) (fv : F ≤ δ^2/2) :
    0 < c ∧ a*z ≤ c ∧ 1-δ+F ≤ c := by
  have u := mul_le_mul_of_nonneg_right (ak.trans (limit_le b)) v.pz.le
  have f : F ≤ 0.002 := by
    linarith only [fv,mul_self_le_mul_self v.pd.le v.ud]
  refine ⟨?_,?_,?_⟩ <;> linarith only [eq,u,v.uz,f,v.ld]
theorem low (cert : Valid) (hb : b ≠ 3) (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z (δ*factor b δ z T) ν β c k e T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (fv : variance Y w t ≤ δ^2/2) (ak : a*z=k) (sm : a ≤ limit b) :
    z ≤ D.total+D.margin Y w (price G X Y w l z (δ*factor b δ z T) ν β t)+δ*z*base b z T := by
  let N := factor b δ z T
  have h := positive v
  have pk : 0 < k := by
    obtain ⟨_,hi⟩ := bill v p gap ir
    have c₀ : δ*(2+1.04*δ+E)*E ≤ δ*N*E :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (by unfold N; linarith only [p.et,h.1,v.pz]) v.pd.le) p.nE
    unfold N at c₀
    linarith only [hi,c₀,p.budget,p.nP,mul_nonneg p.nν p.nJ]
  let r := δ*N*E/z
  have zr : z*r=δ*N*E := mul_div_cancel₀ _ v.pz.ne'
  have y := normalize v p gap ir h.2.1 ak zr
  obtain ⟨s,m,tab⟩ := cert hb v y sm
  obtain ⟨pc,kc,top⟩ := capacity v sm (by rw [ak];exact p.edge) fv
  rw [ak] at kc
  exact Shell.apply_claim p pk (tab.claim v.pd (by linarith only [v.ud]) h.2.1 h.2.2.1
    v.pz.le v.nt pc pk kc top (add_nonneg p.nP (mul_nonneg p.nν p.nJ)) p.nE
    ak (by linarith only [p.edge,ak]) zr)
end Ivy
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Oriole
open Bits (Tree Block Inside)
open Forest Ivy Wren.Lynx
variable {a z r m H Q T N L L₀ : ℝ}
def switch (b : ℕ) : ℝ := if b=3 then 0 else 1
def start (b : ℕ) (z T : ℝ) : ℝ := if b=3 then 0.305+0.71*T else 0.36+0.16*z
lemma charges (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T)) :
    Dues a z r δ T (factor b δ z T) (switch b) (start b z T) (base b z T) := by
  refine ⟨by linarith only [h.ur],sub_nonneg.mpr h.maxCost,sub_nonneg.mpr h.minCost,
    sub_nonneg.mpr h.line,sub_nonneg.mpr h.tilted,?_,?_,?_⟩
  · have s : 3+switch b ≤ (b:ℝ) := by
      have t := v.three
      unfold switch
      split
      · norm_cast
      norm_cast
      omega
    linarith only [mul_le_mul_of_nonneg_right s v.pz.le,v.top,v.az]
  · by_cases y : b=3
    · subst b
      have h := v.roof
      norm_num [switch] at h ⊢
      linarith only [h,v.base]
    simp [switch,y]
  intro i j ni nj ij
  by_cases y : b=3
  · simp [switch,base,start,y]
  let R := (1-δ)*factor b δ z T*δ
  have pr : 0 ≤ R := mul_nonneg (mul_nonneg
    (by linarith only [v.ud]) (Ivy.positive v).2.1.le) v.pd.le
  have normal : 0 ≤ (base b z T-start b z T)+i*(1.026-5*z-1.53*T)+j*(1.026-5*z-2.53*δ) := by
    obtain y₀|y₀ := eq_or_ne b 4
    · subst b
      have a := v.az
      norm_num [base,start] at a ⊢
      linarith only [mul_le_mul_of_nonneg_left (show 4*z+1.53*T ≤ 1.026 by linarith only [a,v.top]) ni,
        mul_le_mul_of_nonneg_left (show 4*z+2.53*δ ≤ 1.026 by linarith only [a,v.start]) nj,
        mul_le_mul_of_nonneg_right ij v.pz.le]
    have up : 5*z ≤ Q :=
      (mul_le_mul_of_nonneg_right (show (5:ℝ) ≤ b by exact_mod_cast
        (show 5 ≤ b by have := v.three;omega)) v.pz.le).trans v.az
    simp only [base,start,if_neg y,if_neg y₀,sub_self,zero_add]
    exact add_nonneg (mul_nonneg ni (by linarith only [up,v.top]))
      (mul_nonneg nj (by linarith only [up,v.start]))
  simp only [switch,if_neg y,one_mul]
  unfold R at pr
  linarith only [mul_nonneg pr normal]
lemma supply (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T))
    (u : a ≤ limit b) (p : Rule) (B : Block 7) (tree : Tree 7)
    (ok : tree.run (check p) B = true)
    (hs : p.S0 ≤ 94000) (hg : p.factor z δ T = factor b δ z T)
    (hr : real p.Reg = switch b) (hb : p.base z T = start b z T)
    (cover : ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,r,w,δ,T]) :
    ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  rw [← hg]
  refine ⟨_,_,use_tree p B tree ok hs h.nr cover ?_ (mul_nonneg h.na v.pz.le) ?_⟩
  · rw [hg,hr,hb]
    exact charges v h
  linarith only [mul_le_mul_of_nonneg_right (u.trans (limit_le _)) v.pz.le,v.uz,v.pz]
def layer0Rule : Rule := ⟨87800,10500,35000,360000,30500,71000,0,0⟩
def layer0Box : Block 7 := ![(0,98000),(0,17300),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer1Rule : Rule := ⟨87000,2800,114500,360000,30500,71000,0,0⟩
def layer1Box : Block 7 := ![(98000,104000),(0,17300),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer2Rule : Rule := ⟨90500,13900,95000,360000,30500,71000,0,0⟩
def layer2Box : Block 7 := ![(104000,110000),(0,17300),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer3Rule : Rule := ⟨91000,15700,0,685000,36000,0,16000,100000⟩
def layer3Box : Block 7 := ![(0,100000),(0,20200),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def layer4Rule : Rule := ⟨83100,12000,0,685000,36000,0,16000,100000⟩
def layer4Box : Block 7 := ![(100000,112000),(0,20200),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def Check (p : Rule) (B : Block 7) := ∃ t : Tree 7, t.run (check p) B = true
lemma land0 (ok : Check layer0Rule layer0Box)
    (v : Board δ H m T z Q 3) (h : Input a z r δ T (factor 3 δ z T))
    (la : 0 ≤ a) (ua : a ≤ 0.98) :
    ∃ s m, Wren.Table a z r δ T s m (factor 3 δ z T) (base 3 z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit];linarith only [ua]) layer0Rule layer0Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer0Rule,Rule.factor,factor,real]
  · norm_num [layer0Rule,switch,real]
  · norm_num [layer0Rule,Rule.base,start,real]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer0Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,Ivy.small v]
lemma land1 (ok : Check layer1Rule layer1Box)
    (v : Board δ H m T z Q 3) (h : Input a z r δ T (factor 3 δ z T))
    (la : 0.98 ≤ a) (ua : a ≤ 1.04) :
    ∃ s m, Wren.Table a z r δ T s m (factor 3 δ z T) (base 3 z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit];linarith only [ua]) layer1Rule layer1Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer1Rule,Rule.factor,factor,real]
  · norm_num [layer1Rule,switch,real]
  · norm_num [layer1Rule,Rule.base,start,real]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer1Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,Ivy.small v]
lemma land2 (ok : Check layer2Rule layer2Box)
    (v : Board δ H m T z Q 3) (h : Input a z r δ T (factor 3 δ z T))
    (la : 1.04 ≤ a) (ua : a ≤ 1.1) :
    ∃ s m, Wren.Table a z r δ T s m (factor 3 δ z T) (base 3 z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit];linarith only [ua]) layer2Rule layer2Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer2Rule,Rule.factor,factor,real]
  · norm_num [layer2Rule,switch,real]
  · norm_num [layer2Rule,Rule.base,start,real]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer2Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,Ivy.small v]
lemma land3 (ok : Check layer3Rule layer3Box)
    (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T))
    (hb : b ≠ 3) (la : 0 ≤ a) (ua : a ≤ 1) :
    ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit,hb];linarith only [ua]) layer3Rule layer3Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer3Rule,Rule.factor,factor,real,hb]
  · norm_num [layer3Rule,switch,real,hb]
  · norm_num [layer3Rule,Rule.base,start,real,hb]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer3Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,v.uz]
lemma land4 (ok : Check layer4Rule layer4Box)
    (v : Board δ H m T z Q b) (h : Input a z r δ T (factor b δ z T))
    (hb : b ≠ 3) (la : 1 ≤ a) (ua : a ≤ 1.12) :
    ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  obtain ⟨tree,t⟩ := ok
  refine supply v h (by norm_num [limit,hb];linarith only [ua]) layer4Rule layer4Box tree t
    (by decide) ?_ ?_ ?_ ?_
  · norm_num [layer4Rule,Rule.factor,factor,real,hb]
  · norm_num [layer4Rule,switch,real,hb]
  · norm_num [layer4Rule,Rule.base,start,real,hb]
  intro t w nt ut nw uw i
  have ur : r ≤ 1 := by linarith only [h.na,h.ur]
  fin_cases i <;> norm_num [layer4Box] <;> constructor <;>
    linarith only [la,ua,nt,ut,nw,uw,h.nr,ur,v.ld,v.ud,v.nt,v.ut,v.pz,v.uz]
theorem verified_ge4
    (t3 : Check layer3Rule layer3Box)
    (t4 : Check layer4Rule layer4Box) :
    ∀ {b : ℕ} {δ H m T z Q a r : ℝ}, b ≠ 3 → Board δ H m T z Q b →
      Input a z r δ T (factor b δ z T) → a ≤ limit b →
      ∃ s m, Wren.Table a z r δ T s m (factor b δ z T) (base b z T) := by
  intro b δ H m T z Q a r g v h u
  rcases le_total a 1 with i|i
  · exact land3 t3 v h g h.na i
  exact land4 t4 v h g i (u.trans (limit_le b))
end Oriole
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
open Wren.Lynx
theorem Oriole.low_ge4 :
    ∀ {b : ℕ} {δ H m T z Q a r : ℝ}, b ≠ 3 → Forest.Board δ H m T z Q b →
      Ivy.Input a z r δ T (Ivy.factor b δ z T) → a ≤ Ivy.limit b →
      ∃ s m, Wren.Table a z r δ T s m (Ivy.factor b δ z T) (Ivy.base b z T) :=
  Oriole.verified_ge4 ⟨lynx3Tree,lynx3Run⟩ ⟨lynx4Tree,lynx4Run⟩
end
end Packet617
namespace Packet617
namespace Wren.Piper
open Bits (Inside Proves Block Tree QR Grid IntWord)
open Lynx (real nn)
noncomputable section
def chip (Gz q0 S0 l0 Pval o0 : ℕ) (B : Block 7) : Bool :=
  let b := 273
  let a0 := IntWord.const 1
  let a1 := IntWord.aff b 3 (B 5).1 (B 5).2
  let a2 := a0.times (IntWord.const 100000)
  let a3 := a2.bump b 3
  let a4 := a3.minus a1
  let a5 := IntWord.const 2
  let a6 := IntWord.const 26
  let a7 := a6.times a1
  let a8 := a5.times (IntWord.const 2500000)
  let a9 := a8.bump b 3
  let a10 := a9.plus a7
  let a11 := IntWord.aff b 1 (B 6).1 (B 6).2
  let a12 := a10.bump b 1
  let a13 := a11.times (IntWord.const 25)
  let a14 := a13.bump b 3
  let a15 := a12.plus a14
  let a16 := IntWord.const Gz
  let a17 := IntWord.const 1
  let a18 := a16.times a17
  let a19 := IntWord.aff b 144 (B 1).1 (B 1).2
  let a20 := a18.times a19
  let a21 := a15.times (IntWord.const 4000)
  let a22 := a21.bump b 144
  let a23 := a20.bump b 3
  let a24 := a23.bump b 1
  let a25 := a22.plus a24
  let a26 := a4.times a25
  let a27 := IntWord.aff b 48 (B 2).1 (B 2).2
  let a28 := IntWord.const q0
  let a29 := a28.times a17
  let a30 := IntWord.aff b 576 (B 0).1 (B 0).2
  let a31 := a30.times a19
  let a32 := a29.times a31
  let a33 := a2.bump b 48
  let a34 := a33.minus a27
  let a35 := a32.times a34
  let a36 := a27.times (IntWord.const 1000000000000000)
  let a37 := a36.bump b 576
  let a38 := a37.bump b 144
  let a39 := a38.plus a35
  let a40 := a2.bump b 576
  let a41 := a30.minus a40
  let a42 := IntWord.const S0
  let a43 := a42.times a17
  let a44 := a40.minus a30
  let a45 := a44.times a19
  let a46 := a0.times (IntWord.const 10000000000)
  let a47 := a46.bump b 576
  let a48 := a47.bump b 144
  let a49 := a48.plus a45
  let a50 := a43.times a49
  let a51 := a0.times (IntWord.const 1000000000000000)
  let a52 := a51.bump b 576
  let a53 := a52.bump b 144
  let a54 := a53.minus a50
  let a55 := a41.times a54
  let a56 := IntWord.const 3
  let a57 := a1.times a56
  let a58 := a55.bump b 3
  let a59 := a57.times (IntWord.const 100000000000000)
  let a60 := a59.bump b 576
  let a61 := a60.bump b 576
  let a62 := a61.bump b 144
  let a63 := a58.plus a62
  let a64 := IntWord.const 2499
  let a65 := a64.times a30
  let a66 := a0.times (IntWord.const 1000000000)
  let a67 := a66.bump b 576
  let a68 := a67.minus a65
  let a69 := IntWord.aff b 24 (B 3).1 (B 3).2
  let a70 := a68.times a69
  let a71 := a63.bump b 24
  let a72 := a70.times (IntWord.const 1000000)
  let a73 := a72.bump b 576
  let a74 := a73.bump b 144
  let a75 := a74.bump b 3
  let a76 := a71.plus a75
  let a77 := IntWord.const l0
  let a78 := a77.times a17
  let a79 := a43.times a78
  let a80 := a5.times a49
  let a81 := a78.times (IntWord.const 100000)
  let a82 := a81.bump b 576
  let a83 := a82.bump b 144
  let a84 := a80.minus a83
  let a85 := a79.times a84
  let a86 := IntWord.const Pval
  let a87 := a86.times a17
  let a88 := a2.minus a87
  let a89 := IntWord.const 75001
  let a90 := IntWord.const 1
  let a91 := IntWord.aff b 12 (B 4).1 (B 4).2
  let a92 := a90.times a91
  let a93 := a89.times (IntWord.const 2)
  let a94 := a93.bump b 12
  let a95 := a94.minus a92
  let a96 := IntWord.const o0
  let a97 := a96.times a17
  let a98 := IntWord.const 24999
  let a99 := a98.times (IntWord.const 2)
  let a100 := a99.bump b 12
  let a101 := a100.minus a92
  let a102 := a97.times a101
  let a103 := a95.times (IntWord.const 100000)
  let a104 := a103.plus a102
  let a105 := a88.times a104
  let a106 := a85.bump b 12
  let a107 := a105.times (IntWord.const 50000)
  let a108 := a107.bump b 576
  let a109 := a108.bump b 144
  let a110 := a106.minus a109
  let a111 := a30.times a110
  let a112 := a76.times (IntWord.const 100000)
  let a113 := a112.bump b 12
  let a114 := a111.bump b 24
  let a115 := a114.bump b 3
  let a116 := a113.plus a115
  let a117 := a39.times a116
  let a118 := a30.times a87
  let a119 := a118.times a35
  let a120 := a2.bump b 12
  let a121 := a120.minus a91
  let a122 := a119.times a121
  let a123 := a122.times (IntWord.const 10000000000)
  let a124 := a123.bump b 576
  let a125 := a124.bump b 144
  let a126 := a125.bump b 24
  let a127 := a126.bump b 3
  let a128 := a117.minus a127
  let a129 := a87.times a31
  let a130 := a129.times a70
  let a131 := a130.times (IntWord.const 10000000000000000)
  let a132 := a131.bump b 576
  let a133 := a132.bump b 144
  let a134 := a133.bump b 48
  let a135 := a134.bump b 12
  let a136 := a135.bump b 3
  let a137 := a128.minus a136
  let a138 := a26.times a137
  let a139 := a80.bump b 1
  let a140 := a11.times (IntWord.const 100000)
  let a141 := a140.bump b 576
  let a142 := a141.bump b 144
  let a143 := a139.plus a142
  let a144 := a5.times a31
  let a145 := a144.times a78
  let a146 := a143.times (IntWord.const 100000)
  let a147 := a145.bump b 1
  let a148 := a146.plus a147
  let a149 := a70.times a148
  let a150 := a30.times a78
  let a151 := a5.times a27
  let a152 := a31.bump b 1
  let a153 := a152.plus a142
  let a154 := a1.times a153
  let a155 := a154.times a78
  let a156 := a151.times (IntWord.const 1000000000000000)
  let a157 := a156.bump b 576
  let a158 := a157.bump b 144
  let a159 := a158.bump b 3
  let a160 := a159.bump b 1
  let a161 := a155.bump b 48
  let a162 := a160.plus a161
  let a163 := a25.times a162
  let a164 := a153.times a78
  let a165 := a80.times (IntWord.const 100000)
  let a166 := a165.bump b 1
  let a167 := a166.plus a164
  let a168 := a167.times a91
  let a169 := a163.bump b 12
  let a170 := a168.times (IntWord.const 10000000000)
  let a171 := a170.bump b 144
  let a172 := a171.bump b 48
  let a173 := a172.bump b 3
  let a174 := a173.bump b 3
  let a175 := a174.bump b 1
  let a176 := a169.plus a175
  let a177 := a150.times a176
  let a178 := a149.times (IntWord.const 100000000000)
  let a179 := a178.bump b 144
  let a180 := a179.bump b 48
  let a181 := a180.bump b 12
  let a182 := a181.bump b 3
  let a183 := a182.bump b 3
  let a184 := a183.bump b 1
  let a185 := a177.bump b 24
  let a186 := a184.plus a185
  let a187 := a43.times a186
  let a188 := a39.times a187
  let a189 := a138.times (IntWord.const 100000)
  let a190 := a189.bump b 48
  let a191 := a190.bump b 1
  let a192 := a188.bump b 3
  let a193 := a191.minus a192
  IntWord.pass b 2304 a193
def chip_ok (Gz q0 S0 l0 Pval o0 : ℕ) : Proves 7 100000 (chip Gz q0 S0 l0 Pval o0) (fun u => 0 ≤ (1-u 5)*(2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*((u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*((u 0-1)*(1-↑(S0)*0.00001*(1+(1-u 0)*u 1))+u 5*0.3+(1-0.2499*u 0)*u 3+u 0*(↑(S0)*0.00001*(↑(l0)*0.00001)*(2*(1+(1-u 0)*u 1)-↑(l0)*0.00001)-(1-↑(Pval)*0.00001)*(0.75001-0.5*u 4+↑(o0)*0.00001*(0.24999-0.5*u 4))))-u 0*(↑(Pval)*0.00001)*(↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(1-u 4)-↑(Pval)*0.00001*(u 0*u 1)*((1-0.2499*u 0)*u 3))-(u 2+↑(q0)*0.00001*(u 0*u 1)*(1-u 2))*(↑(S0)*0.00001*((1-0.2499*u 0)*u 3*(2*(1+(1-u 0)*u 1)+u 6+2*(u 0*u 1)*(↑(l0)*0.00001))+u 0*(↑(l0)*0.00001)*((2+1.04*u 5+u 6+↑(Gz)*0.00001*u 1)*(2*u 2+u 5*(u 0*u 1+u 6)*(↑(l0)*0.00001))+(2*(1+(1-u 0)*u 1)+(u 0*u 1+u 6)*(↑(l0)*0.00001))*u 4)))) := by
  intro u B hx hc
  let s : Fin 7 → ℕ := ![576,144,48,24,12,3,1]
  let b := 273
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p1 := hr 5
  have p2 := p0.scale 100000
  have p3 := p2.lift 5
  have p4 := p3.sub p1 (by decide +kernel)
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p6 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p7 := p6.mul p1
  have p8 := p5.scale 2500000
  have p9 := p8.lift 5
  have p10 := p9.add p7 (by decide +kernel)
  have p11 := hr 6
  have p12 := p10.lift 6
  have p13 := p11.scale 25
  have p14 := p13.lift 5
  have p15 := p12.add p14 (by decide +kernel)
  have p16 := QR.atom (x:=t) (s:=s) (b:=b) Gz 1 (↑Gz) (by simp)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p18 := p16.mul p17
  have p19 := hr 1
  have p20 := p18.mul p19
  have p21 := p15.scale 4000
  have p22 := p21.lift 1
  have p23 := p20.lift 5
  have p24 := p23.lift 6
  have p25 := p22.add p24 (by decide +kernel)
  have p26 := p4.mul p25
  have p27 := hr 2
  have p28 := QR.atom (x:=t) (s:=s) (b:=b) q0 1 (↑q0) (by simp)
  have p29 := p28.mul p17
  have p30 := hr 0
  have p31 := p30.mul p19
  have p32 := p29.mul p31
  have p33 := p2.lift 2
  have p34 := p33.sub p27 (by decide +kernel)
  have p35 := p32.mul p34
  have p36 := p27.scale 1000000000000000
  have p37 := p36.lift 0
  have p38 := p37.lift 1
  have p39 := p38.add p35 (by decide +kernel)
  have p40 := p2.lift 0
  have p41 := p30.sub p40 (by decide +kernel)
  have p42 := QR.atom (x:=t) (s:=s) (b:=b) S0 1 (↑S0) (by simp)
  have p43 := p42.mul p17
  have p44 := p40.sub p30 (by decide +kernel)
  have p45 := p44.mul p19
  have p46 := p0.scale 10000000000
  have p47 := p46.lift 0
  have p48 := p47.lift 1
  have p49 := p48.add p45 (by decide +kernel)
  have p50 := p43.mul p49
  have p51 := p0.scale 1000000000000000
  have p52 := p51.lift 0
  have p53 := p52.lift 1
  have p54 := p53.sub p50 (by decide +kernel)
  have p55 := p41.mul p54
  have p56 := QR.atom (x:=t) (s:=s) (b:=b) 3 10 0.3 (by norm_num)
  have p57 := p1.mul p56
  have p58 := p55.lift 5
  have p59 := p57.scale 100000000000000
  have p60 := p59.lift 0
  have p61 := p60.lift 0
  have p62 := p61.lift 1
  have p63 := p58.add p62 (by decide +kernel)
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 2499 10000 0.2499 (by norm_num)
  have p65 := p64.mul p30
  have p66 := p0.scale 1000000000
  have p67 := p66.lift 0
  have p68 := p67.sub p65 (by decide +kernel)
  have p69 := hr 3
  have p70 := p68.mul p69
  have p71 := p63.lift 3
  have p72 := p70.scale 1000000
  have p73 := p72.lift 0
  have p74 := p73.lift 1
  have p75 := p74.lift 5
  have p76 := p71.add p75 (by decide +kernel)
  have p77 := QR.atom (x:=t) (s:=s) (b:=b) l0 1 (↑l0) (by simp)
  have p78 := p77.mul p17
  have p79 := p43.mul p78
  have p80 := p5.mul p49
  have p81 := p78.scale 100000
  have p82 := p81.lift 0
  have p83 := p82.lift 1
  have p84 := p80.sub p83 (by decide +kernel)
  have p85 := p79.mul p84
  have p86 := QR.atom (x:=t) (s:=s) (b:=b) Pval 1 (↑Pval) (by simp)
  have p87 := p86.mul p17
  have p88 := p2.sub p87 (by decide +kernel)
  have p89 := QR.atom (x:=t) (s:=s) (b:=b) 75001 100000 0.75001 (by norm_num)
  have p90 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p91 := hr 4
  have p92 := p90.mul p91
  have p93 := p89.scale 2
  have p94 := p93.lift 4
  have p95 := p94.sub p92 (by decide +kernel)
  have p96 := QR.atom (x:=t) (s:=s) (b:=b) o0 1 (↑o0) (by simp)
  have p97 := p96.mul p17
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) 24999 100000 0.24999 (by norm_num)
  have p99 := p98.scale 2
  have p100 := p99.lift 4
  have p101 := p100.sub p92 (by decide +kernel)
  have p102 := p97.mul p101
  have p103 := p95.scale 100000
  have p104 := p103.add p102 (by decide +kernel)
  have p105 := p88.mul p104
  have p106 := p85.lift 4
  have p107 := p105.scale 50000
  have p108 := p107.lift 0
  have p109 := p108.lift 1
  have p110 := p106.sub p109 (by decide +kernel)
  have p111 := p30.mul p110
  have p112 := p76.scale 100000
  have p113 := p112.lift 4
  have p114 := p111.lift 3
  have p115 := p114.lift 5
  have p116 := p113.add p115 (by decide +kernel)
  have p117 := p39.mul p116
  have p118 := p30.mul p87
  have p119 := p118.mul p35
  have p120 := p2.lift 4
  have p121 := p120.sub p91 (by decide +kernel)
  have p122 := p119.mul p121
  have p123 := p122.scale 10000000000
  have p124 := p123.lift 0
  have p125 := p124.lift 1
  have p126 := p125.lift 3
  have p127 := p126.lift 5
  have p128 := p117.sub p127 (by decide +kernel)
  have p129 := p87.mul p31
  have p130 := p129.mul p70
  have p131 := p130.scale 10000000000000000
  have p132 := p131.lift 0
  have p133 := p132.lift 1
  have p134 := p133.lift 2
  have p135 := p134.lift 4
  have p136 := p135.lift 5
  have p137 := p128.sub p136 (by decide +kernel)
  have p138 := p26.mul p137
  have p139 := p80.lift 6
  have p140 := p11.scale 100000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p139.add p142 (by decide +kernel)
  have p144 := p5.mul p31
  have p145 := p144.mul p78
  have p146 := p143.scale 100000
  have p147 := p145.lift 6
  have p148 := p146.add p147 (by decide +kernel)
  have p149 := p70.mul p148
  have p150 := p30.mul p78
  have p151 := p5.mul p27
  have p152 := p31.lift 6
  have p153 := p152.add p142 (by decide +kernel)
  have p154 := p1.mul p153
  have p155 := p154.mul p78
  have p156 := p151.scale 1000000000000000
  have p157 := p156.lift 0
  have p158 := p157.lift 1
  have p159 := p158.lift 5
  have p160 := p159.lift 6
  have p161 := p155.lift 2
  have p162 := p160.add p161 (by decide +kernel)
  have p163 := p25.mul p162
  have p164 := p153.mul p78
  have p165 := p80.scale 100000
  have p166 := p165.lift 6
  have p167 := p166.add p164 (by decide +kernel)
  have p168 := p167.mul p91
  have p169 := p163.lift 4
  have p170 := p168.scale 10000000000
  have p171 := p170.lift 1
  have p172 := p171.lift 2
  have p173 := p172.lift 5
  have p174 := p173.lift 5
  have p175 := p174.lift 6
  have p176 := p169.add p175 (by decide +kernel)
  have p177 := p150.mul p176
  have p178 := p149.scale 100000000000
  have p179 := p178.lift 1
  have p180 := p179.lift 2
  have p181 := p180.lift 4
  have p182 := p181.lift 5
  have p183 := p182.lift 5
  have p184 := p183.lift 6
  have p185 := p177.lift 3
  have p186 := p184.add p185 (by decide +kernel)
  have p187 := p43.mul p186
  have p188 := p39.mul p187
  have p189 := p138.scale 100000
  have p190 := p189.lift 2
  have p191 := p190.lift 6
  have p192 := p188.lift 5
  have p193 := p191.sub p192 (by decide +kernel)
  refine p193.yes (m:=2304) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=576) rfl ?_
  refine Grid.next (n:=144) rfl ?_
  refine Grid.next (n:=48) rfl ?_
  refine Grid.next (n:=24) rfl ?_
  refine Grid.next (n:=12) rfl ?_
  refine Grid.next (n:=3) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def digit (n i : ℕ) := (n >>> (i*17)) &&& 131071
def fits (r n : ℕ) (B : Block 7) :=
  let u := digit n 0
  let v := digit n 1
  let x := digit n 2
  let o := digit n 3
  decide (u ≤ v ∧ 0 < v ∧ v ≤ 100000 ∧ x ≤ 100000 ∧ o ≤ 100000) &&
    chip 360000 v r x u o B && chip 685000 v r x u o B
def approve (r : ℕ) (B : Block 7) (n : ℕ) := fits r n B
def bill (a z t e w d T k c s G x : ℝ) :=
  s*(e*(2*c+T+2*k*x)+a*x*(G*(2*t+d*(k+T)*x)+(2*c+(k+T)*x)*w))
def Act (a z t e w d T k c s G p q x o : ℝ) :=
  0 ≤ p ∧ p ≤ q ∧ 0 < q ∧ q ≤ 1 ∧ 0 ≤ x ∧ x ≤ 1 ∧ 0 ≤ o ∧ o ≤ 1 ∧
  0 ≤ (1-d)*G*((t+share q k t)*((a-1)*(1-s*c)+d*0.3+e+
    a*(s*x*(2*c-x)-(1-p)*alt w o))-a*p*share q k t*(1-w)-p*k*e)-
    (t+share q k t)*bill a z t e w d T k c s G x
def Pass (r : ℕ) (b : ℕ) (y : Fin 7 → ℝ) :=
  ∃ p q x o, Act (y 0) (y 1) (y 2) ((1-0.2499*y 0)*y 3) (y 4) (y 5) (y 6)
    (y 0*y 1) (1+(1-y 0)*y 1) (real r)
    (2+1.04*y 5+y 6+real (if b=3 then 360000 else 685000)*y 1) p q x o
lemma proved (r b : ℕ) (y : Fin 7 → ℝ) (B : Block 7) (n : ℕ)
    (h : Inside 100000 B y) (ok : approve r B n = true) : Pass r b y := by
  obtain ⟨s,l⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp s
  obtain ⟨pq,nq,uq,ux,uo⟩ := of_decide_eq_true s
  have top (i : ℕ) (p : i ≤ 100000) : real i ≤ 1 := by
    have z : (i:ℝ) ≤ 100000 := by exact_mod_cast p
    unfold real
    linarith only [z]
  have eq : (digit n 0:ℝ) ≤ digit n 1 := by exact_mod_cast pq
  have pn : (0:ℝ) < digit n 1 := by exact_mod_cast nq
  refine ⟨real (digit n 0),real (digit n 1),real (digit n 2),real (digit n 3),
    nn _,mul_le_mul_of_nonneg_right eq (by norm_num : (0:ℝ) ≤ 0.00001),
    mul_pos pn (by norm_num : (0:ℝ) < 0.00001),top _ uq,nn _,top _ ux,nn _,top _ uo,?_⟩
  split
  · exact chip_ok _ _ _ _ _ _ y B h t
  exact chip_ok _ _ _ _ _ _ y B h l
def Ready (a z d T e s G : ℝ) :=
  0 ≤ s ∧ s ≤ 0.94 ∧ ∀ t w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ w → w ≤ 1 →
    ∃ p q x o, Act a z t e w d T (a*z) (1+(1-a)*z) s G p q x o
variable {a z e d T : ℝ}
lemma use_grid (b r : ℕ) (B : Block 7) (tr : Tree 7) (ok : tr.run (approve r) B = true)
    (hr : r ≤ 94000) (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) (na : 0 ≤ a)
    (grid : ∀ t v w : ℝ, 0 ≤ t → t ≤ 1 → 0 ≤ v → v ≤ 1 → 0 ≤ w → w ≤ 1 →
      Inside 100000 B ![a,z,t,v,w,d,T]) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  have hr' : (r:ℝ) ≤ 94000 := by exact_mod_cast hr
  refine ⟨real r,nn _,by unfold real; linarith only [hr'],?_⟩
  intro t w nt ut nw uw
  have pd : 0 < 1-0.2499*a := by linarith only [ue,na,ne]
  let v := e/(1-0.2499*a)
  have nv : 0 ≤ v := div_nonneg ne pd.le
  have uv : v ≤ 1 := (div_le_one pd).mpr (by linarith only [ue,na])
  have a₁ : (1-0.2499*a)*v=e := mul_div_cancel₀ _ pd.ne'
  have a₂ : 2+1.04*d+T+real (if b=3 then 360000 else 685000)*z = Ivy.factor b d z T := by
    by_cases h : b=3 <;> norm_num [Ivy.factor,h,real]
  have target : Pass r b ![a,z,t,v,w,d,T] :=
    Tree.good (P:=Pass r b) (proved r b) _ (grid t v w nt ut nv uv nw uw) ok
  rw [← a₁,← a₂]
  exact target
def block0 : Block 7 := ![(110000,130000),(0,6000),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def tree0 : Tree 7 :=
  (Bits.readTree 9 0x5f5c35061a8032730d4186a00bd161a830d40000660186a0a01220249f0755e61a830d40148230d4186a00003500c3505a1c2c35061a8030d40e09ca9aad067030d40f393c350219a40012000927cfa5670d4186a00fd29960a9ddd0000d800927cc0260030d4170d4101d0c35016f1c30d4101d0c3501ba9c00120030d4130d410c6bc35012d3430d411d28c3500274030d40e09ca4100954c30d3f2127c3500abec001200493e1402f0030d41004c0001868c06900030d4e03a0bdfb1ecf0407419e8c52590003700c350485a53a980681a13ce474a2c7bc26780004500061a300a8000c353016e00c3505042600186a305d20030d4306340061a8306f500c3503)
def ok0 : tree0.run (approve 86000) block0 = true := by decide +kernel
theorem land0 (b : ℕ) (la : 1.1 ≤ a) (ua : a ≤ 1.3) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  apply use_grid b 86000 _ _ ok0 (by decide) ne ue (by linarith only [la])
  intro t v w lt ht nv uv nw uw i
  fin_cases i <;> norm_num [block0] <;> constructor <;>
    linarith only [la,ua,nz,uz,nt,ut,ld,ud,lt,ht,nv,uv,nw,uw]
def block1 : Block 7 := ![(130000,210000),(0,6000),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def tree1 : Tree 7 :=
  (Bits.readTree 7 0x7d3e1a830d40131db0d4186a00b800c35061a8030d40e09cc350293243dfb547407ee10003600c3505c350407430d406ce80c350407430d4011460c350429430d4042a40004800c350400bc000c35380e816198623e101d03e9492710000dc030d4121e1e9c40165a844495adb01f940003700061a3009a000c353016000c350502bc00186a303920030d4303f40061a83045500c3503)
def ok1 : tree1.run (approve 83500) block1 = true := by decide +kernel
theorem land1 (b : ℕ) (la : 1.3 ≤ a) (ua : a ≤ 2.1) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  apply use_grid b 83500 _ _ ok1 (by decide) ne ue (by linarith only [la])
  intro t v w lt ht nv uv nw uw i
  fin_cases i <;> norm_num [block1] <;> constructor <;>
    linarith only [la,ua,nz,uz,nt,ut,ld,ud,lt,ht,nv,uv,nw,uw]
def block2 : Block 7 := ![(210000,400100),(0,6000),(0,100000),(0,100000),(0,100000),(4347,5883),(0,67100)]
def tree2 : Tree 7 :=
  (Bits.readTree 6 0x1494c35061a803148e1a830d401c139450fa28787d62a710138801063a1a7d0d3e821f201e360b860462804e200aa70003700061a3009a000c35300fd00186a3015f0030d4301c10061a83022200c3503)
def ok2 : tree2.run (approve 75700) block2 = true := by decide +kernel
theorem land2 (b : ℕ) (la : 2.1 ≤ a) (ua : a ≤ 4.001) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  apply use_grid b 75700 _ _ ok2 (by decide) ne ue (by linarith only [la])
  intro t v w lt ht nv uv nw uw i
  fin_cases i <;> norm_num [block2] <;> constructor <;>
    linarith only [la,ua,nz,uz,nt,ut,ld,ud,lt,ht,nv,uv,nw,uw]
theorem prepared (b : ℕ) (la : 1.1 ≤ a) (ua : a ≤ 4.001) (nz : 0 ≤ z) (uz : z ≤ 0.06)
    (nt : 0 ≤ T) (ut : T ≤ 0.671) (ld : 0.04347 ≤ d) (ud : d ≤ 0.05883)
    (ne : 0 ≤ e) (ue : 0.24999*a+e ≤ 1) :
    ∃ s, Ready a z d T e s (Ivy.factor b d z T) := by
  rcases le_total a 1.3 with l|l
  · exact land0 b la l nz uz nt ut ld ud ne ue
  rcases le_total a 2.1 with m|m
  · exact land1 b l m nz uz nt ut ld ud ne ue
  exact land2 b m ua nz uz nt ut ld ud ne ue
end
end Wren.Piper
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Wren.Piper
open Infer Track Forest
variable {a z t e w d T k c s N p q x o W γ E P F J h r u B : ℝ} {ε : ℝ}
def revenue (a z t e w d T k c s N x : ℝ) :=
  (1-d)*N*((a-1)*(1-s*c)+d*0.3+e+a*(s*x*(2*c-x)))-bill a z t e w d T k c s N x
lemma Act.bound (g : Act a z t e w d T k c s N p q x o)
    (uc : c ≤ 1) (pk : 0 < k) (uk : k ≤ 1) (top : 1-d+F ≤ 1)
    (np : 0 ≤ P) (nb : 0 ≤ B)
    (h₀ : Point d z γ 0 0 c k ε P B F J u h t r)
    (pw : w = min 1 (γ*u)) (ng : 0 ≤ (1-d)*N)
    (nz : 0 ≤ z) (ak : a*z=k) (ze : z*e=B) :
    (1-d)*N*(k*(r+γ*u-w)-P) ≤ z*revenue a z t e w d T k c s N x := by
  have h₁ : Point d z γ 0 0 1 k ε P B F (t*(1+2*ε-2*z-t-h)) u h (1*t) r := by
    rw [one_mul]
    exact ⟨h₀.zero,h₀.full.trans uc,h₀.length,h₀.extra,le_rfl,h₀.cap,h₀.large,
      fun i j pi uij h f => h₀.test _ _ pi uij (uc.trans h) f⟩
  obtain ⟨n,y,a₀,b₀,_,_,e₀,f₀,win⟩ := g
  have b₁ := blend zero_lt_one pk uk top np nb h₁ pw h₀.zero (h₀.full.trans uc) n y a₀ b₀ e₀ f₀
  apply le_of_mul_le_mul_left _ (Wren.pos zero_lt_one pk h₀.zero (h₀.full.trans uc) a₀)
  have b₂ : denom 1 q k t * k*(1-p)*alt w o + k*p*share q k t*(1-w)+p*k*B =
      z*(denom 1 q k t*a*(1-p)*alt w o + a*p*share q k t*(1-w) + p*k*e) := by
    rw [← ak,← ze];ring
  rw [b₂] at b₁
  have ch := mul_le_mul_of_nonneg_left b₁ ng
  unfold denom at ch ⊢
  rw [one_mul] at ch ⊢
  unfold revenue
  linarith only [mul_nonneg nz win,ch]
lemma budget (pd : 0 < d) (ud : d < 1) (pg : 0 < N) (ak : a*z=k)
    (cc : 1+(1-a)*z=c) (ze : z*e=d*N*E) :
    (1-d)*N*(d*z*0.3+(k-z)+d*N*E+
      k*Shell.cost d (d*N) c k T E (s/(1-d)) 0 u t x -
      Shell.bound d (d*N) c k T E (s/(1-d)) 0) =
      z*revenue a z t e w d T k c s N x -
      k*(d*N*u-w)*(s*x*(2*c+(k+T)*x)) := by
  have he : E = (z*e)/(d*N) := by
    exact (eq_div_iff (mul_pos pd pg).ne').mpr (by rw [ze,mul_comm])
  have ps := sub_pos.mpr ud
  rw [he,← ak,← cc]
  unfold Shell.cost Shell.rate Shell.bound revenue bill
  field_simp
  ring
lemma Ready.claim (v : Ready a z d T e s N)
    (pd : 0 < d) (ud : d < 1) (pg : 0 < N)
    (wg : 0.94*(2+2*z+T) ≤ (1-d)*N) (nz : 0 ≤ z) (nt : 0 ≤ T)
    (nc : 0 ≤ c) (uc : c ≤ 1) (pk : 0 < k) (uk : k ≤ 1) (top : 1-d+F ≤ 1)
    (np : 0 ≤ P) (ne : 0 ≤ E)
    (ak : a*z=k) (cc : 1+(1-a)*z=c) (ze : z*e=d*N*E) :
    Shell.Claim d z (d*N) c k ε T E P F J (d*z*0.3) (s/(1-d)) 0 := by
  obtain ⟨ns,us,v⟩ := v
  have ps := sub_pos.mpr ud
  have ph := mul_pos ps pg
  refine ⟨div_nonneg ns ps.le,le_rfl,?_⟩
  intro u h f r h₀
  let w := min 1 (d*N*u)
  have nw : 0 ≤ w := le_min zero_le_one (mul_nonneg (mul_pos pd pg).le h₀.length)
  obtain ⟨p,q,x,o,win⟩ := v f w h₀.zero (h₀.full.trans uc) nw (min_le_left _ _)
  rw [ak,cc] at win
  have nx := win.2.2.2.2.1
  have ux := win.2.2.2.2.2.1
  have key := win.bound uc pk uk top np (mul_nonneg (mul_pos pd pg).le ne) h₀ rfl
    ph.le nz ak ze
  have eq := budget (s:=s) (t:=f) (x:=x) (u:=u) (w:=w) (T:=T) pd ud pg ak cc ze
  have ac : c+k=1+z := by linarith only [cc,ak]
  have cap : s*x*(2*c+(k+T)*x) ≤ (1-d)*N := by
    have l : s*x ≤ 0.94 := by linarith only [us,mul_le_mul_of_nonneg_left ux ns]
    have u : 2*c+(k+T)*x ≤ 2+2*z+T := by
      linarith only [ac,pk,mul_le_mul_of_nonneg_left ux (add_nonneg pk.le nt)]
    exact (mul_le_mul l u (by positivity) (by norm_num)).trans wg
  refine ⟨x,nx,ux,?_⟩
  apply le_of_mul_le_mul_left _ ph
  linarith only [key,eq,mul_le_mul_of_nonneg_left cap
    (mul_nonneg pk.le (sub_nonneg.mpr (show w ≤ d*N*u from min_le_right _ _)))]
open Arcs Ivy Soft
theorem small_z {T Q H m ν β E : ℝ} {w l t g : V → ℝ}
    (v : Board δ H m T z Q b)
    (p : Plan G X Y w l t g δ z (δ*factor b δ z T) ν β c k ε T E P J H D)
    (gap : Sharp.Gap X l) (ir : Iris.Bound G X w l δ)
    (fv : variance Y w t ≤ δ^2/2) (ak : a*z=k) (a₁ : 1.1 ≤ a) (a₂ : a ≤ 4.001)
    (sz : z ≤ 0.06) :
    z ≤ D.total+D.margin Y w (price G X Y w l z (δ*factor b δ z T) ν β t)+δ*z*0.3 := by
  have h := Ivy.positive v
  let r := δ*factor b δ z T*E/z
  have zr : z*r=δ*factor b δ z T*E := mul_div_cancel₀ _ v.pz.ne'
  have y := Ivy.normalize v p gap ir h.2.1 ak zr
  obtain ⟨_,r₁⟩ := prepared b a₁ a₂ v.pz.le sz v.nt v.ut v.ld v.ud y.nr y.ur
  have pk : 0 < k := ak.symm.trans_gt (mul_pos (by linarith only [a₁]) v.pz)
  have uc : c ≤ 1 := by
    linarith only [p.edge,ak,mul_le_mul_of_nonneg_right a₁ v.pz.le,v.pz]
  have uk : k ≤ 1 := by
    linarith only [ak,mul_le_mul_of_nonneg_right a₂ v.pz.le,sz]
  have f : 1-δ+variance Y w t ≤ 1 := by
    linarith only [fv,mul_self_le_mul_self v.pd.le v.ud,v.ld]
  exact Shell.apply_claim p pk (r₁.claim v.pd (by linarith only [v.ud]) h.2.1 h.2.2.1
    v.pz.le v.nt p.nc uc pk uk f (add_nonneg p.nP (mul_nonneg p.nν p.nJ)) p.nE
    ak (by linarith only [p.edge,ak]) zr)
end Wren.Piper
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
variable {V W : Type} {X Y Z A B C P L H F : Finset V} {a b k r : ℕ} {x y z : V} {δ : ℝ} {w v t l f g p q : V → ℝ}
variable {G : Web V} {U : Type} {D : Arcs V W} {E : Arcs V U}
variable {J : Finset V} {θ A₀ : ℝ}
namespace Forest.Silo
open Glacier (mix bridged)
variable {δ z q T E h Q H L G N C U V X Y i j x y u v : ℝ} {b : ℕ}
def cut (Q z : ℝ) := (Q-z-0.85*z^2)/2
def left (Q z C q h : ℝ) := Q-z-q-0.85*z^2+C*q^2-2*h
def bill (L G N E h : ℝ) := L+G*E+N*h
def Out (b : ℕ) (δ z T Q L G N C E h : ℝ) : Prop :=
  let v := bill L G N E h
  let r := z-δ*v
  phi (b-1) δ (left Q z C r h) (T+r-E)+v ≤ phi b δ Q T
structure Rate (L G N C : ℝ) : Prop where
  nl : 0 ≤ L
  ul : L ≤ 2
  ng : 0 ≤ G
  ug : G ≤ 4.2
  nn : 0 ≤ N
  un : N ≤ 3.8
  nc : 0 ≤ C
  uc : C ≤ 3.35
structure Ends (b : ℕ) (δ z T Q L G N C : ℝ) : Prop where
  p : Out b δ z T Q L G N C 0 0
  t : Out b δ z T Q L G N C T 0
  h : Out b δ z T Q L G N C 0 (cut Q z)
  u : Out b δ z T Q L G N C T (cut Q z)
lemma kernel (b : ℕ) (x y : ℝ) :
    0 ≤ quad b*x^2+tilt b*x*y+y^2 := by
  by_cases u : b ≤ 3
  · interval_cases b <;> norm_num [quad,tilt]
    all_goals linarith only [sq_nonneg (y+0.4325*x),sq_nonneg x,sq_nonneg y]
  norm_num [quad,tilt,show ¬ b ≤ 2 by omega,show b ≠ 3 by omega]
  linarith only [sq_nonneg (y+0.445*x),sq_nonneg x]
lemma convex (b : ℕ) (δ X Y U V : ℝ) (ni : 0 ≤ i) (ui : i ≤ 1) :
    phi b δ (mix i X Y) (mix i U V) ≤ mix i (phi b δ X U) (phi b δ Y V) := by
  have s := mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui)) (kernel b (X-Y) (U-V))
  unfold phi unit mix at *
  linarith only [s]
lemma p_fare (hb : 2 ≤ b) : 0.8 ≤ fare b := by
  unfold fare
  split_ifs <;> first | omega | norm_num
lemma diff (b : ℕ) (δ X Y U V : ℝ) :
    phi b δ X U - phi b δ Y V =
      (X-Y)*(fare b+quad b*(X+Y)+tilt b*U)+(U-V)*(2+1.04*δ+tilt b*Y+U+V) := by
  unfold phi unit
  ring
lemma increasing (hb : 2 ≤ b) (lx : -0.202 ≤ X) (le : X ≤ Y) (lu : -0.4 ≤ U) :
    phi b δ X U ≤ phi b δ Y U := by
  apply sub_nonneg.mp
  rw [diff,sub_self,zero_mul,add_zero]
  obtain ⟨_,_,nw,uw,nt,ut⟩ := prices b
  apply mul_nonneg (sub_nonneg.mpr le)
  linarith only [p_fare hb,uw,ut,mul_le_mul_of_nonneg_left (by linarith only [lx,le] : -0.404 ≤ Y+X) nw,
    mul_le_mul_of_nonneg_left lu nt]
variable {m e k f r a a' : ℝ} {b : ℕ} (d : Board δ H m T z Q b) (s : Rate L G N C)
include d in
lemma bounds : 0 ≤ cut Q z ∧ cut Q z ≤ 0.459 := by
  unfold cut
  constructor <;> linarith only [d.pz,d.base,d.uq,sq_nonneg z,
    mul_le_mul_of_nonneg_left d.uz d.pz.le]
include d s in
lemma bounded (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z) :
    -0.4 ≤ z-δ*bill L G N E h ∧ z-δ*bill L G N E h ≤ z := by
  have n : 0 ≤ bill L G N E h :=
    add_nonneg (add_nonneg s.nl (mul_nonneg s.ng ne)) (mul_nonneg s.nn nh)
  have u : bill L G N E h ≤ 6.58 := by
    unfold bill
    linarith only [s.ul,mul_le_mul s.ug (et.trans d.ut) ne (by norm_num),
      mul_le_mul s.un (uh.trans (bounds d).2) nh (by norm_num)]
  constructor
  · linarith only [mul_le_mul d.ud u n (by norm_num),d.pz]
  exact sub_le_self _ (mul_nonneg d.pd.le n)
include d s in
lemma span_left (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (lq : -0.4 ≤ q) (uq : q ≤ z) :
    -0.202 ≤ left Q z C q h ∧ left Q z C q h ≤ 1.86 := by
  have sq : q^2 ≤ 0.16 := by
    linarith only [mul_nonneg (sub_nonneg.mpr lq)
      (show 0 ≤ 0.4-q by linarith only [uq,d.uz])]
  unfold left
  unfold cut at uh
  exact ⟨by linarith only [uh,uq,d.uz,mul_nonneg s.nc (sq_nonneg q)],
    by linarith only [d.uq,d.pz,lq,sq_nonneg z,nh,mul_le_mul s.uc sq (sq_nonneg q) (by norm_num)]⟩
include d s in
lemma chord (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (ni : 0 ≤ i) (ui : i ≤ 1)
    (p : Out b δ z T Q L G N C e a)
    (p' : Out b δ z T Q L G N C f a')
    (ce : E=mix i e f) (ch : h=mix i a a') :
    Out b δ z T Q L G N C E h := by
  let u := bill L G N e a
  let v := bill L G N f a'
  let r := z-δ*u
  let t := z-δ*v
  let X := left Q z C r a
  let Y := left Q z C t a'
  let q := z-δ*bill L G N E h
  have a1 : bill L G N E h = mix i u v := by rw [ce,ch];unfold u v bill mix;ring
  have a2 : q = mix i r t := by unfold q r t;rw [a1];unfold mix;ring
  have a3 : T+q-E = mix i (T+r-e) (T+t-f) := by rw [ce,a2];unfold mix;ring
  have a4 : left Q z C q h ≤ mix i X Y := by
    rw [ch,a2]
    unfold X Y left mix
    linarith only [mul_nonneg (mul_nonneg ni (sub_nonneg.mpr ui))
      (mul_nonneg s.nc (sq_nonneg (r-t)))]
  obtain ⟨lq,uq⟩ := bounded d s ne et nh uh
  have p1 := increasing (δ:=δ) (by have := d.three;omega : 2 ≤ b-1)
    (span_left d s nh uh lq uq).1 a4 (show -0.4 ≤ T+q-E by unfold q;linarith only [lq,et])
  have p2 := convex (b-1) δ X Y (T+r-e) (T+t-f) ni ui
  rw [← a3] at p2
  change phi (b-1) δ X (T+r-e)+u ≤ phi b δ Q T at p
  change phi (b-1) δ Y (T+t-f)+v ≤ phi b δ Q T at p'
  change phi (b-1) δ (left Q z C q h) (T+q-E) + _ ≤ _
  rw [a1]
  unfold mix at *
  linarith only [p1,p2,mul_le_mul_of_nonneg_left p (sub_nonneg.mpr ui),
    mul_le_mul_of_nonneg_left p' ni]
include d s in
lemma fill (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (p : Ends b δ z T Q L G N C) :
    Out b δ z T Q L G N C E h := by
  obtain ⟨i,ni,ui,ie⟩ := bridged d.nt ne et
  obtain ⟨j,nj,uj,jh⟩ := bridged (bounds d).1 nh uh
  have e : E = mix i 0 T := by unfold mix;linarith only [ie]
  have u : h = mix j 0 (cut Q z) := by unfold mix;linarith only [jh]
  have h0 := chord d s ne et le_rfl (bounds d).1 ni ui p.p p.t e (by unfold mix;ring)
  have h1 := chord d s ne et (bounds d).1 le_rfl ni ui p.h p.u e (by unfold mix;ring)
  exact chord d s ne et nh uh nj uj h0 h1 (by unfold mix;ring) u
include d s in
lemma slope (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (lr : -0.4 ≤ r) (rq : r ≤ q) (uq : q ≤ z) :
    δ*(phi (b-1) δ (left Q z C q h) (T+q-E) -
      phi (b-1) δ (left Q z C r h) (T+r-E)) ≤ q-r := by
  let X := left Q z C q h
  let Y := left Q z C r h
  let A := fare (b-1)+quad (b-1)*(X+Y)+tilt (b-1)*(T+q-E)
  let B := 2+1.04*δ+tilt (b-1)*Y+(T+q-E)+(T+r-E)
  have n := sub_nonneg.mpr rq
  have b2 : 2 ≤ b-1 := by have := d.three;omega
  obtain ⟨_,uf,nw,uw,nt,ut⟩ := prices (b-1)
  obtain ⟨xl,xu⟩ := span_left d s nh uh (lr.trans rq) uq
  obtain ⟨yl,yu⟩ := span_left d s nh uh lr (rq.trans uq)
  have lx : -0.404 ≤ X+Y := by unfold X Y;linarith only [xl,yl]
  have ux : X+Y ≤ 3.72 := by unfold X Y;linarith only [xu,yu]
  have lt : -0.4 ≤ T+q-E := by linarith only [lr,rq,et]
  have u : T+q-E ≤ 0.873 := by linarith only [d.ut,uq,d.uz,ne]
  have na : 0 ≤ A := by
    unfold A
    linarith only [p_fare b2,uw,ut,mul_le_mul_of_nonneg_left lx nw,mul_le_mul_of_nonneg_left lt nt]
  have ua : A ≤ 4 := by
    unfold A
    linarith only [uf,uw,ut,mul_le_mul_of_nonneg_left ux nw,mul_le_mul_of_nonneg_left u nt]
  have ub : B ≤ 6 := by
    unfold B Y
    linarith only [d.ud,mul_le_mul_of_nonneg_left yu nt,ut,u,rq]
  have ab : (C*(q+r)-1)*A+B ≤ 8 := by
    have h : C*(q+r)-1 ≤ 0.36 := by
      linarith only [s.uc,mul_le_mul_of_nonneg_left
        (show q+r ≤ 0.404 by linarith only [d.uz,uq,rq]) s.nc]
    linarith only [mul_le_mul_of_nonneg_right h na,ua,ub]
  rw [diff]
  change δ*((X-Y)*A+((T+q-E)-(T+r-E))*B) ≤ _
  have xy : X-Y=(q-r)*(C*(q+r)-1) := by unfold X Y left;ring
  rw [xy]
  linarith only [mul_le_mul_of_nonneg_left
    (show δ*((C*(q+r)-1)*A+B) ≤ 1 by linarith only [d.ud,mul_le_mul_of_nonneg_left ab d.pd.le]) n]
include d s in
theorem move (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h) (uh : h ≤ cut Q z)
    (uq : q ≤ z) (cash : z ≤ q+δ*bill L G N E h)
    (p : Ends b δ z T Q L G N C) :
    z-q ≤ δ*(phi b δ Q T-phi (b-1) δ (left Q z C q h) (T+q-E)) := by
  have k := slope d s ne et nh uh (bounded d s ne et nh uh).1 (sub_le_iff_le_add.mpr cash) uq
  have f := fill d s ne et nh uh p
  unfold Out at f
  dsimp only at f
  linarith only [k,mul_le_mul_of_nonneg_left f d.pd.le]
include d s in
lemma block (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h)
    (nq : 0 ≤ q) (uq : q ≤ z) (cash : z ≤ q+δ*bill L G N E h)
    (p : Ends b δ z T Q L G N C)
    (nk : 0 ≤ left Q z C q h)
    (ret : m-(b:ℝ)+q-z ≤ δ*phi (b-1) δ (left Q z C q h) (T+q-E)) :
    False := by
  have small : C*q ≤ 1 := by
    linarith only [mul_le_mul s.uc (uq.trans d.uz) nq (by norm_num)]
  have uh : h ≤ cut Q z := by
    unfold cut
    unfold left at nk
    linarith only [nk,mul_le_mul_of_nonneg_right small nq]
  linarith only [d.fail,ret,move d s ne et nh uh uq cash p]
include d s in
theorem close (ne : 0 ≤ E) (et : E ≤ T) (nh : 0 ≤ h)
    (nq : 0 ≤ q) (uq : q ≤ z) (cash : z ≤ q+δ*bill L G N E h)
    (p : Ends b δ z T Q L G N C)
    (lower : m-(b:ℝ)+q-z ≤ left Q z C q h)
    (cont : 0 ≤ m-(b:ℝ)+q-z →
       m-(b:ℝ)+q-z ≤ δ*phi (b-1) δ (left Q z C q h) (T+q-E)) :
    False := by
  rcases le_total 0 (m-(b:ℝ)+q-z) with a|a
  · exact block d s ne et nh nq uq cash p (a.trans lower) (cont a)
  let r := z-(m-(b:ℝ))
  let v := max 0 (h-(r-q))
  have nv : 0 ≤ v := le_max_left _ _
  have qr : q ≤ r := by unfold r;linarith only [a]
  have nr := nq.trans qr
  have ur : r ≤ z := sub_le_self _ (sub_nonneg.mpr d.bm)
  have pay : z ≤ r+δ*bill L G N E v := by
    have k : δ*N ≤ 1 := by linarith only [mul_le_mul d.ud s.un s.nn (by norm_num)]
    have hv : h-(r-q) ≤ v := le_max_right _ _
    unfold bill at *
    linarith only [cash,mul_le_mul_of_nonneg_left hv (mul_nonneg d.pd.le s.nn),
      mul_le_mul_of_nonneg_right k (sub_nonneg.mpr qr)]
  have nn : 0 ≤ left Q z C r v := by
    unfold left at *
    rcases le_total (h-(r-q)) 0 with y|y
    · rw [show v=0 from max_eq_left y]
      linarith only [d.base,ur,d.pz,mul_le_mul_of_nonneg_left d.uz d.pz.le,
        mul_nonneg s.nc (sq_nonneg r)]
    rw [show v=h-(r-q) from max_eq_right y]
    have pr : m-(b:ℝ)+r-z=0 := by unfold r;ring
    linarith only [pr,lower,mul_le_mul_of_nonneg_left (pow_le_pow_left₀ nq qr 2) s.nc]
  apply block d s ne et nv nr ur pay p nn
  rw [show m-(b:ℝ)+r-z=0 by unfold r;ring]
  have nt : 0 ≤ T+r-E := by linarith only [et,nr]
  exact mul_nonneg d.pd.le (add_nonneg (mul_nonneg (unit_nn _ nn nt) nn)
    (mul_nonneg (by linarith only [d.pd,nt]) nt))
end Forest.Silo
end
end Packet617
namespace Packet617
namespace Forest.Silo.Ferry
open Bits
noncomputable section
structure Card where
  cnt : ℕ
  pri : ℕ
  quad0 : ℕ
  tilt0 : ℕ
  priNext : ℕ
  quadN : ℕ
  tiltN : ℕ
  slopeG : ℕ
  facN : ℕ
  rateN : ℕ
  fixed : ℕ
  linear : ℕ
  turn : ℕ
  addD : ℕ
  offset : ℕ
  u1 : ℕ
  u2 : ℕ
  cube : ℕ
def amount (c : Card) (δ z T W : ℝ) : ℝ :=
  z*(0.001*c.fixed+(0.001*c.linear-2)*z+(0.001*c.turn-1)*T+0.001*c.addD*δ)+
    (0.001*c.offset+0.001*c.u1*z+0.001*c.u2*T)*W
def delta (c : Card) (move deep : ℕ) (δ z T W : ℝ) : ℝ :=
  let Q := (c.cnt:ℝ)*z+W
  let h := (deep:ℝ)*0.5*(Q-z-0.85*z*z)
  let v := amount c δ z T W+
    (2+1.04*δ+T+0.001*c.slopeG*z)*((move:ℝ)*T)+(0.001*c.facN+0.001*c.rateN*z)*h
  let q := z-δ*v
  let R := Q-z-q-0.85*z*z+0.001*c.cube*q*q-2*h
  let U := T+q-(move:ℝ)*T
  (0.001*c.pri+0.001*c.quad0*Q+0.001*c.tilt0*T)*Q+(2+1.04*δ+T)*T-
   ((0.001*c.priNext+0.001*c.quadN*R+0.001*c.tiltN*U)*R+(2+1.04*δ+U)*U)-v
def roof (b : ℕ) (δ z T W : ℝ) :=
  δ*(((b:ℝ)+0.117+T)*((b:ℝ)+0.117+T)-((b:ℝ)+0.117))-((b:ℝ)*z+W)
def top (b : ℕ) (z T W : ℝ) := 1.026-1.53*T-((b:ℝ)*z+W)
def start (b : ℕ) (δ z W : ℝ) := 1.026-2.53*δ-((b:ℝ)*z+W)
def frame (δ z W : ℝ) := W-6.35*δ*z*z
def spare (w0 w1 w2 w3 b : ℕ) (δ z T W : ℝ) :=
  z*(0.00001*w0*roof b δ z T W+0.00001*w1*top b z T W+
    0.00001*w2*start b δ z W+0.00001*w3*frame δ z W)
def ferry (pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW : ℕ) (B : Block 4) : Bool :=
  let b := 629
  let a0 := IntWord.const 1
  let a1 := IntWord.const pri
  let a2 := a0.times a1
  let a3 := IntWord.const quad0
  let a4 := a0.times a3
  let a5 := IntWord.const cnt
  let a6 := IntWord.aff b 1 (B 3).1 (B 3).2
  let a7 := a5.times a6
  let a8 := IntWord.aff b 1053 (B 0).1 (B 0).2
  let a9 := a7.bump b 1053
  let a10 := a8.bump b 1
  let a11 := a9.plus a10
  let a12 := a4.times a11
  let a13 := a2.times (IntWord.const 100000)
  let a14 := a13.bump b 1053
  let a15 := a14.bump b 1
  let a16 := a15.plus a12
  let a17 := IntWord.const tilt0
  let a18 := a0.times a17
  let a19 := IntWord.aff b 13 (B 2).1 (B 2).2
  let a20 := a18.times a19
  let a21 := a16.bump b 13
  let a22 := a20.bump b 1053
  let a23 := a22.bump b 1
  let a24 := a21.plus a23
  let a25 := a24.times a11
  let a26 := IntWord.const 2
  let a27 := IntWord.const 26
  let a28 := IntWord.aff b 117 (B 1).1 (B 1).2
  let a29 := a27.times a28
  let a30 := a26.times (IntWord.const 2500000)
  let a31 := a30.bump b 117
  let a32 := a31.plus a29
  let a33 := a32.bump b 13
  let a34 := a19.times (IntWord.const 25)
  let a35 := a34.bump b 117
  let a36 := a33.plus a35
  let a37 := a36.times a19
  let a38 := a25.bump b 117
  let a39 := a38.bump b 13
  let a40 := a37.times (IntWord.const 40)
  let a41 := a40.bump b 1053
  let a42 := a41.bump b 1053
  let a43 := a42.bump b 1
  let a44 := a43.bump b 1
  let a45 := a39.plus a44
  let a46 := IntWord.const priNext
  let a47 := a0.times a46
  let a48 := IntWord.const quadN
  let a49 := a0.times a48
  let a50 := a6.bump b 1053
  let a51 := a11.minus a50
  let a52 := IntWord.const fixed
  let a53 := a0.times a52
  let a54 := IntWord.const linear
  let a55 := a0.times a54
  let a56 := a26.times (IntWord.const 1000)
  let a57 := a55.minus a56
  let a58 := a57.times a6
  let a59 := a53.times (IntWord.const 100000)
  let a60 := a59.bump b 1
  let a61 := a60.plus a58
  let a62 := IntWord.const turn
  let a63 := a0.times a62
  let a64 := IntWord.const 1
  let a65 := a64.times (IntWord.const 1000)
  let a66 := a63.minus a65
  let a67 := a66.times a19
  let a68 := a61.bump b 13
  let a69 := a67.bump b 1
  let a70 := a68.plus a69
  let a71 := IntWord.const addD
  let a72 := a0.times a71
  let a73 := a72.times a28
  let a74 := a70.bump b 117
  let a75 := a73.bump b 13
  let a76 := a75.bump b 1
  let a77 := a74.plus a76
  let a78 := a6.times a77
  let a79 := IntWord.const offset
  let a80 := a0.times a79
  let a81 := IntWord.const u1
  let a82 := a0.times a81
  let a83 := a82.times a6
  let a84 := a80.times (IntWord.const 100000)
  let a85 := a84.bump b 1
  let a86 := a85.plus a83
  let a87 := IntWord.const u2
  let a88 := a0.times a87
  let a89 := a88.times a19
  let a90 := a86.bump b 13
  let a91 := a89.bump b 1
  let a92 := a90.plus a91
  let a93 := a92.times a8
  let a94 := a78.bump b 1053
  let a95 := a93.bump b 117
  let a96 := a95.bump b 1
  let a97 := a94.plus a96
  let a98 := IntWord.const slopeG
  let a99 := a0.times a98
  let a100 := a99.times a6
  let a101 := a36.times (IntWord.const 40)
  let a102 := a101.bump b 1
  let a103 := a100.bump b 117
  let a104 := a103.bump b 13
  let a105 := a102.plus a104
  let a106 := IntWord.const move
  let a107 := a106.times a19
  let a108 := a105.times a107
  let a109 := a97.bump b 13
  let a110 := a108.bump b 1053
  let a111 := a110.bump b 1
  let a112 := a109.plus a111
  let a113 := IntWord.const facN
  let a114 := a0.times a113
  let a115 := IntWord.const rateN
  let a116 := a0.times a115
  let a117 := a116.times a6
  let a118 := a114.times (IntWord.const 100000)
  let a119 := a118.bump b 1
  let a120 := a119.plus a117
  let a121 := IntWord.const deep
  let a122 := IntWord.const 1
  let a123 := a121.times a122
  let a124 := IntWord.const 17
  let a125 := a124.times a6
  let a126 := a125.times a6
  let a127 := a51.times (IntWord.const 2000000)
  let a128 := a127.bump b 1
  let a129 := a126.bump b 1053
  let a130 := a128.minus a129
  let a131 := a123.times a130
  let a132 := a120.times a131
  let a133 := a112.times (IntWord.const 4000000)
  let a134 := a133.bump b 1
  let a135 := a132.bump b 117
  let a136 := a135.bump b 13
  let a137 := a136.bump b 13
  let a138 := a134.plus a137
  let a139 := a28.times a138
  let a140 := a6.times (IntWord.const 40000000000000000000)
  let a141 := a140.bump b 1053
  let a142 := a141.bump b 117
  let a143 := a142.bump b 117
  let a144 := a143.bump b 13
  let a145 := a144.bump b 13
  let a146 := a145.bump b 1
  let a147 := a146.bump b 1
  let a148 := a147.minus a139
  let a149 := a51.times (IntWord.const 40000000000000000000)
  let a150 := a149.bump b 117
  let a151 := a150.bump b 117
  let a152 := a151.bump b 13
  let a153 := a152.bump b 13
  let a154 := a153.bump b 1
  let a155 := a154.bump b 1
  let a156 := a155.minus a148
  let a157 := a126.times (IntWord.const 20000000000000)
  let a158 := a157.bump b 1053
  let a159 := a158.bump b 117
  let a160 := a159.bump b 117
  let a161 := a160.bump b 13
  let a162 := a161.bump b 13
  let a163 := a162.bump b 1
  let a164 := a156.minus a163
  let a165 := IntWord.const cube
  let a166 := a0.times a165
  let a167 := a166.times a148
  let a168 := a167.times a148
  let a169 := a164.times (IntWord.const 4000000000000000000000000000)
  let a170 := a169.bump b 1053
  let a171 := a170.bump b 117
  let a172 := a171.bump b 117
  let a173 := a172.bump b 13
  let a174 := a173.bump b 13
  let a175 := a174.bump b 1
  let a176 := a175.bump b 1
  let a177 := a176.bump b 1
  let a178 := a177.plus a168
  let a179 := a26.times a131
  let a180 := a179.times (IntWord.const 40000000000000000000000000000000000000000)
  let a181 := a180.bump b 1053
  let a182 := a181.bump b 117
  let a183 := a182.bump b 117
  let a184 := a183.bump b 117
  let a185 := a184.bump b 117
  let a186 := a185.bump b 13
  let a187 := a186.bump b 13
  let a188 := a187.bump b 13
  let a189 := a188.bump b 13
  let a190 := a189.bump b 1
  let a191 := a190.bump b 1
  let a192 := a191.bump b 1
  let a193 := a192.bump b 1
  let a194 := a178.minus a193
  let a195 := a49.times a194
  let a196 := a47.times (IntWord.const 16000000000000000000000000000000000000000000000000000)
  let a197 := a196.bump b 1053
  let a198 := a197.bump b 1053
  let a199 := a198.bump b 117
  let a200 := a199.bump b 117
  let a201 := a200.bump b 117
  let a202 := a201.bump b 117
  let a203 := a202.bump b 13
  let a204 := a203.bump b 13
  let a205 := a204.bump b 13
  let a206 := a205.bump b 13
  let a207 := a206.bump b 1
  let a208 := a207.bump b 1
  let a209 := a208.bump b 1
  let a210 := a209.bump b 1
  let a211 := a210.bump b 1
  let a212 := a211.bump b 1
  let a213 := a212.plus a195
  let a214 := IntWord.const tiltN
  let a215 := a0.times a214
  let a216 := a19.times (IntWord.const 40000000000000000000)
  let a217 := a216.bump b 1053
  let a218 := a217.bump b 117
  let a219 := a218.bump b 117
  let a220 := a219.bump b 13
  let a221 := a220.bump b 1
  let a222 := a221.bump b 1
  let a223 := a222.bump b 1
  let a224 := a223.plus a148
  let a225 := a107.times (IntWord.const 40000000000000000000)
  let a226 := a225.bump b 1053
  let a227 := a226.bump b 117
  let a228 := a227.bump b 117
  let a229 := a228.bump b 13
  let a230 := a229.bump b 1
  let a231 := a230.bump b 1
  let a232 := a231.bump b 1
  let a233 := a224.minus a232
  let a234 := a215.times a233
  let a235 := a234.times (IntWord.const 4000000000000000000000000000)
  let a236 := a235.bump b 1053
  let a237 := a236.bump b 117
  let a238 := a237.bump b 117
  let a239 := a238.bump b 13
  let a240 := a239.bump b 13
  let a241 := a240.bump b 1
  let a242 := a241.bump b 1
  let a243 := a242.bump b 1
  let a244 := a213.plus a243
  let a245 := a244.times a194
  let a246 := a32.times (IntWord.const 1600000000000000000)
  let a247 := a246.bump b 1053
  let a248 := a247.bump b 117
  let a249 := a248.bump b 13
  let a250 := a249.bump b 13
  let a251 := a250.bump b 1
  let a252 := a251.bump b 1
  let a253 := a252.bump b 1
  let a254 := a253.plus a233
  let a255 := a254.times a233
  let a256 := a255.times (IntWord.const 16000000000000000000000000000000000000000000000000000000000)
  let a257 := a256.bump b 1053
  let a258 := a257.bump b 1053
  let a259 := a258.bump b 117
  let a260 := a259.bump b 117
  let a261 := a260.bump b 117
  let a262 := a261.bump b 117
  let a263 := a262.bump b 13
  let a264 := a263.bump b 13
  let a265 := a264.bump b 13
  let a266 := a265.bump b 13
  let a267 := a266.bump b 1
  let a268 := a267.bump b 1
  let a269 := a268.bump b 1
  let a270 := a269.bump b 1
  let a271 := a270.bump b 1
  let a272 := a271.bump b 1
  let a273 := a245.plus a272
  let a274 := a45.times (IntWord.const 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a275 := a274.bump b 1053
  let a276 := a275.bump b 1053
  let a277 := a276.bump b 117
  let a278 := a277.bump b 117
  let a279 := a278.bump b 117
  let a280 := a279.bump b 117
  let a281 := a280.bump b 117
  let a282 := a281.bump b 117
  let a283 := a282.bump b 117
  let a284 := a283.bump b 13
  let a285 := a284.bump b 13
  let a286 := a285.bump b 13
  let a287 := a286.bump b 13
  let a288 := a287.bump b 13
  let a289 := a288.bump b 13
  let a290 := a289.bump b 1
  let a291 := a290.bump b 1
  let a292 := a291.bump b 1
  let a293 := a292.bump b 1
  let a294 := a293.bump b 1
  let a295 := a294.bump b 1
  let a296 := a295.bump b 1
  let a297 := a296.bump b 1
  let a298 := a297.bump b 1
  let a299 := a298.bump b 1
  let a300 := a299.minus a273
  let a301 := a138.times (IntWord.const 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a302 := a301.bump b 1053
  let a303 := a302.bump b 1053
  let a304 := a303.bump b 1053
  let a305 := a304.bump b 117
  let a306 := a305.bump b 117
  let a307 := a306.bump b 117
  let a308 := a307.bump b 117
  let a309 := a308.bump b 117
  let a310 := a309.bump b 117
  let a311 := a310.bump b 117
  let a312 := a311.bump b 13
  let a313 := a312.bump b 13
  let a314 := a313.bump b 13
  let a315 := a314.bump b 13
  let a316 := a315.bump b 13
  let a317 := a316.bump b 13
  let a318 := a317.bump b 1
  let a319 := a318.bump b 1
  let a320 := a319.bump b 1
  let a321 := a320.bump b 1
  let a322 := a321.bump b 1
  let a323 := a322.bump b 1
  let a324 := a323.bump b 1
  let a325 := a324.bump b 1
  let a326 := a325.bump b 1
  let a327 := a300.minus a326
  let a328 := IntWord.const 1
  let a329 := IntWord.const roofW
  let a330 := a328.times a329
  let a331 := IntWord.const 117
  let a332 := a5.times (IntWord.const 1000)
  let a333 := a332.plus a331
  let a334 := a333.times (IntWord.const 100)
  let a335 := a334.bump b 13
  let a336 := a335.plus a19
  let a337 := a336.times a336
  let a338 := a333.times (IntWord.const 10000000)
  let a339 := a338.bump b 13
  let a340 := a339.bump b 13
  let a341 := a337.minus a340
  let a342 := a28.times a341
  let a343 := a342.bump b 1053
  let a344 := a343.bump b 1
  let a345 := a11.times (IntWord.const 10000000000)
  let a346 := a345.bump b 117
  let a347 := a346.bump b 13
  let a348 := a347.bump b 13
  let a349 := a344.minus a348
  let a350 := a330.times a349
  let a351 := IntWord.const topW
  let a352 := a328.times a351
  let a353 := IntWord.const 513
  let a354 := IntWord.const 153
  let a355 := a354.times a19
  let a356 := a353.times (IntWord.const 20000)
  let a357 := a356.bump b 13
  let a358 := a357.minus a355
  let a359 := a358.bump b 1053
  let a360 := a359.bump b 1
  let a361 := a11.times (IntWord.const 100)
  let a362 := a361.bump b 13
  let a363 := a360.minus a362
  let a364 := a352.times a363
  let a365 := a364.times (IntWord.const 100000000)
  let a366 := a365.bump b 117
  let a367 := a366.bump b 13
  let a368 := a350.plus a367
  let a369 := IntWord.const startW
  let a370 := a328.times a369
  let a371 := IntWord.const 253
  let a372 := a371.times a28
  let a373 := a356.bump b 117
  let a374 := a373.minus a372
  let a375 := a374.bump b 1053
  let a376 := a375.bump b 1
  let a377 := a361.bump b 117
  let a378 := a376.minus a377
  let a379 := a370.times a378
  let a380 := a379.times (IntWord.const 100000000)
  let a381 := a380.bump b 13
  let a382 := a381.bump b 13
  let a383 := a368.plus a382
  let a384 := IntWord.const baseW
  let a385 := a328.times a384
  let a386 := IntWord.const 127
  let a387 := a386.times a28
  let a388 := a387.times a6
  let a389 := a388.times a6
  let a390 := a8.times (IntWord.const 200000000000)
  let a391 := a390.bump b 117
  let a392 := a391.bump b 1
  let a393 := a392.bump b 1
  let a394 := a389.bump b 1053
  let a395 := a393.minus a394
  let a396 := a385.times a395
  let a397 := a383.times (IntWord.const 20)
  let a398 := a397.bump b 1
  let a399 := a396.bump b 13
  let a400 := a399.bump b 13
  let a401 := a398.plus a400
  let a402 := a6.times a401
  let a403 := a402.times (IntWord.const 1280000000000000000000000000000000000000000000000000000000000000000000000000000000)
  let a404 := a403.bump b 1053
  let a405 := a404.bump b 1053
  let a406 := a405.bump b 1053
  let a407 := a406.bump b 117
  let a408 := a407.bump b 117
  let a409 := a408.bump b 117
  let a410 := a409.bump b 117
  let a411 := a410.bump b 117
  let a412 := a411.bump b 117
  let a413 := a412.bump b 117
  let a414 := a413.bump b 13
  let a415 := a414.bump b 13
  let a416 := a415.bump b 13
  let a417 := a416.bump b 13
  let a418 := a417.bump b 13
  let a419 := a418.bump b 13
  let a420 := a419.bump b 1
  let a421 := a420.bump b 1
  let a422 := a421.bump b 1
  let a423 := a422.bump b 1
  let a424 := a423.bump b 1
  let a425 := a424.bump b 1
  let a426 := a425.bump b 1
  let a427 := a426.bump b 1
  let a428 := a427.bump b 1
  let a429 := a327.minus a428
  IntWord.pass b 5265 a429
def ferry_ok (pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW : ℕ) : Proves 4 100000 (ferry pri quad0 cnt tilt0 priNext quadN fixed linear turn addD offset u1 u2 slopeG move facN rateN deep cube tiltN roofW topW startW baseW) (fun u => 0 ≤ delta ⟨cnt,pri,quad0,tilt0,priNext,quadN,tiltN,slopeG,facN,rateN,fixed,linear,turn,addD,offset,u1,u2,cube⟩ move deep (u 1) (u 3) (u 2) (u 0) - spare roofW topW startW baseW cnt (u 1) (u 3) (u 2) (u 0)) := by
  intro u B hx hc
  let s : Fin 4 → ℕ := ![1053,117,13,1]
  let b := 629
  obtain ⟨t,ht,hr⟩ := hx.compressed s b
  have p0 := QR.atom (x:=t) (s:=s) (b:=b) 1 1000 0.001 (by norm_num)
  have p1 := QR.atom (x:=t) (s:=s) (b:=b) pri 1 (↑pri) (by simp)
  have p2 := p0.mul p1
  have p3 := QR.atom (x:=t) (s:=s) (b:=b) quad0 1 (↑quad0) (by simp)
  have p4 := p0.mul p3
  have p5 := QR.atom (x:=t) (s:=s) (b:=b) cnt 1 (↑cnt) (by simp)
  have p6 := hr 3
  have p7 := p5.mul p6
  have p8 := hr 0
  have p9 := p7.lift 0
  have p10 := p8.lift 3
  have p11 := p9.add p10 (by decide +kernel)
  have p12 := p4.mul p11
  have p13 := p2.scale 100000
  have p14 := p13.lift 0
  have p15 := p14.lift 3
  have p16 := p15.add p12 (by decide +kernel)
  have p17 := QR.atom (x:=t) (s:=s) (b:=b) tilt0 1 (↑tilt0) (by simp)
  have p18 := p0.mul p17
  have p19 := hr 2
  have p20 := p18.mul p19
  have p21 := p16.lift 2
  have p22 := p20.lift 0
  have p23 := p22.lift 3
  have p24 := p21.add p23 (by decide +kernel)
  have p25 := p24.mul p11
  have p26 := QR.atom (x:=t) (s:=s) (b:=b) 2 1 2 (by norm_num)
  have p27 := QR.atom (x:=t) (s:=s) (b:=b) 26 25 1.04 (by norm_num)
  have p28 := hr 1
  have p29 := p27.mul p28
  have p30 := p26.scale 2500000
  have p31 := p30.lift 1
  have p32 := p31.add p29 (by decide +kernel)
  have p33 := p32.lift 2
  have p34 := p19.scale 25
  have p35 := p34.lift 1
  have p36 := p33.add p35 (by decide +kernel)
  have p37 := p36.mul p19
  have p38 := p25.lift 1
  have p39 := p38.lift 2
  have p40 := p37.scale 40
  have p41 := p40.lift 0
  have p42 := p41.lift 0
  have p43 := p42.lift 3
  have p44 := p43.lift 3
  have p45 := p39.add p44 (by decide +kernel)
  have p46 := QR.atom (x:=t) (s:=s) (b:=b) priNext 1 (↑priNext) (by simp)
  have p47 := p0.mul p46
  have p48 := QR.atom (x:=t) (s:=s) (b:=b) quadN 1 (↑quadN) (by simp)
  have p49 := p0.mul p48
  have p50 := p6.lift 0
  have p51 := p11.sub p50 (by decide +kernel)
  have p52 := QR.atom (x:=t) (s:=s) (b:=b) fixed 1 (↑fixed) (by simp)
  have p53 := p0.mul p52
  have p54 := QR.atom (x:=t) (s:=s) (b:=b) linear 1 (↑linear) (by simp)
  have p55 := p0.mul p54
  have p56 := p26.scale 1000
  have p57 := p55.sub p56 (by decide +kernel)
  have p58 := p57.mul p6
  have p59 := p53.scale 100000
  have p60 := p59.lift 3
  have p61 := p60.add p58 (by decide +kernel)
  have p62 := QR.atom (x:=t) (s:=s) (b:=b) turn 1 (↑turn) (by simp)
  have p63 := p0.mul p62
  have p64 := QR.atom (x:=t) (s:=s) (b:=b) 1 1 1 (by norm_num)
  have p65 := p64.scale 1000
  have p66 := p63.sub p65 (by decide +kernel)
  have p67 := p66.mul p19
  have p68 := p61.lift 2
  have p69 := p67.lift 3
  have p70 := p68.add p69 (by decide +kernel)
  have p71 := QR.atom (x:=t) (s:=s) (b:=b) addD 1 (↑addD) (by simp)
  have p72 := p0.mul p71
  have p73 := p72.mul p28
  have p74 := p70.lift 1
  have p75 := p73.lift 2
  have p76 := p75.lift 3
  have p77 := p74.add p76 (by decide +kernel)
  have p78 := p6.mul p77
  have p79 := QR.atom (x:=t) (s:=s) (b:=b) offset 1 (↑offset) (by simp)
  have p80 := p0.mul p79
  have p81 := QR.atom (x:=t) (s:=s) (b:=b) u1 1 (↑u1) (by simp)
  have p82 := p0.mul p81
  have p83 := p82.mul p6
  have p84 := p80.scale 100000
  have p85 := p84.lift 3
  have p86 := p85.add p83 (by decide +kernel)
  have p87 := QR.atom (x:=t) (s:=s) (b:=b) u2 1 (↑u2) (by simp)
  have p88 := p0.mul p87
  have p89 := p88.mul p19
  have p90 := p86.lift 2
  have p91 := p89.lift 3
  have p92 := p90.add p91 (by decide +kernel)
  have p93 := p92.mul p8
  have p94 := p78.lift 0
  have p95 := p93.lift 1
  have p96 := p95.lift 3
  have p97 := p94.add p96 (by decide +kernel)
  have p98 := QR.atom (x:=t) (s:=s) (b:=b) slopeG 1 (↑slopeG) (by simp)
  have p99 := p0.mul p98
  have p100 := p99.mul p6
  have p101 := p36.scale 40
  have p102 := p101.lift 3
  have p103 := p100.lift 1
  have p104 := p103.lift 2
  have p105 := p102.add p104 (by decide +kernel)
  have p106 := QR.atom (x:=t) (s:=s) (b:=b) move 1 (↑move) (by simp)
  have p107 := p106.mul p19
  have p108 := p105.mul p107
  have p109 := p97.lift 2
  have p110 := p108.lift 0
  have p111 := p110.lift 3
  have p112 := p109.add p111 (by decide +kernel)
  have p113 := QR.atom (x:=t) (s:=s) (b:=b) facN 1 (↑facN) (by simp)
  have p114 := p0.mul p113
  have p115 := QR.atom (x:=t) (s:=s) (b:=b) rateN 1 (↑rateN) (by simp)
  have p116 := p0.mul p115
  have p117 := p116.mul p6
  have p118 := p114.scale 100000
  have p119 := p118.lift 3
  have p120 := p119.add p117 (by decide +kernel)
  have p121 := QR.atom (x:=t) (s:=s) (b:=b) deep 1 (↑deep) (by simp)
  have p122 := QR.atom (x:=t) (s:=s) (b:=b) 1 2 0.5 (by norm_num)
  have p123 := p121.mul p122
  have p124 := QR.atom (x:=t) (s:=s) (b:=b) 17 20 0.85 (by norm_num)
  have p125 := p124.mul p6
  have p126 := p125.mul p6
  have p127 := p51.scale 2000000
  have p128 := p127.lift 3
  have p129 := p126.lift 0
  have p130 := p128.sub p129 (by decide +kernel)
  have p131 := p123.mul p130
  have p132 := p120.mul p131
  have p133 := p112.scale 4000000
  have p134 := p133.lift 3
  have p135 := p132.lift 1
  have p136 := p135.lift 2
  have p137 := p136.lift 2
  have p138 := p134.add p137 (by decide +kernel)
  have p139 := p28.mul p138
  have p140 := p6.scale 40000000000000000000
  have p141 := p140.lift 0
  have p142 := p141.lift 1
  have p143 := p142.lift 1
  have p144 := p143.lift 2
  have p145 := p144.lift 2
  have p146 := p145.lift 3
  have p147 := p146.lift 3
  have p148 := p147.sub p139 (by decide +kernel)
  have p149 := p51.scale 40000000000000000000
  have p150 := p149.lift 1
  have p151 := p150.lift 1
  have p152 := p151.lift 2
  have p153 := p152.lift 2
  have p154 := p153.lift 3
  have p155 := p154.lift 3
  have p156 := p155.sub p148 (by decide +kernel)
  have p157 := p126.scale 20000000000000
  have p158 := p157.lift 0
  have p159 := p158.lift 1
  have p160 := p159.lift 1
  have p161 := p160.lift 2
  have p162 := p161.lift 2
  have p163 := p162.lift 3
  have p164 := p156.sub p163 (by decide +kernel)
  have p165 := QR.atom (x:=t) (s:=s) (b:=b) cube 1 (↑cube) (by simp)
  have p166 := p0.mul p165
  have p167 := p166.mul p148
  have p168 := p167.mul p148
  have p169 := p164.scale 4000000000000000000000000000
  have p170 := p169.lift 0
  have p171 := p170.lift 1
  have p172 := p171.lift 1
  have p173 := p172.lift 2
  have p174 := p173.lift 2
  have p175 := p174.lift 3
  have p176 := p175.lift 3
  have p177 := p176.lift 3
  have p178 := p177.add p168 (by decide +kernel)
  have p179 := p26.mul p131
  have p180 := p179.scale 40000000000000000000000000000000000000000
  have p181 := p180.lift 0
  have p182 := p181.lift 1
  have p183 := p182.lift 1
  have p184 := p183.lift 1
  have p185 := p184.lift 1
  have p186 := p185.lift 2
  have p187 := p186.lift 2
  have p188 := p187.lift 2
  have p189 := p188.lift 2
  have p190 := p189.lift 3
  have p191 := p190.lift 3
  have p192 := p191.lift 3
  have p193 := p192.lift 3
  have p194 := p178.sub p193 (by decide +kernel)
  have p195 := p49.mul p194
  have p196 := p47.scale 16000000000000000000000000000000000000000000000000000
  have p197 := p196.lift 0
  have p198 := p197.lift 0
  have p199 := p198.lift 1
  have p200 := p199.lift 1
  have p201 := p200.lift 1
  have p202 := p201.lift 1
  have p203 := p202.lift 2
  have p204 := p203.lift 2
  have p205 := p204.lift 2
  have p206 := p205.lift 2
  have p207 := p206.lift 3
  have p208 := p207.lift 3
  have p209 := p208.lift 3
  have p210 := p209.lift 3
  have p211 := p210.lift 3
  have p212 := p211.lift 3
  have p213 := p212.add p195 (by decide +kernel)
  have p214 := QR.atom (x:=t) (s:=s) (b:=b) tiltN 1 (↑tiltN) (by simp)
  have p215 := p0.mul p214
  have p216 := p19.scale 40000000000000000000
  have p217 := p216.lift 0
  have p218 := p217.lift 1
  have p219 := p218.lift 1
  have p220 := p219.lift 2
  have p221 := p220.lift 3
  have p222 := p221.lift 3
  have p223 := p222.lift 3
  have p224 := p223.add p148 (by decide +kernel)
  have p225 := p107.scale 40000000000000000000
  have p226 := p225.lift 0
  have p227 := p226.lift 1
  have p228 := p227.lift 1
  have p229 := p228.lift 2
  have p230 := p229.lift 3
  have p231 := p230.lift 3
  have p232 := p231.lift 3
  have p233 := p224.sub p232 (by decide +kernel)
  have p234 := p215.mul p233
  have p235 := p234.scale 4000000000000000000000000000
  have p236 := p235.lift 0
  have p237 := p236.lift 1
  have p238 := p237.lift 1
  have p239 := p238.lift 2
  have p240 := p239.lift 2
  have p241 := p240.lift 3
  have p242 := p241.lift 3
  have p243 := p242.lift 3
  have p244 := p213.add p243 (by decide +kernel)
  have p245 := p244.mul p194
  have p246 := p32.scale 1600000000000000000
  have p247 := p246.lift 0
  have p248 := p247.lift 1
  have p249 := p248.lift 2
  have p250 := p249.lift 2
  have p251 := p250.lift 3
  have p252 := p251.lift 3
  have p253 := p252.lift 3
  have p254 := p253.add p233 (by decide +kernel)
  have p255 := p254.mul p233
  have p256 := p255.scale 16000000000000000000000000000000000000000000000000000000000
  have p257 := p256.lift 0
  have p258 := p257.lift 0
  have p259 := p258.lift 1
  have p260 := p259.lift 1
  have p261 := p260.lift 1
  have p262 := p261.lift 1
  have p263 := p262.lift 2
  have p264 := p263.lift 2
  have p265 := p264.lift 2
  have p266 := p265.lift 2
  have p267 := p266.lift 3
  have p268 := p267.lift 3
  have p269 := p268.lift 3
  have p270 := p269.lift 3
  have p271 := p270.lift 3
  have p272 := p271.lift 3
  have p273 := p245.add p272 (by decide +kernel)
  have p274 := p45.scale 25600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p275 := p274.lift 0
  have p276 := p275.lift 0
  have p277 := p276.lift 1
  have p278 := p277.lift 1
  have p279 := p278.lift 1
  have p280 := p279.lift 1
  have p281 := p280.lift 1
  have p282 := p281.lift 1
  have p283 := p282.lift 1
  have p284 := p283.lift 2
  have p285 := p284.lift 2
  have p286 := p285.lift 2
  have p287 := p286.lift 2
  have p288 := p287.lift 2
  have p289 := p288.lift 2
  have p290 := p289.lift 3
  have p291 := p290.lift 3
  have p292 := p291.lift 3
  have p293 := p292.lift 3
  have p294 := p293.lift 3
  have p295 := p294.lift 3
  have p296 := p295.lift 3
  have p297 := p296.lift 3
  have p298 := p297.lift 3
  have p299 := p298.lift 3
  have p300 := p299.sub p273 (by decide +kernel)
  have p301 := p138.scale 6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p302 := p301.lift 0
  have p303 := p302.lift 0
  have p304 := p303.lift 0
  have p305 := p304.lift 1
  have p306 := p305.lift 1
  have p307 := p306.lift 1
  have p308 := p307.lift 1
  have p309 := p308.lift 1
  have p310 := p309.lift 1
  have p311 := p310.lift 1
  have p312 := p311.lift 2
  have p313 := p312.lift 2
  have p314 := p313.lift 2
  have p315 := p314.lift 2
  have p316 := p315.lift 2
  have p317 := p316.lift 2
  have p318 := p317.lift 3
  have p319 := p318.lift 3
  have p320 := p319.lift 3
  have p321 := p320.lift 3
  have p322 := p321.lift 3
  have p323 := p322.lift 3
  have p324 := p323.lift 3
  have p325 := p324.lift 3
  have p326 := p325.lift 3
  have p327 := p300.sub p326 (by decide +kernel)
  have p328 := QR.atom (x:=t) (s:=s) (b:=b) 1 100000 0.00001 (by norm_num)
  have p329 := QR.atom (x:=t) (s:=s) (b:=b) roofW 1 (↑roofW) (by simp)
  have p330 := p328.mul p329
  have p331 := QR.atom (x:=t) (s:=s) (b:=b) 117 1000 0.117 (by norm_num)
  have p332 := p5.scale 1000
  have p333 := p332.add p331 (by decide +kernel)
  have p334 := p333.scale 100
  have p335 := p334.lift 2
  have p336 := p335.add p19 (by decide +kernel)
  have p337 := p336.mul p336
  have p338 := p333.scale 10000000
  have p339 := p338.lift 2
  have p340 := p339.lift 2
  have p341 := p337.sub p340 (by decide +kernel)
  have p342 := p28.mul p341
  have p343 := p342.lift 0
  have p344 := p343.lift 3
  have p345 := p11.scale 10000000000
  have p346 := p345.lift 1
  have p347 := p346.lift 2
  have p348 := p347.lift 2
  have p349 := p344.sub p348 (by decide +kernel)
  have p350 := p330.mul p349
  have p351 := QR.atom (x:=t) (s:=s) (b:=b) topW 1 (↑topW) (by simp)
  have p352 := p328.mul p351
  have p353 := QR.atom (x:=t) (s:=s) (b:=b) 513 500 1.026 (by norm_num)
  have p354 := QR.atom (x:=t) (s:=s) (b:=b) 153 100 1.53 (by norm_num)
  have p355 := p354.mul p19
  have p356 := p353.scale 20000
  have p357 := p356.lift 2
  have p358 := p357.sub p355 (by decide +kernel)
  have p359 := p358.lift 0
  have p360 := p359.lift 3
  have p361 := p11.scale 100
  have p362 := p361.lift 2
  have p363 := p360.sub p362 (by decide +kernel)
  have p364 := p352.mul p363
  have p365 := p364.scale 100000000
  have p366 := p365.lift 1
  have p367 := p366.lift 2
  have p368 := p350.add p367 (by decide +kernel)
  have p369 := QR.atom (x:=t) (s:=s) (b:=b) startW 1 (↑startW) (by simp)
  have p370 := p328.mul p369
  have p371 := QR.atom (x:=t) (s:=s) (b:=b) 253 100 2.53 (by norm_num)
  have p372 := p371.mul p28
  have p373 := p356.lift 1
  have p374 := p373.sub p372 (by decide +kernel)
  have p375 := p374.lift 0
  have p376 := p375.lift 3
  have p377 := p361.lift 1
  have p378 := p376.sub p377 (by decide +kernel)
  have p379 := p370.mul p378
  have p380 := p379.scale 100000000
  have p381 := p380.lift 2
  have p382 := p381.lift 2
  have p383 := p368.add p382 (by decide +kernel)
  have p384 := QR.atom (x:=t) (s:=s) (b:=b) baseW 1 (↑baseW) (by simp)
  have p385 := p328.mul p384
  have p386 := QR.atom (x:=t) (s:=s) (b:=b) 127 20 6.35 (by norm_num)
  have p387 := p386.mul p28
  have p388 := p387.mul p6
  have p389 := p388.mul p6
  have p390 := p8.scale 200000000000
  have p391 := p390.lift 1
  have p392 := p391.lift 3
  have p393 := p392.lift 3
  have p394 := p389.lift 0
  have p395 := p393.sub p394 (by decide +kernel)
  have p396 := p385.mul p395
  have p397 := p383.scale 20
  have p398 := p397.lift 3
  have p399 := p396.lift 2
  have p400 := p399.lift 2
  have p401 := p398.add p400 (by decide +kernel)
  have p402 := p6.mul p401
  have p403 := p402.scale 1280000000000000000000000000000000000000000000000000000000000000000000000000000000
  have p404 := p403.lift 0
  have p405 := p404.lift 0
  have p406 := p405.lift 0
  have p407 := p406.lift 1
  have p408 := p407.lift 1
  have p409 := p408.lift 1
  have p410 := p409.lift 1
  have p411 := p410.lift 1
  have p412 := p411.lift 1
  have p413 := p412.lift 1
  have p414 := p413.lift 2
  have p415 := p414.lift 2
  have p416 := p415.lift 2
  have p417 := p416.lift 2
  have p418 := p417.lift 2
  have p419 := p418.lift 2
  have p420 := p419.lift 3
  have p421 := p420.lift 3
  have p422 := p421.lift 3
  have p423 := p422.lift 3
  have p424 := p423.lift 3
  have p425 := p424.lift 3
  have p426 := p425.lift 3
  have p427 := p426.lift 3
  have p428 := p427.lift 3
  have p429 := p327.sub p428 (by decide +kernel)
  refine p429.yes (m:=5265) ?_ ht (by decide +kernel) hc
  refine Grid.next (n:=1053) rfl ?_
  refine Grid.next (n:=117) rfl ?_
  refine Grid.next (n:=13) rfl ?_
  refine Grid.next (n:=1) rfl ?_
  exact Grid.empty _ _
def width (i k : ℕ) := i / 1000000^k % 1000000
def accept (c : Card) (move deep : ℕ) (B : Block 4) (i : ℕ) :=
  let w0 := if c.cnt=5 then 0 else width i 0
  let w1 := width i 1
  let w2 := width i 2
  let w3 := if c.cnt=5 then width i 3 else 0
  ferry c.pri c.quad0 c.cnt c.tilt0 c.priNext c.quadN c.fixed c.linear c.turn c.addD c.offset c.u1 c.u2 c.slopeG move c.facN c.rateN deep c.cube c.tiltN w0 w1 w2 w3 B
def Room (b : ℕ) (δ z T W : ℝ) :=
  0 ≤ z ∧ (b ≠ 5 → 0 ≤ roof b δ z T W) ∧ 0 ≤ top b z T W ∧
  0 ≤ start b δ z W ∧ (b=5 → 0 ≤ frame δ z W)
variable {δ z T W : ℝ}
lemma cost {b : ℕ} (h : Room b δ z T W) (i : ℕ) :
    0 ≤ spare (if b=5 then 0 else width i 0) (width i 1) (width i 2)
      (if b=5 then width i 3 else 0) b δ z T W := by
  obtain ⟨nz,p,q,r,s⟩ := h
  unfold spare
  by_cases e : b=5
  · have := s e
    rw [if_pos e,if_pos e,Nat.cast_zero,mul_zero,zero_mul]
    positivity
  have := p e
  rw [if_neg e,if_neg e,Nat.cast_zero,mul_zero,zero_mul]
  positivity
lemma use_grid (c : Card) (move deep : ℕ) {B : Block 4} (t : Tree 4)
    (ok : t.run (accept c move deep) B = true)
    (ins : Inside 100000 B ![W,δ,T,z]) (cond : Room c.cnt δ z T W) :
    0 ≤ delta c move deep δ z T W := by
  refine Tree.good (P:=fun u => Room c.cnt (u 1) (u 3) (u 2) (u 0) →
    0 ≤ delta c move deep (u 1) (u 3) (u 2) (u 0)) ?_ t ins ok cond
  intro u B i h r p
  let w0 := if c.cnt=5 then 0 else width i 0
  let w1 := width i 1
  let w2 := width i 2
  let w3 := if c.cnt=5 then width i 3 else 0
  have a := ferry_ok c.pri c.quad0 c.cnt c.tilt0 c.priNext c.quadN c.fixed c.linear c.turn c.addD c.offset c.u1 c.u2 c.slopeG move c.facN c.rateN deep c.cube c.tiltN w0 w1 w2 w3 u B h r
  exact (cost p i).trans (sub_nonneg.mp a)
def Good (c : Card) (δ z T W : ℝ) :=
  0 ≤ delta c 0 0 δ z T W ∧ 0 ≤ delta c 1 0 δ z T W ∧
  0 ≤ delta c 0 1 δ z T W ∧ 0 ≤ delta c 1 1 δ z T W
def card40 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,450,2000,1000,0,0,0,0,3350⟩
def box40 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,20200)]
def tree400 : Tree 4 :=
  (.leaf 0)
def pass400 : tree400.run (accept card40 0 0) box40 = true := by decide +kernel
private def tree401Sub_0 : Tree 4 := (.fork 2 33550 (.leaf 0) (.leaf 57668000000))
private def pass401Sub_0 : tree401Sub_0.run (accept card40 1 0) (Tree.lower (box40) 3 10100) = true := by decide +kernel
private def tree401Sub_1 : Tree 4 := (.leaf 56095000000)
private def pass401Sub_1 : tree401Sub_1.run (accept card40 1 0) (Tree.upper (box40) 3 10100) = true := by decide +kernel
def tree401 : Tree 4 := (.fork 3 10100 tree401Sub_0 tree401Sub_1)
def pass401 : tree401.run (accept card40 1 0) box40 = true := (Tree.run_fork pass401Sub_0 pass401Sub_1)
def tree402 : Tree 4 :=
  (.leaf 0)
def pass402 : tree402.run (accept card40 0 1) box40 = true := by decide +kernel
private def tree403Sub_0 : Tree 4 := (.fork 2 33550 (.leaf 0) (.leaf 92942000000))
private def pass403Sub_0 : tree403Sub_0.run (accept card40 1 1) (Tree.lower (box40) 3 10100) = true := by decide +kernel
private def tree403Sub_1 : Tree 4 := (.leaf 95361000000)
private def pass403Sub_1 : tree403Sub_1.run (accept card40 1 1) (Tree.upper (box40) 3 10100) = true := by decide +kernel
def tree403 : Tree 4 := (.fork 3 10100 tree403Sub_0 tree403Sub_1)
def pass403 : tree403.run (accept card40 1 1) box40 = true := (Tree.run_fork pass403Sub_0 pass403Sub_1)
theorem result40 (ins : Inside 100000 box40 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card40 δ z T W :=
  ⟨use_grid _ _ _ _ pass400 ins cond,
    use_grid _ _ _ _ pass401 ins cond,
    use_grid _ _ _ _ pass402 ins cond,
    use_grid _ _ _ _ pass403 ins cond⟩
def card41 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,360,3720,1000,0,0,0,0,3018⟩
def box41 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,20200)]
def tree410 : Tree 4 :=
  (.leaf 0)
def pass410 : tree410.run (accept card41 0 0) box41 = true := by decide +kernel
private def tree411Sub_0 : Tree 4 := (.fork 2 33550 (.leaf 0) (.leaf 74712000000))
private def pass411Sub_0 : tree411Sub_0.run (accept card41 1 0) (Tree.lower (box41) 3 10100) = true := by decide +kernel
private def tree411Sub_1 : Tree 4 := (.leaf 71350000000)
private def pass411Sub_1 : tree411Sub_1.run (accept card41 1 0) (Tree.upper (box41) 3 10100) = true := by decide +kernel
def tree411 : Tree 4 := (.fork 3 10100 tree411Sub_0 tree411Sub_1)
def pass411 : tree411.run (accept card41 1 0) box41 = true := (Tree.run_fork pass411Sub_0 pass411Sub_1)
def tree412 : Tree 4 :=
  (.leaf 0)
def pass412 : tree412.run (accept card41 0 1) box41 = true := by decide +kernel
private def tree413Sub_0 : Tree 4 := (.leaf 0)
private def pass413Sub_0 : tree413Sub_0.run (accept card41 1 1) (Tree.lower (Tree.lower (box41) 3 10100) 2 33550) = true := by decide +kernel
private def tree413Sub_1 : Tree 4 := (.leaf 0)
private def pass413Sub_1 : tree413Sub_1.run (accept card41 1 1) (Tree.lower (Tree.upper (Tree.lower (box41) 3 10100) 2 33550) 3 5050) = true := by decide +kernel
private def tree413Sub_2 : Tree 4 := (.leaf 84673000000)
private def pass413Sub_2 : tree413Sub_2.run (accept card41 1 1) (Tree.lower (Tree.lower (Tree.upper (Tree.upper (Tree.lower (box41) 3 10100) 2 33550) 3 5050) 2 50325) 3 7575) = true := by decide +kernel
private def tree413Sub_3 : Tree 4 := (.fork 2 41937 (.leaf 78126000000) (.leaf 97396000000))
private def pass413Sub_3 : tree413Sub_3.run (accept card41 1 1) (Tree.upper (Tree.lower (Tree.upper (Tree.upper (Tree.lower (box41) 3 10100) 2 33550) 3 5050) 2 50325) 3 7575) = true := by decide +kernel
private def tree413Sub_4 : Tree 4 := (.leaf 205457000000)
private def pass413Sub_4 : tree413Sub_4.run (accept card41 1 1) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (box41) 3 10100) 2 33550) 3 5050) 2 50325) = true := by decide +kernel
private def tree413Sub_5 : Tree 4 := (.fork 2 33550 (.leaf 0) (.leaf 105247000000))
private def pass413Sub_5 : tree413Sub_5.run (accept card41 1 1) (Tree.upper (box41) 3 10100) = true := by decide +kernel
def tree413 : Tree 4 := (.fork 3 10100 (.fork 2 33550 tree413Sub_0 (.fork 3 5050 tree413Sub_1 (.fork 2 50325 (.fork 3 7575 tree413Sub_2 tree413Sub_3) tree413Sub_4))) tree413Sub_5)
def pass413 : tree413.run (accept card41 1 1) box41 = true := (Tree.run_fork (Tree.run_fork pass413Sub_0 (Tree.run_fork pass413Sub_1 (Tree.run_fork (Tree.run_fork pass413Sub_2 pass413Sub_3) pass413Sub_4))) pass413Sub_5)
theorem result41 (ins : Inside 100000 box41 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card41 δ z T W :=
  ⟨use_grid _ _ _ _ pass410 ins cond,
    use_grid _ _ _ _ pass411 ins cond,
    use_grid _ _ _ _ pass412 ins cond,
    use_grid _ _ _ _ pass413 ins cond⟩
def card42 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,300,2000,1000,0,0,0,0,3222⟩
def box42 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(0,6000)]
def tree420 : Tree 4 :=
  (.leaf 0)
def pass420 : tree420.run (accept card42 0 0) box42 = true := by decide +kernel
def tree421 : Tree 4 :=
  (.leaf 0)
def pass421 : tree421.run (accept card42 1 0) box42 = true := by decide +kernel
def tree422 : Tree 4 :=
  (.leaf 0)
def pass422 : tree422.run (accept card42 0 1) box42 = true := by decide +kernel
def tree423 : Tree 4 :=
  (.leaf 0)
def pass423 : tree423.run (accept card42 1 1) box42 = true := by decide +kernel
theorem result42 (ins : Inside 100000 box42 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card42 δ z T W :=
  ⟨use_grid _ _ _ _ pass420 ins cond,
    use_grid _ _ _ _ pass421 ins cond,
    use_grid _ _ _ _ pass422 ins cond,
    use_grid _ _ _ _ pass423 ins cond⟩
def card43 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,430,3900,240,5000,182,2680,320,3222⟩
def box43 : Block 4 := ![(0,91700),(4347,5883),(0,67100),(6000,20200)]
private def tree430Sub_0 : Tree 4 := (.leaf 0)
private def pass430Sub_0 : tree430Sub_0.run (accept card43 0 0) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 16775) = true := by decide +kernel
private def tree430Sub_1 : Tree 4 := (.leaf 0)
private def pass430Sub_1 : tree430Sub_1.run (accept card43 0 0) (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 16775) 3 7775) 2 25162) 1 5115) = true := by decide +kernel
private def tree430Sub_2 : Tree 4 := (.fork 0 45850 (.leaf 0) (.leaf 0))
private def pass430Sub_2 : tree430Sub_2.run (accept card43 0 0) (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 16775) 3 7775) 2 25162) 1 5115) = true := by decide +kernel
private def tree430Sub_3 : Tree 4 := (.fork 0 45850 (.leaf 0) (.leaf 0))
private def pass430Sub_3 : tree430Sub_3.run (accept card43 0 0) (Tree.lower (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 16775) 3 7775) 2 25162) 1 5115) = true := by decide +kernel
private def tree430Sub_4 : Tree 4 := (.fork 0 45850 (.leaf 0) (.leaf 0))
private def pass430Sub_4 : tree430Sub_4.run (accept card43 0 0) (Tree.upper (Tree.upper (Tree.lower (Tree.upper (Tree.lower (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 16775) 3 7775) 2 25162) 1 5115) = true := by decide +kernel
private def tree430Sub_5 : Tree 4 := (.leaf 0)
private def pass430Sub_5 : tree430Sub_5.run (accept card43 0 0) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 16775) 3 7775) = true := by decide +kernel
private def tree430Sub_6 : Tree 4 := (.leaf 0)
private def pass430Sub_6 : tree430Sub_6.run (accept card43 0 0) (Tree.upper (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) 3 9550) = true := by decide +kernel
private def tree430Sub_7 : Tree 4 := (.fork 0 45850 (.leaf 0) (.leaf 0))
private def pass430Sub_7 : tree430Sub_7.run (accept card43 0 0) (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 50325) 3 7775) 2 41937) 1 5115) = true := by decide +kernel
private def tree430Sub_8 : Tree 4 := (.fork 0 45850 (.leaf 0) (.leaf 0))
private def pass430Sub_8 : tree430Sub_8.run (accept card43 0 0) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 50325) 3 7775) 2 41937) 1 5115) = true := by decide +kernel
private def tree430Sub_9 : Tree 4 := (.leaf 140650000000)
private def pass430Sub_9 : tree430Sub_9.run (accept card43 0 0) (Tree.upper (Tree.lower (Tree.lower (Tree.lower (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 50325) 3 7775) 2 41937) = true := by decide +kernel
private def tree430Sub_10 : Tree 4 := (.leaf 108613000000)
private def pass430Sub_10 : tree430Sub_10.run (accept card43 0 0) (Tree.upper (Tree.lower (Tree.lower (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 50325) 3 7775) = true := by decide +kernel
private def tree430Sub_11 : Tree 4 := (.leaf 73831000000)
private def pass430Sub_11 : tree430Sub_11.run (accept card43 0 0) (Tree.upper (Tree.lower (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) 2 50325) = true := by decide +kernel
private def tree430Sub_12 : Tree 4 := (.leaf 24320000000)
private def pass430Sub_12 : tree430Sub_12.run (accept card43 0 0) (Tree.upper (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) = true := by decide +kernel
private def tree430Sub_13 : Tree 4 := (.fork 2 33550 (.leaf 6079017772) (.leaf 25597000000))
private def pass430Sub_13 : tree430Sub_13.run (accept card43 0 0) (Tree.upper (box43) 3 13100) = true := by decide +kernel
def tree430 : Tree 4 := (.fork 3 13100 (.fork 2 33550 (.fork 3 9550 (.fork 2 16775 tree430Sub_0 (.fork 3 7775 (.fork 2 25162 (.fork 1 5115 tree430Sub_1 tree430Sub_2) (.fork 1 5115 tree430Sub_3 tree430Sub_4)) tree430Sub_5)) tree430Sub_6) (.fork 3 9550 (.fork 2 50325 (.fork 3 7775 (.fork 2 41937 (.fork 1 5115 tree430Sub_7 tree430Sub_8) tree430Sub_9) tree430Sub_10) tree430Sub_11) tree430Sub_12)) tree430Sub_13)
def pass430 : tree430.run (accept card43 0 0) box43 = true := (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork pass430Sub_0 (Tree.run_fork (Tree.run_fork (Tree.run_fork pass430Sub_1 pass430Sub_2) (Tree.run_fork pass430Sub_3 pass430Sub_4)) pass430Sub_5)) pass430Sub_6) (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork (Tree.run_fork pass430Sub_7 pass430Sub_8) pass430Sub_9) pass430Sub_10) pass430Sub_11) pass430Sub_12)) pass430Sub_13)
private def tree431Sub_0 : Tree 4 := (.fork 2 33550 (.leaf 0) (.leaf 34496000000))
private def pass431Sub_0 : tree431Sub_0.run (accept card43 1 0) (Tree.lower (box43) 3 13100) = true := by decide +kernel
private def tree431Sub_1 : Tree 4 := (.fork 2 16775 (.leaf 16174) (.leaf 22921002348))
private def pass431Sub_1 : tree431Sub_1.run (accept card43 1 0) (Tree.lower (Tree.lower (Tree.upper (box43) 3 13100) 2 33550) 3 16650) = true := by decide +kernel
private def tree431Sub_2 : Tree 4 := (.fork 2 16775 (.leaf 24626) (.leaf 31742038820))
private def pass431Sub_2 : tree431Sub_2.run (accept card43 1 0) (Tree.upper (Tree.lower (Tree.upper (box43) 3 13100) 2 33550) 3 16650) = true := by decide +kernel
private def tree431Sub_3 : Tree 4 := (.leaf 120899000000)
private def pass431Sub_3 : tree431Sub_3.run (accept card43 1 0) (Tree.upper (Tree.upper (box43) 3 13100) 2 33550) = true := by decide +kernel
def tree431 : Tree 4 := (.fork 3 13100 tree431Sub_0 (.fork 2 33550 (.fork 3 16650 tree431Sub_1 tree431Sub_2) tree431Sub_3))
def pass431 : tree431.run (accept card43 1 0) box43 = true := (Tree.run_fork pass431Sub_0 (Tree.run_fork (Tree.run_fork pass431Sub_1 pass431Sub_2) pass431Sub_3))
def tree432 : Tree 4 :=
  (.leaf 0)
def pass432 : tree432.run (accept card43 0 1) box43 = true := by decide +kernel
private def tree433Sub_0 : Tree 4 := (.leaf 0)
private def pass433Sub_0 : tree433Sub_0.run (accept card43 1 1) (Tree.lower (Tree.lower (box43) 3 13100) 2 33550) = true := by decide +kernel
private def tree433Sub_1 : Tree 4 := (.leaf 54845000000)
private def pass433Sub_1 : tree433Sub_1.run (accept card43 1 1) (Tree.lower (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) = true := by decide +kernel
private def tree433Sub_2 : Tree 4 := (.fork 2 50325 (.leaf 55608000000) (.leaf 80353000000))
private def pass433Sub_2 : tree433Sub_2.run (accept card43 1 1) (Tree.upper (Tree.upper (Tree.lower (box43) 3 13100) 2 33550) 3 9550) = true := by decide +kernel
private def tree433Sub_3 : Tree 4 := (.fork 2 33550 (.leaf 52569000000) (.leaf 249210000000))
private def pass433Sub_3 : tree433Sub_3.run (accept card43 1 1) (Tree.upper (box43) 3 13100) = true := by decide +kernel
def tree433 : Tree 4 := (.fork 3 13100 (.fork 2 33550 tree433Sub_0 (.fork 3 9550 tree433Sub_1 tree433Sub_2)) tree433Sub_3)
def pass433 : tree433.run (accept card43 1 1) box43 = true := (Tree.run_fork (Tree.run_fork pass433Sub_0 (Tree.run_fork pass433Sub_1 pass433Sub_2)) pass433Sub_3)
theorem result43 (ins : Inside 100000 box43 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card43 δ z T W :=
  ⟨use_grid _ _ _ _ pass430 ins cond,
    use_grid _ _ _ _ pass431 ins cond,
    use_grid _ _ _ _ pass432 ins cond,
    use_grid _ _ _ _ pass433 ins cond⟩
end
end Forest.Silo.Ferry
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Forest.Silo
open Ivy (factor limit base)
variable {δ z q T E h Q H m L C : ℝ} {b : ℕ}
inductive Mode
  | free | near | small | far
def Mode.cost : Mode → ℝ
  | .free => 3.35
  | .near => 3.018
  | _ => 3.222
def Mode.fits (z : ℝ) : Mode → Prop
  | .small => z ≤ 0.06
  | .far => 0.06 ≤ z
  | _ => True
def weight (b : ℕ) (z : ℝ) :=
  if b=3 then 1.6+1.65*z else if b=4 then 2.2+3*z else 2.25+7.55*z
def band (b : ℕ) := min b 5
def grad (b : ℕ) : ℝ := if b=3 then 3.24 else if b=4 then 5.08 else 6.35
def floor (b : ℕ) (δ z T : ℝ) := z*((band b:ℝ)+δ*(grad b*z+2*T))
def fixedFee (b : ℕ) (δ z T : ℝ) :=
  if b=3 then 0.3-0.3*z+0.72*T else if b=4 then 0.43+1.9*z-0.76*T+5*δ
  else 0.59-1.6*z-0.35*T
def coefficient (b : ℕ) (z T : ℝ) :=
  if b=3 then 0.235+2.18*z+0.83*T else if b=4 then 0.182+2.68*z+0.32*T
  else 0.8*z
def high (b : ℕ) (δ z T Q : ℝ) :=
  z*fixedFee b δ z T+coefficient b z T*(Q-(band b:ℝ)*z)
def Mode.fee (b : ℕ) (δ z T Q : ℝ) : Mode → ℝ
  | .free => if b=4 then 0.45*z else 0
  | .near => z*base b z T
  | .small => z*0.3
  | .far => high b δ z T Q
variable (v : Board δ H m T z Q b)
include v
lemma value_bound : (band b:ℝ)*z ≤ Q := by
  have l : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  exact (mul_le_mul_of_nonneg_right l v.pz.le).trans v.az
lemma grad_bound : grad b*z+2*T ≤ phi b δ Q T := by
  have g : grad b*z ≤ fare b*Q := by
    have tr := v.three
    by_cases u : b ≤ 4
    · interval_cases b <;> norm_num [grad,fare] <;>
        have := v.az <;> norm_num at this <;> linarith only [this]
    have l := value_bound v
    simp only [band,min_eq_right (show 5 ≤ b by omega),Nat.cast_ofNat] at l
    norm_num [grad,fare,show b ≠ 3 by omega,show b ≠ 4 by omega,
      show ¬ b ≤ 1 by omega,show b ≠ 2 by omega]
    linarith only [l]
  have q : fare b ≤ unit b Q T := by
    unfold unit
    linarith only [mul_nonneg (prices b).2.2.1 v.nq,mul_nonneg (prices b).2.2.2.2.1 v.nt]
  unfold phi
  linarith only [g,mul_le_mul_of_nonneg_right q v.nq,mul_nonneg v.pd.le v.nt,sq_nonneg T]
lemma bottom : H+((b:ℝ)-band b)*z+floor b δ z T ≤ Q := by
  unfold floor
  linarith only [v.pay,mul_le_mul_of_nonneg_left (grad_bound v) (mul_nonneg v.pd.le v.pz.le)]
lemma floor_le : floor b δ z T ≤ Q := by
  have l : (band b:ℝ) ≤ b := by exact_mod_cast min_le_left b 5
  linarith only [bottom v,v.nh,mul_nonneg (sub_nonneg.mpr l) v.pz.le]
lemma high_range : 0 ≤ high b δ z T Q ∧ high b δ z T Q ≤ 2 := by
  have n : 0 ≤ fixedFee b δ z T ∧ fixedFee b δ z T ≤ 1.2 := by
    unfold fixedFee
    split_ifs <;> constructor <;> linarith only [v.nt,v.ut,v.pz,v.uz,v.ld,v.ud]
  have c : 0 ≤ coefficient b z T ∧ coefficient b z T ≤ 1.3 := by
    unfold coefficient
    split_ifs <;> constructor <;> linarith only [v.nt,v.ut,v.pz,v.uz]
  have p := sub_nonneg.mpr (value_bound v)
  have u : Q-(band b:ℝ)*z ≤ 0.917 := by
    linarith only [v.uq,mul_nonneg (Nat.cast_nonneg (band b) : (0:ℝ) ≤ _) v.pz.le]
  unfold high
  exact ⟨add_nonneg (mul_nonneg v.pz.le n.1) (mul_nonneg c.1 p),
    by linarith only [mul_le_mul v.uz n.2 n.1 (by norm_num),mul_le_mul c.2 u p (by norm_num)]⟩
lemma gRange : 0 ≤ factor b δ z T ∧ factor b δ z T ≤ 4.2 := by
  refine ⟨(Ivy.positive v).2.1.le,?_⟩
  unfold factor
  split <;> linarith only [v.ut,v.ud,v.uz]
lemma nRange : 0 ≤ weight b z ∧ weight b z ≤ 3.8 := by
  unfold weight
  split_ifs <;> constructor <;> linarith only [v.pz,v.uz]
lemma feeRange (i : Mode) : 0 ≤ i.fee b δ z T Q ∧ i.fee b δ z T Q ≤ 2 := by
  cases i with
  | free =>
    simp only [Mode.fee]
    split <;> constructor <;> linarith only [v.uz,v.pz]
  | near =>
    have u : base b z T ≤ 1 := by
      unfold base
      split_ifs <;> linarith only [v.uz,v.ut]
    exact ⟨mul_nonneg v.pz.le (Ivy.positive v).2.2.2.le,
      by simp only [Mode.fee];linarith only [mul_le_mul_of_nonneg_left u v.pz.le,v.uz]⟩
  | small => simp only [Mode.fee];constructor <;> linarith only [v.pz,v.uz]
  | far => exact high_range v
lemma rate (i : Mode) :
    Rate (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  exact ⟨(feeRange v i).1,(feeRange v i).2,(gRange v).1,(gRange v).2,
    (nRange v).1,(nRange v).2,by cases i <;> norm_num [Mode.cost],
    by cases i <;> norm_num [Mode.cost]⟩
lemma zlarge (hb : 5 ≤ b) : z ≤ 0.184 := by
  have h := value_bound v
  simp only [band,min_eq_right hb,Nat.cast_ofNat] at h
  linarith only [v.uq,h]
lemma four (hz : 0.188 < z) : b=4 := by
  have n : b < 5 := by by_contra! n; linarith only [hz,zlarge v n]
  have l := v.three
  interval_cases b
  · linarith only [hz,Ivy.small v]
  rfl
def maxPay (δ z : ℝ) := if z ≤ 0.188 then z else z-0.45*δ*z
lemma maxPay_range : 0 ≤ maxPay δ z ∧ maxPay δ z ≤ z := by
  unfold maxPay
  split
  · exact ⟨v.pz.le, le_rfl⟩
  constructor <;> linarith only [mul_nonneg v.pd.le v.pz.le,mul_le_mul_of_nonneg_right v.ud v.pz.le,v.pz]
lemma enough (i : Mode) (h : i.fits z) :
    z ≤ maxPay δ z+δ*i.fee b δ z T Q := by
  unfold maxPay
  split
  · exact le_add_of_nonneg_right (mul_nonneg v.pd.le (feeRange v i).1)
  next n =>
    have l := lt_of_not_ge n
    have e : b=4 := four v l
    subst b
    have f : 0.45*z ≤ i.fee 4 δ z T Q := by
      cases i with
      | free => norm_num [Mode.fee]
      | near =>
        norm_num [Mode.fee,base]
        linarith only [mul_le_mul_of_nonneg_left l.le v.pz.le,v.pz]
      | small => exact False.elim (by simp only [Mode.fits] at h;linarith only [h,l])
      | far =>
        have g : 0.45 ≤ fixedFee 4 δ z T := by
          norm_num [fixedFee]
          linarith only [l,v.ut,v.ld]
        have z1 : 0 ≤ coefficient 4 z T := by
          norm_num [coefficient]
          linarith only [v.pz,v.nt]
        simp only [Mode.fee,high]
        linarith only [mul_le_mul_of_nonneg_left g v.pz.le,
          mul_nonneg z1 (sub_nonneg.mpr (value_bound v))]
    linarith only [mul_le_mul_of_nonneg_left f v.pd.le]
lemma safe_budget (nq : 0 ≤ q) (uq : q ≤ maxPay δ z) (i : Mode) :
    1.53*q ≤ z+q+0.85*z^2-i.cost*q^2 := by
  have k : i.cost*q^2 ≤ 3.35*q^2 := mul_le_mul_of_nonneg_right (rate v i).uc (sq_nonneg q)
  unfold maxPay at uq
  split at uq
  next sz => linarith only [k,uq,pow_le_pow_left₀ nq uq 2,mul_le_mul_of_nonneg_left sz v.pz.le]
  have l : q ≤ 0.9805*z := by
    linarith only [uq,v.pz,mul_le_mul_of_nonneg_right v.ld v.pz.le]
  linarith only [k,l,pow_le_pow_left₀ nq l 2,mul_le_mul_of_nonneg_left v.uz v.pz.le,v.pz]
end Forest.Silo
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Forest.Silo.Ferry
open Bits (Inside)
open Ivy (base factor)
variable {b : ℕ} {δ z T W Q H m L G N C : ℝ} {c : Card}
structure Match (c : Card) (b : ℕ) (δ z T W Q L G N C : ℝ) : Prop where
  eq : (c.cnt:ℝ)*z+W=Q
  p : 0.001*c.pri=fare b
  w : 0.001*c.quad0=quad b
  t : 0.001*c.tilt0=tilt b
  p' : 0.001*c.priNext=fare (b-1)
  w' : 0.001*c.quadN=quad (b-1)
  t' : 0.001*c.tiltN=tilt (b-1)
  price : amount c δ z T W=L
  factor : 2+1.04*δ+T+0.001*c.slopeG*z=G
  weight : 0.001*c.facN+0.001*c.rateN*z=N
  cost : 0.001*c.cube=C
lemma Match.read (p : Match c b δ z T W Q L G N C)
    {i j : ℕ} (h : 0 ≤ delta c i j δ z T W) :
    Out b δ z T Q L G N C ((i:ℝ)*T) ((j:ℝ)*cut Q z) := by
  have u : (j:ℝ)*0.5*(Q-z-0.85*z*z)=(j:ℝ)*cut Q z := by unfold cut; ring
  have f (x : ℝ) : x-0.85*z*z=x-0.85*z^2 := by ring
  have g (x : ℝ) : C*x*x=C*x^2 := by ring
  simp only [delta,p.eq,p.p,p.w,p.t,p.p',p.w',p.t',p.price,p.factor,p.weight,p.cost,u,g] at h
  have e (x y : ℝ) : x-y-0.85*z*z=x-y-0.85*z^2 := f _
  simp only [e] at h
  exact le_sub_iff_add_le'.mp (sub_nonneg.mp h)
lemma Match.ends (p : Match c b δ z T W Q L G N C)
    (h : Good c δ z T W) : Ends b δ z T Q L G N C := by
  obtain ⟨u,r,t,s⟩ := h
  exact ⟨by simpa using p.read u,by simpa using p.read r,
    by simpa using p.read t,by simpa using p.read s⟩
def excess (b : ℕ) (Q z : ℝ) := Q-(band b:ℝ)*z
def sheet (a : ℕ) (i : Mode) : Bits.Block 4 :=
  ![(0,91700),(4347,5883),(0,67100),
    (match i with | .far => 6000 | _ => 0,
     match i with | .small => 6000 | _ => if a=3 then 17300 else if a=4 then 20200 else 18400)]
variable (v : Board δ H m T z Q b)
include v
lemma room : Room (band b) δ z T (excess b Q z) := by
  unfold Room roof top start frame excess
  refine ⟨v.pz.le,?_,by linarith only [v.top],by linarith only [v.start],?_⟩
  · intro h
    have g : band b=b := by unfold band at *;omega
    rw [g]
    linarith only [v.roof]
  intro y
  have g : 5 ≤ b := by unfold band at y;omega
  have f := floor_le v
  simp only [Silo.floor,grad,if_neg (show b ≠ 3 by omega),
    if_neg (show b ≠ 4 by omega),y] at f
  rw [y]
  linarith only [f,mul_nonneg (mul_nonneg v.pd.le v.nt) v.pz.le]
lemma inside (i : Mode) (h : i.fits z) :
    Inside 100000 (sheet (band b) i) ![excess b Q z,δ,T,z] := by
  have l : 0 ≤ excess b Q z := sub_nonneg.mpr (value_bound v)
  have r : excess b Q z ≤ 0.917 := by
    unfold excess
    linarith only [v.uq,mul_nonneg (Nat.cast_nonneg (band b) : (0:ℝ) ≤ _) v.pz.le]
  have a : band b=3 → z ≤ 0.173 := by
    intro g
    have q : b=3 := by unfold band at g;omega
    subst b
    exact Ivy.small v
  have u : band b ≠ 3 → band b ≠ 4 → z ≤ 0.184 := by
    intro m n
    apply zlarge v
    have := v.three
    unfold band at m n
    omega
  intro j
  fin_cases j <;> norm_num [sheet]
  · constructor <;> linarith only [l,r]
  · constructor <;> linarith only [v.ld,v.ud]
  · constructor <;> linarith only [v.nt,v.ut]
  have us : band b = 3 ∨ band b = 4 ∨ (band b ≠ 3 ∧ band b ≠ 4) := by omega
  rcases us with e|e|⟨e,f⟩
  · cases i <;> norm_num [Mode.fits,e] at h ⊢ <;>
      constructor <;> linarith only [h,v.pz,a e]
  · cases i <;> norm_num [Mode.fits,e] at h ⊢ <;>
      constructor <;> linarith only [h,v.pz,v.uz]
  cases i <;> norm_num [Mode.fits,e,f] at h ⊢ <;>
    constructor <;> linarith only [h,v.pz,u e f]
omit v in
lemma four (v : Board δ H m T z Q 4) (i : Mode) (h : i.fits z) :
    Ends 4 δ z T Q (i.fee 4 δ z T Q) (factor 4 δ z T) (weight 4 z) i.cost := by
  have a := inside v i h
  have p := room v
  cases i
  · refine Match.ends ?_ (result40 a p)
    constructor <;>
      norm_num [card40,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    ring
  · refine Match.ends ?_ (result41 a p)
    constructor <;>
      norm_num [card41,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result42 a p)
    constructor <;>
      norm_num [card42,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
  · refine Match.ends ?_ (result43 a p)
    constructor <;>
      norm_num [card43,amount,excess,band,fare,quad,tilt,Mode.fee,Mode.cost,base,
        high,coefficient,fixedFee,factor,weight]
    left
    ring
theorem ready (hb : b = 4) (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fee b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  subst hb
  exact four v i h
end Forest.Silo.Ferry
end
end Packet617
end Bounty
namespace Bounty
namespace Packet617
namespace Kite
open Bits
noncomputable section
structure Rule where
  cnt : ℕ
  flex : ℕ
  α : ℕ
  rootP : ℕ
  w0 : ℕ
  t0 : ℕ
  gz : ℕ
  n0 : ℕ
  n1 : ℕ
  l0 : ℕ
  l1 : ℕ
  l2 : ℕ
  l3 : ℕ
  k0 : ℕ
  k1 : ℕ
  k2 : ℕ
def rule3 : Rule := ⟨3,0,324000,108000,66000,181500,360000,160000,165000,30000,170000,172000,0,23500,218000,83000⟩
def rule4 : Rule := ⟨4,0,508000,127000,181600,89000,685000,220000,300000,43000,390000,24000,500000,18200,268000,32000⟩
def rule44 : Rule := ⟨4,0,508000,127000,181600,289000,685000,220000,300000,43000,390000,24000,500000,18200,268000,32000⟩
def rule5 : Rule := ⟨5,1,635000,127000,227000,89000,685000,225000,755000,59000,40000,65000,0,0,80000,0⟩
end
end Kite
end Packet617
end Bounty
namespace Bounty
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Kite
open Cascade (cv)
open Bits (Block Tree Inside)
def Rule.width (c : Rule) (δ z T : ℝ) := δ*z*(cv c.rootP+cv c.w0*z+cv c.t0*T)
end Kite
end
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Kite
open Forest
open Cascade (cv)
open Silo (band grad high fixedFee coefficient weight)
variable {b : ℕ} {δ z T W Q H m a L : ℝ} {c : Rule}
def pick (b : ℕ) (z T : ℝ) : Rule :=
  if b=3 then rule3 else if b=4 then
    (if 0.1 ≤ z ∧ T ≤ 0.24 then rule44 else rule4) else rule5
def price (b : ℕ) (δ z T : ℝ) := (pick b z T).width δ z T
def Zone (b : ℕ) (δ z T : ℝ) := b=4 ∧ 0.05 ≤ δ ∧ 0.15 ≤ z ∧ T ≤ 0.24
def special (δ z T Q : ℝ) :=
  z*(0.628+0.62*z-0.615*T+5.9*δ)+(0.182+2.68*z+0.32*T)*(Q-4*z)
def ceiling (b : ℕ) (δ z T Q : ℝ) :=
  if Zone b δ z T then max (high b δ z T Q) (special δ z T Q) else high b δ z T Q
variable (v : Board δ H m T z Q b)
include v
lemma pp : 0 ≤ price b δ z T ∧ price b δ z T ≤ z := by
  have n : 0 ≤ δ*z := mul_nonneg v.pd.le v.pz.le
  have u : δ*z ≤ 0.05883*z := mul_le_mul_of_nonneg_right v.ud v.pz.le
  have aux (r : ℝ) (nr : 0 ≤ r) (ur : r ≤ 4) :
      0 ≤ δ*z*r ∧ δ*z*r ≤ z :=
    ⟨mul_nonneg n nr,by linarith only [u,v.pz,mul_le_mul_of_nonneg_left ur n]⟩
  unfold price Rule.width pick
  split_ifs <;> apply aux <;> norm_num [rule3,rule4,rule44,rule5,cv] <;>
    linarith only [v.uz,v.pz,v.ut,v.nt]
omit v in
lemma three (s : Board δ H m T z Q 3) :
    Crown.possible 3 δ z Q T (price 3 δ z T) := by
  have e : price 3 δ z T = δ*z*(1.08+0.66*z+1.815*T) := by
    norm_num [price,pick,rule3,Rule.width,cv]
  have t := s.base
  have r : 3*z*(1.08+0.66*z+0.865*T) ≤ Forest.unit 3 Q T*Q := by
    rw [mul_comm (3*z)]
    exact mul_le_mul
      (show 1.08+0.66*z+0.865*T ≤ Forest.unit 3 Q T by
        norm_num [Forest.unit,fare,quad,tilt];linarith only [t])
      t (by linarith only [s.pz]) (unit_nn _ s.nq s.nt)
  right
  rw [e]
  constructor
  · rw [Nat.cast_ofNat,show (3:ℝ)*(δ*z*(1.08+0.66*z+1.815*T)) = δ*(3*z*(1.08+0.66*z+1.815*T)) by ring]
    apply mul_le_mul_of_nonneg_left _ s.pd.le
    unfold Forest.phi
    linarith only [r,mul_le_mul_of_nonneg_right s.uz s.nt,mul_nonneg s.pd.le s.nt,s.nt,sq_nonneg T]
  intro a pa ua
  obtain rfl : a=1 := by omega
  have f : 2*z*(1.08+0.66*z+1.815*T) ≤ Forest.unit 3 Q T*Q := by
    linarith only [r,mul_le_mul_of_nonneg_left s.ut s.pz.le,s.pz,sq_nonneg z]
  have u : Forest.unit 1 (Crown.roof 1 δ T) T=0 := by norm_num [Forest.unit,fare,quad,tilt]
  unfold Forest.phi
  rw [u,Nat.cast_one]
  linarith only [mul_le_mul_of_nonneg_left f s.pd.le]
omit v in
lemma four (s : Board δ H m T z Q 4) (l : 0.1 ≤ z) (u : T ≤ 0.24) :
    Crown.possible 4 δ z Q T (price 4 δ z T) := by
  have e : price 4 δ z T = δ*z*(1.27+1.816*z+2.89*T) := by
    simp [price,pick,l,u]
    norm_num [Rule.width,rule44,cv]
  have t := s.az
  norm_num at t
  have r : 4*z*(1.27+1.816*z+0.89*T) ≤ Forest.unit 4 Q T*Q := by
    rw [mul_comm (4*z)]
    exact mul_le_mul
      (show 1.27+1.816*z+0.89*T ≤ Forest.unit 4 Q T by
        norm_num [Forest.unit,fare,quad,tilt];linarith only [t])
      t (by linarith only [s.pz]) (unit_nn _ s.nq s.nt)
  right
  rw [e]
  constructor
  · rw [Nat.cast_ofNat,show (4:ℝ)*(δ*z*(1.27+1.816*z+2.89*T)) = δ*(4*z*(1.27+1.816*z+2.89*T)) by ring]
    apply mul_le_mul_of_nonneg_left _ s.pd.le
    unfold Forest.phi
    linarith only [r,mul_le_mul_of_nonneg_right s.uz s.nt,mul_nonneg s.pd.le s.nt,s.nt,sq_nonneg T]
  intro a pa ua
  have : a ≤ 2 := by omega
  interval_cases a
  · have f : 3*z*(1.27+1.816*z+2.89*T) ≤ Forest.unit 4 Q T*Q := by
      linarith only [r,mul_le_mul_of_nonneg_left u s.pz.le,s.pz,sq_nonneg z]
    have b : Forest.unit 1 (Crown.roof 1 δ T) T=0 := by norm_num [Forest.unit,fare,quad,tilt]
    unfold Forest.phi
    rw [b,Nat.cast_one]
    linarith only [mul_le_mul_of_nonneg_left f s.pd.le]
  have b : Forest.unit 2 (Crown.roof 2 δ T) T=0.8 := by norm_num [Forest.unit,fare,quad,tilt]
  have hi : Crown.roof 2 δ T ≤ 0.203 := by
    unfold Crown.roof
    norm_num
    have r1 : (2.117+T)^2 ≤ 2.357^2 := pow_le_pow_left₀ (by linarith only [s.nt])
      (by linarith only [u]) 2
    linarith only [mul_le_mul_of_nonneg_left r1 s.pd.le,s.ud]
  have f : 2*z*(1.27+1.816*z+2.89*T) ≤ Forest.unit 4 Q T*Q-0.8*Crown.roof 2 δ T := by
    linarith only [r,hi,l,mul_le_mul_of_nonneg_left u s.pz.le,sq_nonneg z]
  unfold Forest.phi
  rw [b,Nat.cast_ofNat]
  linarith only [mul_le_mul_of_nonneg_left f s.pd.le]
lemma possible : Crown.possible b δ z Q T (price b δ z T) := by
  have q := v.three
  rcases le_or_gt b 4 with h|h
  · interval_cases b
    · exact three v
    by_cases x : 0.1 ≤ z ∧ T ≤ 0.24
    · exact four v x.1 x.2
    left
    have e : price 4 δ z T = δ*z*(1.27+1.816*z+0.89*T) := by
      simp [price,pick,x]
      norm_num [Rule.width,rule4,cv]
    rw [e,mul_right_comm]
    have t := v.az
    norm_num at t
    apply mul_le_mul_of_nonneg_right _ v.pz.le
    apply mul_le_mul_of_nonneg_left _ v.pd.le
    norm_num [Forest.unit,fare,quad,tilt]
    linarith only [t]
  have l := Silo.value_bound v
  simp only [band,min_eq_right (show 5 ≤ b by omega),Nat.cast_ofNat] at l
  left
  have h3 : b ≠ 3 := by omega
  have h4 : b ≠ 4 := by omega
  have e : price b δ z T = δ*z*(1.27+2.27*z+0.89*T) := by
    norm_num [price,pick,h3,h4,rule5,Rule.width,cv]
  rw [e,mul_right_comm]
  apply mul_le_mul_of_nonneg_right _ v.pz.le
  apply mul_le_mul_of_nonneg_left _ v.pd.le
  norm_num [Forest.unit,fare,quad,tilt,h3,show ¬b ≤ 1 by omega,
    show ¬b ≤ 2 by omega,show b ≠ 2 by omega]
  linarith only [l]
end Kite
end
end Packet617
namespace Packet617
namespace Forest.Silo.Ferry
open Bits
noncomputable section
variable {δ z T W : ℝ}
def card44 : Card := ⟨4,1270,454,890,1080,220,865,6850,2200,3000,628,2620,385,5900,182,2680,320,3222⟩
def box44 : Block 4 := ![(0,30000),(5000,5883),(0,24000),(15000,20200)]
private def tree440Sub_0 : Tree 4 := (.leaf 1480000000)
private def pass440Sub_0 : tree440Sub_0.run (accept card44 0 0) (Tree.lower (Tree.lower (Tree.lower (box44) 3 17600) 3 16300) 1 5441) = true := by decide +kernel
private def tree440Sub_1 : Tree 4 := (.fork 0 15000 (.leaf 0) (.leaf 0))
private def pass440Sub_1 : tree440Sub_1.run (accept card44 0 0) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree440Sub_2 : Tree 4 := (.fork 0 15000 (.leaf 0) (.leaf 0))
private def pass440Sub_2 : tree440Sub_2.run (accept card44 0 0) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree440Sub_3 : Tree 4 := (.leaf 3128021404)
private def pass440Sub_3 : tree440Sub_3.run (accept card44 0 0) (Tree.lower (Tree.upper (Tree.lower (box44) 3 17600) 3 16300) 1 5441) = true := by decide +kernel
private def tree440Sub_4 : Tree 4 := (.fork 0 15000 (.leaf 0) (.leaf 0))
private def pass440Sub_4 : tree440Sub_4.run (accept card44 0 0) (Tree.lower (Tree.upper (Tree.upper (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree440Sub_5 : Tree 4 := (.fork 0 15000 (.leaf 0) (.leaf 0))
private def pass440Sub_5 : tree440Sub_5.run (accept card44 0 0) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree440Sub_6 : Tree 4 := (.leaf 3083026983)
private def pass440Sub_6 : tree440Sub_6.run (accept card44 0 0) (Tree.lower (Tree.lower (Tree.upper (box44) 3 17600) 3 18900) 1 5441) = true := by decide +kernel
private def tree440Sub_7 : Tree 4 := (.leaf 7789)
private def pass440Sub_7 : tree440Sub_7.run (accept card44 0 0) (Tree.lower (Tree.upper (Tree.lower (Tree.upper (box44) 3 17600) 3 18900) 1 5441) 2 12000) = true := by decide +kernel
private def tree440Sub_8 : Tree 4 := (.fork 0 15000 (.leaf 5551000000) (.leaf 10866001034))
private def pass440Sub_8 : tree440Sub_8.run (accept card44 0 0) (Tree.upper (Tree.upper (Tree.lower (Tree.upper (box44) 3 17600) 3 18900) 1 5441) 2 12000) = true := by decide +kernel
private def tree440Sub_9 : Tree 4 := (.leaf 5355018534)
private def pass440Sub_9 : tree440Sub_9.run (accept card44 0 0) (Tree.upper (Tree.upper (box44) 3 17600) 3 18900) = true := by decide +kernel
def tree440 : Tree 4 := (.fork 3 17600 (.fork 3 16300 (.fork 1 5441 tree440Sub_0 (.fork 2 12000 tree440Sub_1 tree440Sub_2)) (.fork 1 5441 tree440Sub_3 (.fork 2 12000 tree440Sub_4 tree440Sub_5))) (.fork 3 18900 (.fork 1 5441 tree440Sub_6 (.fork 2 12000 tree440Sub_7 tree440Sub_8)) tree440Sub_9))
def pass440 : tree440.run (accept card44 0 0) box44 = true := (Tree.run_fork (Tree.run_fork (Tree.run_fork pass440Sub_0 (Tree.run_fork pass440Sub_1 pass440Sub_2)) (Tree.run_fork pass440Sub_3 (Tree.run_fork pass440Sub_4 pass440Sub_5))) (Tree.run_fork (Tree.run_fork pass440Sub_6 (Tree.run_fork pass440Sub_7 pass440Sub_8)) pass440Sub_9))
private def tree441Sub_0 : Tree 4 := (.leaf 0)
private def pass441Sub_0 : tree441Sub_0.run (accept card44 1 0) (Tree.lower (Tree.lower (Tree.lower (box44) 3 17600) 3 16300) 1 5441) = true := by decide +kernel
private def tree441Sub_1 : Tree 4 := (.fork 0 15000 (.leaf 0) (.leaf 0))
private def pass441Sub_1 : tree441Sub_1.run (accept card44 1 0) (Tree.lower (Tree.upper (Tree.lower (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree441Sub_2 : Tree 4 := (.leaf 0)
private def pass441Sub_2 : tree441Sub_2.run (accept card44 1 0) (Tree.upper (Tree.upper (Tree.lower (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree441Sub_3 : Tree 4 := (.leaf 0)
private def pass441Sub_3 : tree441Sub_3.run (accept card44 1 0) (Tree.lower (Tree.upper (Tree.lower (box44) 3 17600) 3 16300) 1 5441) = true := by decide +kernel
private def tree441Sub_4 : Tree 4 := (.fork 0 15000 (.leaf 0) (.leaf 0))
private def pass441Sub_4 : tree441Sub_4.run (accept card44 1 0) (Tree.lower (Tree.upper (Tree.upper (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree441Sub_5 : Tree 4 := (.leaf 0)
private def pass441Sub_5 : tree441Sub_5.run (accept card44 1 0) (Tree.upper (Tree.upper (Tree.upper (Tree.lower (box44) 3 17600) 3 16300) 1 5441) 2 12000) = true := by decide +kernel
private def tree441Sub_6 : Tree 4 := (.leaf 20138)
private def pass441Sub_6 : tree441Sub_6.run (accept card44 1 0) (Tree.upper (box44) 3 17600) = true := by decide +kernel
def tree441 : Tree 4 := (.fork 3 17600 (.fork 3 16300 (.fork 1 5441 tree441Sub_0 (.fork 2 12000 tree441Sub_1 tree441Sub_2)) (.fork 1 5441 tree441Sub_3 (.fork 2 12000 tree441Sub_4 tree441Sub_5))) tree441Sub_6)
def pass441 : tree441.run (accept card44 1 0) box44 = true := (Tree.run_fork (Tree.run_fork (Tree.run_fork pass441Sub_0 (Tree.run_fork pass441Sub_1 pass441Sub_2)) (Tree.run_fork pass441Sub_3 (Tree.run_fork pass441Sub_4 pass441Sub_5))) pass441Sub_6)
def tree442 : Tree 4 :=
  (.leaf 0)
def pass442 : tree442.run (accept card44 0 1) box44 = true := by decide +kernel
def tree443 : Tree 4 :=
  (.leaf 0)
def pass443 : tree443.run (accept card44 1 1) box44 = true := by decide +kernel
theorem result44 (ins : Inside 100000 box44 ![W,δ,T,z]) (cond : Room 4 δ z T W) :
    Good card44 δ z T W :=
  ⟨use_grid _ _ _ _ pass440 ins cond,
    use_grid _ _ _ _ pass441 ins cond,
    use_grid _ _ _ _ pass442 ins cond,
    use_grid _ _ _ _ pass443 ins cond⟩
end
end Forest.Silo.Ferry
end Packet617
namespace Packet617
open Finset
open scoped Classical
noncomputable section
namespace Forest.Silo
open Arcs Soft Infer
open Ivy (factor)
open Track (deep)
open Glacier (value)
variable {V W : Type} {G : Web V} {X Y : Finset V} {x : V} {w l t g : V → ℝ} {D : Arcs V W} {δ z H T Q m P E J c k : ℝ} {b a : ℕ} {i : Mode}
def Mode.fine (b : ℕ) (δ z T Q : ℝ) (i : Mode) :=
  if i=.far then Kite.ceiling b δ z T Q else i.fee b δ z T Q
lemma enlarged (b : ℕ) (δ z T Q : ℝ) (i : Mode) : i.fee b δ z T Q ≤ i.fine b δ z T Q := by
  unfold Mode.fine
  split
  · subst i
    simp only [Mode.fee,Kite.ceiling]
    split
    · exact le_max_left _ _
    exact le_rfl
  exact le_rfl
section
variable (v : Board δ H m T z Q b)
include v
open Kite (special Zone)
lemma rateFine (i : Mode) :
    Rate (i.fine b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  have u := rate v i
  refine ⟨u.nl.trans (enlarged ..),?_,u.ng,u.ug,u.nn,u.un,u.nc,u.uc⟩
  by_cases eq : i = .far
  · subst i
    simp only [Mode.fine,Kite.ceiling,↓reduceIte]
    split
    · next h =>
        obtain ⟨rfl,ld,lz,ut⟩ := h
        apply max_le u.ul
        have a : 0.628+0.62*z-0.615*T+5.9*δ ≤ 1.2 := by linarith only [v.uz,v.ud,v.nt]
        have n : 0 ≤ Q-4*z := by have := v.az;norm_num at this;linarith only [this]
        have r : Q-4*z ≤ 0.3 := by linarith only [v.start,lz,ld]
        have c : 0.182+2.68*z+0.32*T ≤ 1 := by linarith only [v.uz,ut]
        unfold special
        linarith only [mul_le_mul_of_nonneg_left a v.pz.le,v.uz,
          mul_le_mul_of_nonneg_right c n,r]
    exact u.ul
  simpa [Mode.fine,eq] using u.ul
lemma enoughFine (i : Mode) (h : i.fits z) :
    z ≤ maxPay δ z+δ*i.fine b δ z T Q :=
  (enough v i h).trans (add_le_add_right (mul_le_mul_of_nonneg_left (enlarged ..) v.pd.le) _)
lemma specialEnds (h : Zone b δ z T) :
    Ends b δ z T Q (special δ z T Q) (factor b δ z T) (weight b z) Mode.far.cost := by
  obtain ⟨rfl,ld,lz,ut⟩ := h
  have t : Bits.Inside 100000 Ferry.box44 ![Ferry.excess 4 Q z,δ,T,z] := by
    have l := v.az
    norm_num at l
    intro j
    fin_cases j <;> norm_num [Ferry.box44,Ferry.excess,band] <;> constructor <;>
      linarith only [l,v.start,lz,ld,ut,v.ud,v.uz,v.nt]
  refine Ferry.Match.ends ?_ (Ferry.result44 t (Ferry.room v))
  constructor <;>
    norm_num [Ferry.card44,Ferry.amount,Ferry.excess,band,fare,quad,tilt,special,Mode.cost,factor,weight]
  left
  ring
lemma allEnds (hb : b = 4) (i : Mode) (h : i.fits z) :
    Ends b δ z T Q (i.fine b δ z T Q) (factor b δ z T) (weight b z) i.cost := by
  have a := Ferry.ready v hb i h
  by_cases eq : i = .far
  · subst i
    simp only [Mode.fine,Kite.ceiling,↓reduceIte]
    split
    · next y =>
        rcases le_total (high b δ z T Q) (special δ z T Q) with r|r
        · rw [max_eq_right r]
          exact specialEnds v y
        rw [max_eq_left r]
        exact a
    exact a
  simpa [Mode.fine,eq] using a
end
def tariff (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (b : ℕ) (δ z T : ℝ) (t : V → ℝ) :=
  Track.price G X Y w l z (δ*factor b δ z T) (δ*weight b z) (δ*weight b z) t
structure Deal (D : Arcs V W) (G : Web V) (X Y : Finset V) (w l : V → ℝ)
    (b : ℕ) (δ z T Q : ℝ) (i : Mode) (h : ℝ) : Prop where
  valid : D.Valid G Y w δ
  fits : i.fits z
  small : D.total ≤ maxPay δ z
  nh : 0 ≤ h
  gain : 2*D.total+0.85*z^2-i.cost*D.total^2+2*h ≤
    2*D.total+z^2-4*D.total^2+D.returned G Y+gone G Y (w-D.pay)+
      2*D.margin Y w (surplus G X w z)
  cash : z ≤ D.total+δ*bill (i.fine b δ z T Q) (factor b δ z T) (weight b z) (D.defect Y w l) h
variable (v : Board δ H m T z Q b)
include v
lemma nn (sys : System G X w l δ b) (sub : Y ⊆ X) (mi : ∀ i ∈ X,1+z ≤ load G X w i) :
    Nonneg Y (tariff G X Y w l b δ z T t) := by
  intro j hj
  have u := mul_nonneg v.pd.le (nRange v).1
  exact add_nonneg (add_nonneg
    (mul_nonneg (mul_nonneg v.pd.le (gRange v).1) (sub_nonneg.mpr (sys.len j (sub hj))))
    (mul_nonneg u (sub_nonneg.mpr (mi j (sub hj))))) (mul_nonneg u (le_max_left _ _))
lemma saving [Fintype V] (r : D.Pattern G Y (part Y t) w δ) (d : Cut Y t)
    (pw : Positive Y w) (j : Savings.SpreadBound D Y (part Y t) w δ) (q : D.total ≤ z)
    (all : i ≠ .free → (∑ j ∈ tail Y t,rem w t j) ≤ 4.001*z)
    (lo : i = .near → (∑ j ∈ tail Y t,rem w t j) ≤ 1.12*z) :
    (3.85-i.cost)*D.total^2 ≤
      D.returned G Y + gone G Y (w-D.pay)-2*D.margin Y w (deep G Y w t z)+
        0.15*(z^2-D.total^2) := by
  have l := Climb.rest_le d pw
  by_cases h : i = .free
  · subst i
    simp only [Mode.cost]
    linarith only [Track.paid r d pw.nn q,sq_nonneg (D.total-2*D.innerMass (part Y t)),
      mul_self_le_mul_self r.total_nn q]
  have u := Granite.info r j d pw.nn (by linarith only [v.ud]) q v.uz (l.trans (all h))
  by_cases ne : i = .near
  · have a := u.gain (α:=2.35) (c:=0.168) (t₀:=0.33) (r₀:=0.119)
      (by linarith only [l,lo ne,v.pz]) (by norm_num [Granite.Info.Check])
    subst i
    simp only [Mode.cost]
    linarith only [a]
  have e : i.cost = 3.222 := by cases i <;> simp_all only [Mode.cost,not_true_eq_false]
  rw [e]
  linarith only [u.gain_all]
lemma contract [Fintype V] (sys : System G X w l δ b) (sub : Y ⊆ X)
    (mi : ∀ j ∈ X,1+z ≤ load G X w j)
    (r : D.Pattern G Y (part Y t) w δ) (d : Cut Y t)
    (j : Savings.SpreadBound D Y (part Y t) w δ)
    (fit : i.fits z) (all : i ≠ .free → (∑ l ∈ tail Y t,rem w t l) ≤ 4.001*z)
    (lo : i = .near → (∑ l ∈ tail Y t,rem w t l) ≤ 1.12*z)
    (paid : z ≤ D.total+D.margin Y w (tariff G X Y w l b δ z T t)+δ*i.fine b δ z T Q) :
    ∃ (E : Arcs V W) (h : ℝ), Deal E G X Y w l b δ z T Q i h := by
  have nl := nn (t:=t) v sys sub mi
  obtain ⟨E,p,s,uq,cost⟩ :
      ∃ E : Arcs V W, E.Pattern G Y (part Y t) w δ ∧
        Savings.SpreadBound E Y (part Y t) w δ ∧ E.total ≤ maxPay δ z ∧
        z ≤ E.total+E.margin Y w (tariff G X Y w l b δ z T t)+δ*i.fine b δ z T Q := by
    rcases le_total D.total (maxPay δ z) with a|a
    · exact ⟨D,r,j,a,paid⟩
    have pos : 0 < maxPay δ z := by
      unfold maxPay
      split
      · exact v.pz
      linarith only [v.pz,mul_le_mul_of_nonneg_right v.ud v.pz.le]
    obtain ⟨E,p,s,q,_⟩ := Savings.thin r j pos a
      (by linarith only [(maxPay_range v).2,v.uz,v.ud])
    exact ⟨E,p,s,q.le,by linarith only [q,p.margin_nn nl,enoughFine v i fit]⟩
  have q := uq.trans (maxPay_range v).2
  have cost₀ := saving v p d (sys.pos.mono sub) s q all lo
  let h := E.margin Y w (surplus G X w z)+E.margin Y w (deep G Y w t z)
  have nh : 0 ≤ h := add_nonneg
    (p.margin_nn fun j hj => sub_nonneg.mpr (mi _ (sub hj)))
    (p.margin_nn fun _ _ => le_max_left _ _)
  refine ⟨E,h,p.toValid,fit,uq,nh,?_,?_⟩
  · unfold h
    linarith only [cost₀]
  unfold tariff at cost
  rw [Track.paid_eq] at cost
  unfold bill h
  linarith only [cost]
open Strong
open Multiply
omit v in
lemma drop [Fintype V] [Fintype W] {s : ℝ} (hb4 : a + 1 = 4)
    (sys : System G X w l δ (a+1)) (box : Box G X w l δ) (gap : Sharp.Gap X l)
    (ir : Iris.Bound G X w l δ) (pa : 0 < a)
    (hx : x ∈ X) (mass : (∑ j ∈ row G X x,w j) = 1+z)
    (v : State G X w l (a+1) δ z) (j : Holds δ a)
    (p : Deal D G X (row G X x) w l (a+1) δ z (lengthCost X w l) (value G X w (a+1)) i s) :
    False := by
  let Y := row G X x
  have sub := row_sub G X x
  obtain ⟨R,er,sav⟩ := p.valid.save_order
  have h := p.valid.ordered_step sys hx er
  have t := p.valid.ordered_drop sub sys.pos.nn a mass (R:=R) sav
  have n := new_total D sub w
  rw [mass] at n
  have e := p.valid.new_length sub w l
  have nq := p.valid.total_nn
  have uq := p.small.trans (maxPay_range v).2
  have nd := p.valid.defect_nn fun i hi => sys.len _ (sub hi)
  have ud := Climb.def_le sys sub p.valid
  let A := (X\Y).disjSum D.E
  let Q₁ := value (D.ordered G R) A (D.newW w) a
  let U := left (value G X w (a+1)) z i.cost D.total s
  have bd : Q₁ ≤ U := by
    unfold Q₁ A Y U left value
    push_cast
    linarith only [p.gain,t,n]
  have stay : U+1.53*D.total ≤ value G X w (a+1) := by
    unfold U left
    linarith only [safe_budget v nq p.small i,p.nh]
  have ge := h.energy_nn pa
  refine close v (rateFine v i) nd ud p.nh nq uq p.cash (allEnds v hb4 i p.fits) ?_ ?_
  · apply le_trans _ bd
    unfold Q₁ A Y value
    push_cast
    linarith only [ge,n]
  intro l₀
  have ge₁ : (a:ℝ) ≤ ∑ k ∈ A,D.newW w k := by
    unfold A Y
    push_cast at l₀
    linarith only [l₀,n]
  have safe : Safe (D.ordered G R) A (D.newW w) (D.newL l) δ a := by
    change Q₁+1.53*lengthCost A (D.newW w) (D.newL l) ≤ 1.026 ∧ Q₁+2.53*δ ≤ 1.026
    unfold A Y
    constructor <;> linarith only [e,bd,stay,nd,v.top,v.start,nq]
  have u := j h (p.valid.box box sub R) (gap.update p.valid.toReady sub)
    (ir.step p.valid.toReady sub sys.len R) pa ge₁ safe
  have nt := len_nonneg h.pos.nn h.len
  have np : 0 ≤ Q₁ := core_nn h pa ge₁
  have ut : lengthCost A (D.newW w) (D.newL l) ≤ 0.671 := by
    change Q₁+1.53*lengthCost A (D.newW w) (D.newL l) ≤ 1.026 ∧ _ at safe
    linarith only [np,safe.1]
  have g := rise v.toSpan (le_refl a) np bd nt e.le ut
  rw [Nat.add_sub_cancel]
  unfold Target at u
  refine le_trans ?_ (u.trans (mul_le_mul_of_nonneg_left g v.pd.le))
  push_cast
  linarith only [n]
end Forest.Silo
end
end Packet617
end Bounty

namespace LocalF4
open Finset Bounty.Packet617 Bounty.Packet617.Forest Bounty.Packet617.Forest.Silo
open Bounty.Packet617.Strong Bounty.Packet617.Soft Bounty.Packet617.Infer Bounty.Packet617.Track
open Bounty.Packet617.Arcs Bounty.Packet617.Multiply
open scoped Classical
noncomputable section

private lemma price4_eq {δ z T : ℝ} :
    Kite.price 4 δ z T =
      δ * z * (1.27 + 1.816 * z + (if 0.1 ≤ z ∧ T ≤ 0.24 then 2.89 else 0.89) * T) := by
  by_cases h : 0.1 ≤ z ∧ T ≤ 0.24
  · simp [Kite.price, Kite.pick, h]
    norm_num [Kite.Rule.width, Kite.rule44, Cascade.cv]
  · simp [Kite.price, Kite.pick, h]
    norm_num [Kite.Rule.width, Kite.rule4, Cascade.cv]

private lemma ceiling4_eq {δ z T Q : ℝ} (hz : 0 ≤ z) :
    Kite.ceiling 4 δ z T Q =
      z * (if 0.05 ≤ δ ∧ 0.15 ≤ z ∧ T ≤ 0.24 then
        max (0.43 + 1.9 * z - 0.76 * T + 5 * δ) (0.628 + 0.62 * z - 0.615 * T + 5.9 * δ)
        else 0.43 + 1.9 * z - 0.76 * T + 5 * δ) + (0.182 + 2.68 * z + 0.32 * T) * (Q - 4 * z) := by
  unfold Kite.ceiling Kite.Zone high fixedFee coefficient band Kite.special
  by_cases h : 0.05 ≤ δ ∧ 0.15 ≤ z ∧ T ≤ 0.24
  · simp [h, show (4 : ℕ) ≠ 3 by decide]
    rw [mul_max_of_nonneg _ _ hz, max_add_add_right]
  · simp [h, show (4 : ℕ) ≠ 3 by decide]

private lemma supply_b4 {V W : Type} {G : Web V} {X Y : Finset V} {w l t g : V → ℝ}
    {D : Arcs V W} {r : ℕ} {z k c₀ T Q H m E P J a : ℝ}
    (hcert : OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1.H1)
    (hr : 17 ≤ r) (ur : r < 24)
    (v : Board ((1 : ℝ) / r) H m T z Q 4)
    (sys : System G X w l ((1 : ℝ) / r) 4)
    (total : (∑ i ∈ X, w i) = m) (len : lengthCost X w l = T) (sqeq : sq G X w = Q + m)
    (p : Plan G X Y w l t g ((1 : ℝ) / r) z (((1 : ℝ) / r) * Ivy.factor 4 ((1 : ℝ) / r) z T)
      (((1 : ℝ) / r) * weight 4 z) (((1 : ℝ) / r) * weight 4 z) c₀ k (Kite.price 4 ((1 : ℝ) / r) z T) T E P J H D)
    (fv : variance Y w t ≤ ((1 : ℝ) / r) ^ 2 / 2) (ak : a * z = k) (la : Ivy.limit 4 ≤ a)
    (ua : a ≤ 4.001) (lz : 0.06 ≤ z) :
    z ≤ D.total + D.margin Y w (Track.price G X Y w l z (((1 : ℝ) / r) * Ivy.factor 4 ((1 : ℝ) / r) z T)
      (((1 : ℝ) / r) * weight 4 z) (((1 : ℝ) / r) * weight 4 z) t) + ((1 : ℝ) / r) * Kite.ceiling 4 ((1 : ℝ) / r) z T Q := by
  set δ : ℝ := (1 : ℝ) / r
  by_contra! cheap
  have la' : 1.12 ≤ a := by simpa [Ivy.limit] using la
  have hk1 : 1.12 * z ≤ k := by rw [← ak]; exact mul_le_mul_of_nonneg_right la' v.pz.le
  have hk2 : k ≤ 4.001 * z := by rw [← ak]; exact mul_le_mul_of_nonneg_right ua v.pz.le
  have pk : 0 < k := by linarith only [hk1, v.pz]
  have hfac : Ivy.factor 4 δ z T = 2 + 1.04 * δ + T + 6.85 * z := by simp [Ivy.factor]
  have hwt : weight 4 z = 2.2 + 3 * z := by simp [weight]
  have hc_eq : c₀ = 1 + z - k := by linarith only [p.edge]
  have hi_nn : 0 ≤ ∑ i ∈ tail Y t, rem w t i *
      Track.price G X Y w l z (δ * Ivy.factor 4 δ z T) (δ * weight 4 z) (δ * weight 4 z) t i :=
    sum_nonneg fun i hi => mul_nonneg (p.wk.nn _ hi) (p.nL _ (tail_sub _ _ hi))
  have htight0 : 0.24999 * k + P + (δ * Ivy.factor 4 δ z T * E + δ * weight 4 z * J) ≤
      z - δ * Kite.ceiling 4 δ z T Q := by
    linarith only [hi_nn, Canal.cost p cheap]
  have htight : 0.24999 * k + P + (δ * (2 + 1.04 * δ + T + 6.85 * z) * E + δ * (2.2 + 3 * z) * J) ≤
      z - δ * (z * (if 0.05 ≤ δ ∧ 0.15 ≤ z ∧ T ≤ 0.24 then
        max (0.43 + 1.9 * z - 0.76 * T + 5 * δ) (0.628 + 0.62 * z - 0.615 * T + 5.9 * δ)
        else 0.43 + 1.9 * z - 0.76 * T + 5 * δ) + (0.182 + 2.68 * z + 0.32 * T) * (Q - 4 * z)) := by
    rw [hfac, hwt, ceiling4_eq v.pz.le] at htight0; exact htight0
  have hfail : δ * ((1.27 + 0.454 * Q + 0.89 * T) * Q + (2 + 1.04 * δ + T) * T) < m - 4 := by
    have := v.fail
    unfold Forest.phi Forest.unit Forest.fare Forest.quad Forest.tilt at this
    simp only [show ¬(4 : ℕ) ≤ 1 by decide, show (4 : ℕ) ≠ 2 by decide, show ¬(4 : ℕ) ≤ 2 by decide,
      show (4 : ℕ) ≠ 3 by decide, ↓reduceIte, Nat.cast_ofNat] at this
    exact this
  obtain ⟨τ, Λ, Δ, A, D₀, S, M, q, l', p', y', nτ, uΛ, hΔ, nA, nD0, nS, nM, nq, nl', np', ny', hpt⟩ :=
    hcert r z k T Q H m E J P (variance Y w t) hr ur lz hk1 hk2 v.nt (by exact_mod_cast v.bm)
      (by exact_mod_cast v.mb) v.eq v.nh v.pal v.top v.start hfail p.nE p.et p.nJ p.nP fv
      (by linarith only [hc_eq, p.nc]) htight
  let rates : Rates := ⟨S, M, q, q, l', p', y', 0⟩
  have hgood : rates.Good := ⟨nS, nM, nq, nq, nl', np', ny', le_rfl⟩
  have hsuff : Canal.Suffices τ Λ (Δ - Q) A A D₀ 4 rates δ z (δ * Ivy.factor 4 δ z T)
      (δ * weight 4 z) (δ * weight 4 z) c₀ k (Kite.price 4 δ z T) T E P
      (δ * Ivy.factor 4 δ z T * E + δ * weight 4 z * J) J (variance Y w t) H (δ * Kite.ceiling 4 δ z T Q) := by
    refine ⟨hgood, nA, nA, nD0, ?_⟩
    intro u₀ h₀ f₀ r₀ pt
    have pt_com : f₀ * (1 + z - k + 2 * (δ * z * (1.27 + 1.816 * z + (if 0.1 ≤ z ∧ T ≤ 0.24 then 2.89 else 0.89) * T)) - 2 * z - f₀ - h₀) ≤ J := by
      have := pt.common; rw [hc_eq, price4_eq] at this; exact this
    have pt_r1 : r₀ ≤ 1 - (δ * (2 + 1.04 * δ + T + 6.85 * z) * u₀ + δ * (2.2 + 3 * z) * h₀ + δ * (2.2 + 3 * z) * max 0 (f₀ - z)) := by
      have := pt.cap; rw [hfac, hwt] at this; exact this
    have pt_r2 : r₀ ≤ 0.75001 - (δ * (2 + 1.04 * δ + T + 6.85 * z) * u₀ + δ * (2.2 + 3 * z) * h₀ + δ * (2.2 + 3 * z) * max 0 (f₀ - z)) / 2 := by
      have := pt.large; rw [hfac, hwt] at this; exact this
    have pt_test : ∀ κ d : ℝ, 0 < κ → κ ≤ d → 1 + z - k ≤ d → 1 - δ + variance Y w t ≤ d →
        (f₀ + κ * (1 - f₀ / d)) * (r₀ - P / κ) ≤
          κ * (1 - f₀ / d) * (1 - (δ * (2 + 1.04 * δ + T + 6.85 * z) * u₀ + δ * (2.2 + 3 * z) * h₀ + δ * (2.2 + 3 * z) * max 0 (f₀ - z))) +
          (δ * (2 + 1.04 * δ + T + 6.85 * z) * E + δ * (2.2 + 3 * z) * J) := by
      intro κ d hκ hκd hcd hFd
      have := pt.test κ d hκ hκd (hc_eq ▸ hcd) hFd
      rw [hfac, hwt] at this
      simpa only [Bounty.Packet617.denom] using this
    obtain ⟨x₀, v₀, s₀, t₀, nx, ux, nv, uv, hs, ht', hineq⟩ :=
      hpt u₀ h₀ f₀ r₀ pt.zero (hc_eq ▸ pt.full) pt.length pt.extra pt_com pt_r1 pt_r2 pt_test
    refine ⟨x₀, v₀, s₀, t₀, nx, ux, nv, uv, ?_, ?_, ?_⟩
    · simpa only [Canal.bonus, Canal.charge, rates, hc_eq, price4_eq, mul_assoc] using hs
    · simpa only [Canal.bonus, Canal.charge, rates, hc_eq, price4_eq, mul_assoc] using ht'
    · simp only [Canal.tariff, Canal.capCost, Strong.Sample.sqFee, Strong.Sample.roundFee,
        rates, hc_eq, hfac, hwt, ceiling4_eq v.pz.le, zero_mul, sub_zero]
      try dsimp only at hineq ⊢
      refine (le_of_eq (by ring)).trans (hineq.trans (le_of_eq (by ring)))
  have sh := Gale.shift (z := z) (K := Δ - Q) sys nτ uΛ total len (by linarith only [hΔ, sqeq])
  exact cheap.not_ge (Canal.apply_charge p (Kite.pp v).2 sh sys.cap (by norm_num) pk cheap hsuff)

private lemma holds_b4 {r : ℕ} (hcert : OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1.H1)
    (hr : 17 ≤ r) (ur : r < 24)
    (ih : ∀ b < 4, Holds ((1 : ℝ) / r) b) : Holds ((1 : ℝ) / r) 4 := by
  set δ : ℝ := (1 : ℝ) / r
  have ld : 0.04347 ≤ δ := by dsimp only [δ]; interval_cases r <;> norm_num
  have ud : δ ≤ 0.05883 := by dsimp only [δ]; interval_cases r <;> norm_num
  have p : Cutset.Span δ := ⟨ld, ud⟩
  intro V _ G X w l h box gap ir pa ge ok
  apply Forest.reduce h pa p box ir ok ge
  intro v t b iw safe gt up
  obtain ⟨x, z, hx, n, mi⟩ := t.min_row (lt_of_lt_of_le (by positivity) gt)
  rcases le_or_gt z 0 with small | pz
  · exact Forest.skip (ih 3 (by omega)) t b gap iw safe (by decide) p gt hx n mi small
  let N := 2000
  have : NeZero N := ⟨by decide⟩
  suffices Target (extend G N) (Multiply.copies X N) (Multiply.divide v N) (same l N) δ (3 + 1) by
    simpa only [Target, Glacier.value, Multiply.total, energy_eq, length_eq] using this
  have g := system t (by linarith only [p.ud]) N
  have bx := Multiply.box b N
  have tp := Multiply.gap gap N
  have sf : Safe (extend G N) (Multiply.copies X N) (Multiply.divide v N) (same l N) δ (3 + 1) := by
    simpa only [Safe, Glacier.value, energy_eq, length_eq, Multiply.total] using safe
  have l₁ : ((3 + 1 : ℕ) : ℝ) ≤ ∑ j ∈ Multiply.copies X N, Multiply.divide v N j := by
    simpa only [Multiply.total] using gt
  have l₂ : (∑ j ∈ Multiply.copies X N, Multiply.divide v N j) ≤ ((3 + 1 : ℕ) : ℝ) + 1.98 * δ := by
    simpa only [Multiply.total] using up
  have mi' : ∀ j ∈ Multiply.copies X N, 1 + z ≤ load (extend G N) (Multiply.copies X N) (Multiply.divide v N) j := by
    intro j hj; rw [Multiply.fold_load, fold_divide]; exact mi _ (member.mp hj)
  by_contra bad
  have u := Forest.state p g mi' (by omega) l₁ l₂ sf pz bad
  have ir' := iw.splitCopies (n := N) t.pos.nn
  have full := Crown.wide ih g bx tp ir' mi' u (Kite.pp u).1 (Kite.pp u).2 (Kite.possible u)
  let y : Copies V N := (x, 0)
  have hy : y ∈ Multiply.copies X N := member.mpr hx
  have mass : (∑ j ∈ row (extend G N) (Multiply.copies X N) y, Multiply.divide v N j) = 1 + z := by
    rw [row_eq, Multiply.total]; exact n
  have key : Multiply.copies (row G X x) N = row (extend G N) (Multiply.copies X N) y := (row_eq G X y).symm
  have sub' : Multiply.copies (row G X x) N ⊆ Multiply.copies X N :=
    fun _ hi => member.mpr (row_sub G X x (member.mp hi))
  let T := lengthCost (Multiply.copies X N) (Multiply.divide v N) (same l N)
  let Q := Glacier.value (extend G N) (Multiply.copies X N) (Multiply.divide v N) 4
  let L := tariff (extend G N) (Multiply.copies X N) (Multiply.copies (row G X x) N) (Multiply.divide v N) (same l N) 4 δ z T
  have nl (t₀ : Copies V N → ℝ) : Nonneg (Multiply.copies (row G X x) N) (L t₀) := nn u g sub' mi'
  obtain ⟨t₀, g₀, P₀, D₀, r₀, j₀, c₀⟩ := Multiply.acquire G (t.pos.mono (row_sub G X x)) N L
    (Track.continuous_price ..) nl (fun t₀ => uniform_price v l z _ _ _ t₀) (by linarith only [u.ud])
    (by norm_num : (0.49998 : ℝ) < 1 / 2)
  have fv : variance (Multiply.copies (row G X x) N) (Multiply.divide v N) t₀ ≤ δ ^ 2 / 2 :=
    c₀.trans (by
      have uN : (2000 : ℝ) ≤ N := by norm_num [N]
      apply (div_le_iff₀ (by linarith only [uN] : (0 : ℝ) < N)).mpr
      linarith only [n, u.uz, mul_self_le_mul_self (by norm_num) u.ld,
        mul_le_mul_of_nonneg_left uN (sq_nonneg δ)])
  have offer_res : ∃ (E : Arcs (Copies V N) (Copies V N × Copies V N)) (i : Mode) (s : ℝ),
      Deal E (extend G N) (Multiply.copies X N) (Multiply.copies (row G X x) N) (Multiply.divide v N) (same l N) 4 δ z T Q i s := by
    rcases le_or_gt z (D₀.total + D₀.margin (Multiply.copies (row G X x) N) (Multiply.divide v N) (L t₀)) with ok' | bad'
    · obtain ⟨E, s, res⟩ := contract (i := .free) u g sub' mi' r₀.pat r₀.cut j₀ trivial
        (by simp) (by simp) (ok'.trans (le_add_of_nonneg_right (mul_nonneg u.pd.le (rateFine u .free).nl)))
      exact ⟨E, .free, s, res⟩
    let c := ∑ j ∈ part (Multiply.copies (row G X x) N) t₀, main (Multiply.divide v N) t₀ j
    let k := ∑ j ∈ tail (Multiply.copies (row G X x) N) t₀, rem (Multiply.divide v N) t₀ j
    have y' : Survey (extend G N) (Multiply.copies X N) (Multiply.copies (row G X x) N) (Multiply.divide v N) (same l N) t₀ δ c k (1 + Kite.price 4 δ z T) T :=
      ⟨g.pos, g.len, sub', r₀.cut, r₀.cl, rfl, rfl, (len_mono g.pos.nn g.len sub').trans_eq rfl,
        g.pal, bx, full, u.pd.le, by linarith only [u.ud]⟩
    have nv := mul_nonneg u.pd.le (nRange u).1
    have pr : Plan (extend G N) (Multiply.copies X N) (Multiply.copies (row G X x) N) (Multiply.divide v N) (same l N) t₀ g₀ δ z
        (δ * Ivy.factor 4 δ z T) (δ * weight 4 z) (δ * weight 4 z) c k (Kite.price 4 δ z T) T
        (lengthCost (part (Multiply.copies (row G X x) N) t₀) (main (Multiply.divide v N) t₀) (same l N)) P₀
        (∑ j ∈ part (Multiply.copies (row G X x) N) t₀, main (Multiply.divide v N) t₀ j * surplus (extend G N) (Multiply.copies X N) (Multiply.divide v N) z j)
        (∑ j ∈ Multiply.copies X N, Multiply.divide v N j * surplus (extend G N) (Multiply.copies X N) (Multiply.divide v N) z j) D₀ :=
      ⟨y', r₀, j₀, u.pz.le, mul_nonneg u.pd.le (gRange u).1, nv, nv,
        (r₀.cut.total _).trans ((Multiply.total _ _ N).trans n), mi', le_rfl, rfl, rfl, bad'⟩
    have uk4 : k ≤ 4.001 * z := by
      linarith only [pr.budget, pr.nP, mul_nonneg pr.nγ pr.nE, mul_nonneg pr.nν pr.nJ, u.pz]
    have ak := div_mul_cancel₀ k u.pz.ne'
    have ch_res : ∃ i : Mode, i.fits z ∧ (i ≠ .free → k ≤ 4.001 * z) ∧ (i = .near → k ≤ 1.12 * z) ∧
        z ≤ D₀.total + D₀.margin (Multiply.copies (row G X x) N) (Multiply.divide v N) (L t₀) + δ * i.fine 4 δ z T Q := by
      rcases le_total (k / z) (Ivy.limit 4) with y0 | y0
      · refine ⟨.near, trivial, fun _ => uk4, fun _ => (div_le_iff₀ u.pz).mp (y0.trans (Ivy.limit_le 4)), ?_⟩
        simp [Mode.fine, Mode.fee, ← mul_assoc]
        exact Ivy.low Oriole.low_ge4 (by decide) u pr tp ir' fv ak y0
      have g_ua := (div_le_iff₀ u.pz).mpr uk4
      rcases le_total z 0.06 with hz0 | hz0
      · refine ⟨.small, hz0, fun _ => uk4, by simp, ?_⟩
        simp [Mode.fine, Mode.fee, ← mul_assoc]
        exact Wren.Piper.small_z u pr tp ir' fv ak (le_trans (by norm_num [Ivy.limit]) y0) g_ua hz0
      refine ⟨.far, hz0, fun _ => uk4, by simp, ?_⟩
      rw [Mode.fine, if_pos rfl]
      exact supply_b4 hcert hr ur u g rfl rfl (by dsimp only [Q]; rw [Forest.unroll, sub_add_cancel]) pr fv ak y0 g_ua hz0
    obtain ⟨i, fit, all, lo, pay⟩ := ch_res
    obtain ⟨E, s, res⟩ := contract u g sub' mi' r₀.pat r₀.cut j₀ fit all lo pay
    exact ⟨E, i, s, res⟩
  obtain ⟨D, i, s', r_deal⟩ := offer_res
  rw [key] at r_deal
  exact drop rfl g bx tp ir' (by omega) hy mass u (ih 3 (by omega)) r_deal

end
end LocalF4

private lemma forest_holds_to_prop {δ : ℝ} {b : ℕ} (h : Bounty.Packet617.Forest.Holds δ b) :
    0 < b → ∀ {U : Type} [Fintype U] (a : U → U → Prop) [DecidableRel a] (Y : Finset U) (v t : U → ℝ),
      let q := fun f : U → ℝ => ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if a i j then 1 else 0
      let g := fun f : U → ℝ => ∑ i ∈ Y, t i * f i
      (∀ x, a x x) → (∀ x y, a x y → a y x) → (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬a x y) → I.card ≤ b) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → q f ≤ (1 - δ) * (∑ i ∈ Y, f i ^ 2 / v i) + δ * g f ^ 2) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) → q f ≤ g f ^ 2 - 2 * (1 - δ) * (g f - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      (∀ C ⊆ Y, (∀ x ∈ C, ∀ y ∈ C, a x y) → ∑ i ∈ C, v i * max 0 (2 - t i) ≤ 1 - δ) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let E := q v - m
      (b : ℝ) ≤ m → E + 1.53 * T ≤ 1.026 → E + 2.53 * δ ≤ 1.026 →
      let u := if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then 1.08 + 0.22 * E + 0.865 * T else 1.27 + 0.454 * E + 0.89 * T
      m - b ≤ δ * (u * E + (2 + 1.04 * δ + T) * T) := by
  intro pb U _ a _ Y v t q g hdiag hsym hpos hlen hcap hpal hbox hgap hiris m T E hbm hE1 hE2 u
  let G : Bounty.Packet617.Web U := ⟨a, hdiag, fun hxy => hsym _ _ hxy⟩
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = q f := fun f => by
    simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit, G, q]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> rfl
  have hval : Bounty.Packet617.Glacier.value G Y v b = E := by
    simp only [Bounty.Packet617.Glacier.value, Bounty.Packet617.energy, hsq, E, m]; ring
  have hsys : Bounty.Packet617.System G Y v t δ b :=
    ⟨hpos, hlen, hcap, fun f hf => by simpa only [hsq, Bounty.Packet617.normCost, g] using hpal f hf⟩
  have hbx : Bounty.Packet617.Box G Y v t δ :=
    fun f hf hle => by simpa only [hsq, g] using hbox f hf hle
  have hir : Bounty.Packet617.Iris.Bound G Y v t δ :=
    fun C hC hcl => hiris C hC hcl
  have hsf : Bounty.Packet617.Forest.Safe G Y v t δ b :=
    ⟨by simpa only [hval, Bounty.Packet617.lengthCost] using hE1,
     by simpa only [hval] using hE2⟩
  have res := h hsys hbx hgap hir pb hbm hsf
  have hu : Bounty.Packet617.Forest.unit b E (∑ i ∈ Y, v i * (t i - 1)) = u := by
    unfold Bounty.Packet617.Forest.unit Bounty.Packet617.Forest.fare
      Bounty.Packet617.Forest.quad Bounty.Packet617.Forest.tilt
    dsimp only [u, T]
    by_cases h1 : b ≤ 1
    · have h2 : b ≤ 2 := by omega
      simp [h1, h2]
    · by_cases h2 : b = 2
      · subst h2; simp
      · have h2' : ¬ b ≤ 2 := by omega
        by_cases h3 : b = 3
        · subst h3; simp
        · simp [h1, h2, h2', h3]
  simpa only [Bounty.Packet617.Forest.Target, Bounty.Packet617.Forest.phi,
    Bounty.Packet617.lengthCost, hval, hu] using res

private lemma prop_to_forest_holds {δ : ℝ} {b : ℕ}
    (hp : 0 < b → ∀ {U : Type} [Fintype U] (a : U → U → Prop) [DecidableRel a] (Y : Finset U) (v t : U → ℝ),
      let q := fun f : U → ℝ => ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if a i j then 1 else 0
      let g := fun f : U → ℝ => ∑ i ∈ Y, t i * f i
      (∀ x, a x x) → (∀ x y, a x y → a y x) → (∀ i ∈ Y, 0 < v i) → (∀ i ∈ Y, 1 ≤ t i) →
      (∀ I ⊆ Y, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → ¬a x y) → I.card ≤ b) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → q f ≤ (1 - δ) * (∑ i ∈ Y, f i ^ 2 / v i) + δ * g f ^ 2) →
      (∀ f, (∀ i ∈ Y, 0 ≤ f i) → (∀ i ∈ Y, f i ≤ v i) → q f ≤ g f ^ 2 - 2 * (1 - δ) * (g f - 1)) →
      (∀ i ∈ Y, t i = 1 ∨ 2 ≤ t i) →
      (∀ C ⊆ Y, (∀ x ∈ C, ∀ y ∈ C, a x y) → ∑ i ∈ C, v i * max 0 (2 - t i) ≤ 1 - δ) →
      let m := ∑ i ∈ Y, v i
      let T := ∑ i ∈ Y, v i * (t i - 1)
      let E := q v - m
      (b : ℝ) ≤ m → E + 1.53 * T ≤ 1.026 → E + 2.53 * δ ≤ 1.026 →
      let u := if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then 1.08 + 0.22 * E + 0.865 * T else 1.27 + 0.454 * E + 0.89 * T
      m - b ≤ δ * (u * E + (2 + 1.04 * δ + T) * T)) :
    Bounty.Packet617.Forest.Holds δ b := by
  intro U _ G Y v t hsys hbx hgap hir pb hbm hsf
  classical
  have hsq : ∀ f : U → ℝ, Bounty.Packet617.sq G Y f = ∑ i ∈ Y, ∑ j ∈ Y, f i * f j * if G.link i j then 1 else 0 :=
    fun f => by simp only [Bounty.Packet617.sq, Bounty.Packet617.rect, Bounty.Packet617.Web.hit]
  have hval : Bounty.Packet617.Glacier.value G Y v b =
      (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) := by
    simp only [Bounty.Packet617.Glacier.value, Bounty.Packet617.energy, hsq]; ring
  have hE1 : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      1.53 * (∑ i ∈ Y, v i * (t i - 1)) ≤ 1.026 := by
    simpa only [hval, Bounty.Packet617.lengthCost] using hsf.1
  have hE2 : (∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i) +
      2.53 * δ ≤ 1.026 := by
    simpa only [hval] using hsf.2
  have res := hp pb G.link Y v t G.diag (fun _ _ h => G.sym h) hsys.pos hsys.len hsys.cap
    (fun f hf => by simpa only [hsq, Bounty.Packet617.normCost] using hsys.pal f hf)
    (fun f hf hle => by simpa only [hsq] using hbx f hf hle)
    hgap (fun C hC hcl => hir C hC hcl) hbm hE1 hE2
  have hu : Bounty.Packet617.Forest.unit b
      ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i))
      (∑ i ∈ Y, v i * (t i - 1)) =
      if b ≤ 1 then 0 else if b = 2 then 0.8 else if b = 3 then
        1.08 + 0.22 * ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i)) +
          0.865 * (∑ i ∈ Y, v i * (t i - 1))
      else 1.27 + 0.454 * ((∑ i ∈ Y, ∑ j ∈ Y, v i * v j * if G.link i j then 1 else 0) - (∑ i ∈ Y, v i)) +
        0.89 * (∑ i ∈ Y, v i * (t i - 1)) := by
    unfold Bounty.Packet617.Forest.unit Bounty.Packet617.Forest.fare
      Bounty.Packet617.Forest.quad Bounty.Packet617.Forest.tilt
    by_cases h1 : b ≤ 1
    · have h2 : b ≤ 2 := by omega
      simp [h1, h2]
    · by_cases h2 : b = 2
      · subst h2; simp
      · have h2' : ¬ b ≤ 2 := by omega
        by_cases h3 : b = 3
        · subst h3; simp
        · simp [h1, h2, h2', h3]
  simpa only [Bounty.Packet617.Forest.Target, Bounty.Packet617.Forest.phi,
    Bounty.Packet617.lengthCost, hval, hu] using res

theorem OMA.solution : OMA.R_Erdos617_erdos_617_R5_H4_R1_H2_R1_H2_R1.H3 := by
  intro hcert r hr ur δ P ih
  have ih4 : ∀ b < 4, Bounty.Packet617.Forest.Holds δ b := fun b hb => prop_to_forest_holds (ih b hb)
  exact fun pb {U} instU a instA Y v t => @forest_holds_to_prop _ _ (LocalF4.holds_b4 hcert hr ur ih4) pb U instU a instA Y v t
