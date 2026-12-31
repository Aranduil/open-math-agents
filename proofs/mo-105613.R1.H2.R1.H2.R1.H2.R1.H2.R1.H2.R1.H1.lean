import OMAReductions.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Credit: @sashaMSU
-- Source: the two criteria in the parent reduction by @KirAnRumyantsev1.
-- Adapted the card lift and double-counting method from my proof in #411473.
open OMA.S_mo_105613
namespace JointDeck
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} (A : Fin n → Fin n → Prop)
def ind (P : Prop) : ℕ := if P then 1 else 0
def deg (x : Fin n) := ∑ u, ind (A u x)
def rest (v x : Fin n) := ∑ u, if u = v then 0 else ind (A u x)

lemma restore (v x : Fin n) : rest A v x + ind (A v x) = deg A x := by
  have E : ind (A v x) = ∑ u, if u = v then ind (A u x) else 0 := by simp
  unfold rest deg
  rw [E, ← sum_add_distrib]
  exact sum_congr rfl fun u _ => by by_cases h : u = v <;> simp [h]


def rev (x y : Fin n) := A y x
def hit (i j : ℕ) (x : Fin n) := ind (deg A x = i ∧ deg (rev A) x = j)
def cnt (i j : ℕ) := ∑ x, hit A i j x
def entry (i j : ℕ) (v x : Fin n) :=
  if x = v then 0 else ind (rest A v x = i ∧ rest (rev A) v x = j)
def total (i j : ℕ) := ∑ v, ∑ x, entry A i j v x

lemma anti (ha : WellFounded A) {u v} (h : A u v) : ¬ A v u :=
  fun l => ha.transGen.irrefl.irrefl u ((Relation.TransGen.single h).tail l)

lemma count (ha : WellFounded A) (i j : ℕ) :
    total A i j + (1+i+j)*cnt A i j =
      n*cnt A i j + (i+1)*cnt A (i+1) j + (j+1)*cnt A i (j+1) := by
  have point (x v : Fin n) :
      entry A i j v x + (ind (v=x) + ind (A v x) + ind (rev A v x))*hit A i j x =
      hit A i j x + ind (A v x)*hit A (i+1) j x + ind (rev A v x)*hit A i (j+1) x := by
    have H := restore A v x
    have K := restore (rev A) v x
    by_cases h : x = v
    · subst v; simp [entry,ind,rev,ha.irrefl.irrefl]
    by_cases g : A v x
    · have r : ¬ rev A v x := anti A ha g
      simp [ind,g,r] at H K
      simp only [entry,if_neg h,hit,ind,if_neg (Ne.symm h),if_pos g,if_neg r,
        zero_add,add_zero,one_mul,zero_mul]
      split_ifs <;> omega
    by_cases r : rev A v x
    · simp [ind,g,r] at H K
      simp only [entry,if_neg h,hit,ind,if_neg (Ne.symm h),if_neg g,if_pos r,
        zero_add,add_zero,one_mul,zero_mul]
      split_ifs <;> omega
    simp [ind,g,r] at H K
    simp [entry,hit,ind,h,Ne.symm h,g,r,H,K]
  unfold total cnt
  rw [sum_comm]
  simp only [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have S := sum_congr (s₁ := univ) rfl (fun v _ => point x v)
  have one : ∑ v, ind (v=x) = 1 := by
    have eq (v : Fin n) : ind (v=x) = if v=x then 1 else 0 := by
      by_cases h : v=x <;> simp [ind,h]
    simp [eq]
  have eg (G : Fin n → Fin n → Prop) : ∑ v, ind (G v x) = deg G x := rfl
  simp only [sum_add_distrib,← sum_mul,one,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,eg] at S
  have coeff (p q : ℕ) (f : ℕ → ℕ → ℕ) :
      f (deg A x) (deg (rev A) x) * hit A p q x = f p q * hit A p q x := by
    by_cases e : deg A x = p ∧ deg (rev A) x = q
    · rw [e.1,e.2]
    simp [hit,ind,e]
  rw [coeff i j (fun a b => 1+a+b),coeff (i+1) j (fun a _ => a),
    coeff i (j+1) (fun _ b => b)] at S
  exact S

variable {A} {B : Fin n → Fin n → Prop}

lemma liftCard (v w : Fin n) (h : Isomorphic (deleteVertex A v) (deleteVertex B w)) :
    ∃ e : Equiv.Perm (Fin n), e v = w ∧
      (∀ x y, x ≠ v → y ≠ v → (A x y ↔ B (e x) (e y))) ∧
      ∀ x, x ≠ v → rest A v x = rest B w (e x) ∧ rest (rev A) v x = rest (rev B) w (e x) := by
  obtain ⟨p,hp⟩ := h
  let e := (Equiv.optionSubtypeNe v).symm.trans
    ((Equiv.optionCongr p).trans (Equiv.optionSubtypeNe w))
  have ev : e v = w := by simp [e]
  have iso (x y) (hx : x ≠ v) (hy : y ≠ v) : A x y ↔ B (e x) (e y) := by
    simpa [deleteVertex,e,Equiv.optionSubtypeNe_symm_of_ne hx,
      Equiv.optionSubtypeNe_symm_of_ne hy] using hp ⟨x,hx⟩ ⟨y,hy⟩
  refine ⟨e,ev,iso,fun x hx => ?_⟩
  constructor <;> unfold rest
  all_goals
    conv_rhs => rw [← Equiv.sum_comp e]
    refine sum_congr rfl fun u _ => ?_
    by_cases hu : u = v
    · simp [hu,ev]
    have ne : e u ≠ w := ev ▸ e.injective.ne hu
  · simp [hu,ne,iso u x hu hx]
  · simp [rev,hu,ne,iso x u hx hu]

lemma total_eq (hd : HaveSameDeck A B) (i j : ℕ) : total A i j = total B i j := by
  obtain ⟨f,hf⟩ := hd
  unfold total
  conv_rhs => rw [← Equiv.sum_comp f]
  refine sum_congr rfl fun v _ => ?_
  obtain ⟨e,ev,_,he⟩ := liftCard v (f v) (hf v)
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun x _ => ?_
  by_cases hx : x = v
  · simp [entry,hx,ev]
  have ne : e x ≠ f v := ev ▸ e.injective.ne hx
  simp [entry,hx,ne,(he x hx).1,(he x hx).2]


lemma ind_sum (P : Fin n → Prop) [DecidablePred P] : ∑ x, ind (P x) = #(univ.filter P) := by
  have eq (x) : ind (P x) = if P x then 1 else 0 := by
    by_cases h : P x <;> simp [ind,h]
  simp [eq]

lemma cnt_card (i j : ℕ) : cnt A i j = #{x | deg A x = i ∧ deg (rev A) x = j} :=
  ind_sum _

lemma cap (ha : WellFounded A) (k : ℕ) (hk : k ≤ n) :
    k + (∑ x, ind (k ≤ deg A x)) ≤ n := by
  rw [ind_sum]
  let S := univ.filter (fun x => k ≤ deg A x)
  change k + S.card ≤ n
  by_cases h : S.Nonempty
  · obtain ⟨v,hv,m⟩ := ha.has_min (S : Set (Fin n)) (by obtain ⟨x,hx⟩ := h; exact ⟨x,hx⟩)
    have d := (mem_filter.mp hv).2
    change k ≤ deg A v at d
    unfold deg at d
    rw [ind_sum] at d
    have dis : Disjoint (univ.filter (fun x => A x v)) S :=
      disjoint_left.mpr fun x hx xs => m x xs (mem_filter.mp hx).2
    have L := card_le_univ ((univ.filter (fun x => A x v)) ∪ S)
    rw [card_union_of_disjoint dis,Fintype.card_fin] at L
    omega
  rw [not_nonempty_iff_eq_empty.mp h,card_empty]; exact hk

lemma cap1 (ha : WellFounded A) (k j : ℕ) (hk : k ≤ n) : k + cnt A k j ≤ n := by
  refine le_trans (Nat.add_le_add_left ?_ _) (cap ha k hk)
  unfold cnt
  apply sum_le_sum
  intro x _
  unfold hit ind
  split_ifs <;> omega

lemma cap3 (ha : WellFounded A) (k j : ℕ) (hk : k ≤ n) :
    k + (cnt A (k+1) 0 + cnt A k j + cnt A k (j+1)) ≤ n := by
  refine le_trans (Nat.add_le_add_left ?_ _) (cap ha k hk)
  unfold cnt
  rw [← sum_add_distrib,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  unfold hit ind
  split_ifs <;> omega

lemma recEq (ha : WellFounded A) (hb : WellFounded B) (hd : HaveSameDeck A B) (i j : ℕ) :
    n*cnt A i j + (i+1)*cnt A (i+1) j + (j+1)*cnt A i (j+1) + (1+i+j)*cnt B i j =
    n*cnt B i j + (i+1)*cnt B (i+1) j + (j+1)*cnt B i (j+1) + (1+i+j)*cnt A i j := by
  linarith only [count A ha i j,count B hb i j,total_eq hd i j]

/-- At the last differing row K the discrepancies alternate as binomial
coefficients of order s = n-1-K. The first three entries force s ≤ 3.
Counting at row K-1 then contradicts the topological ordering bound. -/
lemma boundary (hn : 9 ≤ n) (ha : WellFounded A) (hb : WellFounded B) (hd : HaveSameDeck A B)
    (K : ℕ) (hk : K < n) (next : ∀ j, cnt A (K+1) j = cnt B (K+1) j) :
    cnt A K 0 ≤ cnt B K 0 := by
  by_contra! h
  obtain ⟨s,hs⟩ := Nat.exists_eq_add_of_le (show K+1 ≤ n from hk)
  have diff (j : ℕ) :
      s*cnt A K j + (j+1)*cnt A K (j+1) + j*cnt B K j =
      s*cnt B K j + (j+1)*cnt B K (j+1) + j*cnt A K j := by
    have e := recEq ha hb hd K j
    rw [next j] at e
    linarith only [e,congrArg (· * cnt A K j) hs,congrArg (· * cnt B K j) hs]
  have d1 : cnt A K 1 + s ≤ cnt B K 1 := by
    linarith only [diff 0,Nat.mul_le_mul_left s (show cnt B K 0 + 1 ≤ cnt A K 0 from h)]
  have small : s ≤ 3 := by
    by_contra! big
    obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show 4 ≤ s from big)
    have d := diff 1
    rw [ht] at d d1 hs
    linarith only [d,Nat.mul_le_mul_left (3+t) d1,cap1 ha K 2 hk.le,
      Nat.zero_le (cnt B K 2),Nat.zero_le t,Nat.zero_le (t*t),hs]
  cases K with
  | zero => omega
  | succ k =>
    have lower (j : ℕ) :
        (s+1)*cnt A k j + (k+1)*cnt A (k+1) j + (j+1)*cnt A k (j+1) + j*cnt B k j =
        (s+1)*cnt B k j + (k+1)*cnt B (k+1) j + (j+1)*cnt B k (j+1) + j*cnt A k j := by
      linarith only [recEq ha hb hd k j,congrArg (· * cnt A k j) hs,congrArg (· * cnt B k j) hs]
    have big : 5 ≤ k+1 := by omega
    by_cases z : s = 0
    · have l := lower 0
      rw [z] at l hs
      linarith only [l,cap3 hb k 0 (by omega),hs,big,Nat.zero_le (cnt B (k+1) 0),
        Nat.zero_le (cnt A k 0),Nat.zero_le (cnt A k 1),
        Nat.mul_le_mul_left (k+1) (show cnt B (k+1) 0 + 1 ≤ cnt A (k+1) 0 from h)]
    have l := lower 1
    have capA := cap3 ha k 1 (by omega)
    have pos : 1 ≤ cnt A (k+1) 0 := by omega
    have d := Nat.mul_le_mul_left (k+1) d1
    have sn : s = 1 ∨ s = 2 ∨ s = 3 := by omega
    rcases sn with rfl | rfl | rfl <;>
      linarith only [l,capA,d,hs,big,pos,Nat.zero_le (cnt B k 1),Nat.zero_le (cnt B k 2),
        Nat.zero_le (cnt A k 2)]

lemma counts (hn : 9 ≤ n) (ha : WellFounded A) (hb : WellFounded B) (hd : HaveSameDeck A B)
    (K : ℕ) (hk : K ≤ n) : ∀ j, cnt A K j = cnt B K j := by
  have revDeck : HaveSameDeck B A := by
    obtain ⟨f,h⟩ := hd
    refine ⟨f.symm,fun w => ?_⟩
    have e := h (f.symm w)
    rw [f.apply_symm_apply] at e
    obtain ⟨p,hp⟩ := e
    exact ⟨p.symm,fun x y => by simpa using (hp (p.symm x) (p.symm y)).symm⟩
  induction hk using Nat.decreasingInduction with
  | self =>
    intro j
    have u := cap1 ha n j le_rfl
    have v := cap1 hb n j le_rfl
    omega
  | of_succ k h ih =>
    intro j
    induction j with
    | zero =>
      exact le_antisymm (boundary hn ha hb hd k h ih)
        (boundary hn hb ha revDeck k h fun j => (ih j).symm)
    | succ j hj =>
      have q := recEq ha hb hd k j
      rw [ih j,hj] at q
      apply Nat.eq_of_mul_eq_mul_left (Nat.succ_pos j)
      linarith only [q]

lemma card_deg (x : Fin n) : Nat.card {u // A u x} = deg A x := by
  classical
  have eq (u : Fin n) : ind (A u x) = if A u x then 1 else 0 := by
    by_cases h : A u x <;> simp [ind,h]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  simp [deg,eq]


def supp (A : Fin n → Fin n → Prop) (i j : ℕ) := ∃ x, deg A x = i ∧ deg (rev A) x = j

lemma joint (hn : 9 ≤ n) (ha : WellFounded A) (hb : WellFounded B) (hd : HaveSameDeck A B)
    (gap : ∀ i j, (supp A i j → ¬ supp A (i+1) j ∧ ¬ supp A i (j+1)) ∧
      (supp A (i+1) j → ¬ supp A i (j+1))) : Isomorphic A B := by
  have supported (x : Fin n) : supp A (deg B x) (deg (rev B) x) := by
    have le : deg B x ≤ n := by
      unfold deg
      rw [ind_sum]
      exact (card_le_univ _).trans_eq (Fintype.card_fin n)
    have h := counts hn ha hb hd _ le (deg (rev B) x)
    rw [cnt_card,cnt_card] at h
    have pos := (card_pos (s := univ.filter (fun y =>
      deg B y = deg B x ∧ deg (rev B) y = deg (rev B) x))).mpr ⟨x,mem_filter.mpr ⟨mem_univ _,rfl,rfl⟩⟩
    rw [← h] at pos
    obtain ⟨y,hy⟩ := card_pos.mp pos
    exact ⟨y,(mem_filter.mp hy).2⟩
  obtain ⟨f,hf⟩ := hd
  let v : Fin n := ⟨0,by omega⟩
  obtain ⟨e,ev,iso,he⟩ := liftCard v (f v) (hf v)
  have matchEdges (x) (hx : x ≠ v) : (A v x ↔ B (e v) (e x)) ∧ (A x v ↔ B (e x) (e v)) := by
    have s : supp A (deg A x) (deg (rev A) x) := ⟨x,rfl,rfl⟩
    have t := supported (e x)
    rw [← restore A v x,← restore (rev A) v x] at s
    rw [← restore B (f v) (e x),← restore (rev B) (f v) (e x),
      ← (he x hx).1,← (he x hx).2] at t
    rw [ev]
    have g := gap (rest A v x) (rest (rev A) v x)
    have u := anti A ha (u:=v) (v:=x)
    have w := anti B hb (u:=f v) (v:=e x)
    change supp A (_ + ind (A v x)) (_ + ind (A x v)) at s
    change supp A (_ + ind (B (f v) (e x))) (_ + ind (B (e x) (f v))) at t
    by_cases a : A v x <;> by_cases b : A x v <;>
      by_cases c : B (f v) (e x) <;> by_cases d : B (e x) (f v) <;>
      simp [ind,a,b,c,d] at s t ⊢ <;> tauto
  refine ⟨e,fun x y => ?_⟩
  by_cases hx : x = v
  · subst x
    by_cases hy : y = v
    · subst y; simp [ha.irrefl.irrefl,hb.irrefl.irrefl]
    exact (matchEdges y hy).1
  by_cases hy : y = v
  · subst y; exact (matchEdges x hx).2
  exact iso x y hx hy

/- Removing a vertex with a surviving twin cannot create any new twins.
Thus the number of ordered distinct twin pairs falls by twice the
number of its twins. At every other deletion this number cannot fall. -/
def twins (A : Fin n → Fin n → Prop) (x y : Fin n) :=
  ∀ z, (A x z ↔ A y z) ∧ (A z x ↔ A z y)
def same (A : Fin n → Fin n → Prop) (v x y : Fin n) :=
  ∀ z, z ≠ v → (A x z ↔ A y z) ∧ (A z x ↔ A z y)
def mass (A : Fin n → Fin n → Prop) (x : Fin n) := ∑ y, ind (x ≠ y ∧ twins A x y)
def score (A : Fin n → Fin n → Prop) := ∑ x, mass A x
def leftOver (A : Fin n → Fin n → Prop) (v x : Fin n) :=
  ∑ y, ind (x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ same A v x y)
def after (A : Fin n → Fin n → Prop) (v : Fin n) := ∑ x, leftOver A v x

lemma flip {x y} (h : twins A x y) : twins A y x :=
  fun z => ⟨(h z).1.symm,(h z).2.symm⟩

lemma mass_eq {x y} (h : twins A x y) : mass A x = mass A y := by
  have f (z) : (x ≠ z ∧ twins A x z) ↔ (y ≠ Equiv.swap x y z ∧ twins A y (Equiv.swap x y z)) := by
    by_cases zx : z = x
    · simp [zx]
    by_cases zy : z = y
    · subst z; simp [h,flip h,zx,Ne.symm zx]
    rw [Equiv.swap_apply_of_ne_of_ne zx zy]
    exact ⟨fun a => ⟨Ne.symm zy,fun w => ⟨(h w).1.symm.trans (a.2 w).1,
      (h w).2.symm.trans (a.2 w).2⟩⟩,fun a => ⟨Ne.symm zx,fun w =>
        ⟨(h w).1.trans (a.2 w).1,(h w).2.trans (a.2 w).2⟩⟩⟩
  unfold mass
  conv_rhs => rw [← Equiv.sum_comp (Equiv.swap x y)]
  exact sum_congr rfl fun z _ => congrArg ind (propext (f z))

lemma hasTwin (x : Fin n) : 0 < mass A x ↔ ∃ y, x ≠ y ∧ twins A x y := by
  unfold mass
  rw [ind_sum,card_pos]
  simp [Finset.Nonempty]

lemma noNew {v : Fin n} (hv : 0 < mass A v) (x y : Fin n) :
    same A v x y ↔ twins A x y := by
  obtain ⟨w,ne,hw⟩ := (hasTwin _).mp hv
  refine ⟨fun h z => ?_,fun h z _ => h z⟩
  by_cases zv : z = v
  · subst z
    exact ⟨(hw x).2.trans ((h w ne.symm).1.trans (hw y).2.symm),
      (hw x).1.trans ((h w ne.symm).2.trans (hw y).1.symm)⟩
  exact h z zv

lemma left_drop {v x : Fin n} (hx : x ≠ v) (hv : 0 < mass A v) :
    leftOver A v x + ind (v ≠ x ∧ twins A v x) = mass A x := by
  unfold leftOver mass
  rw [← sum_erase_add univ (fun y => ind (x ≠ y ∧ twins A x y)) (mem_univ v),
    ← sum_erase_add _ _ (mem_univ v)]
  have e : twins A v x ↔ twins A x v := ⟨flip,flip⟩
  rw [show ind (x ≠ v ∧ v ≠ v ∧ x ≠ v ∧ same A v x v) = 0 by simp [ind],add_zero]
  congr 1
  · apply sum_congr rfl
    intro y hy
    simp [hx,(mem_erase.mp hy).1,noNew hv]
  · simp [hx,hx.symm,e]

lemma dropEq {v : Fin n} (hv : 0 < mass A v) :
    after A v + 2*mass A v = score A := by
  have h := sum_congr (s₁ := univ.erase v) rfl fun x hx => left_drop (mem_erase.mp hx).1 hv
  rw [sum_add_distrib] at h
  unfold score after
  rw [← sum_erase_add _ _ (mem_univ v),← sum_erase_add univ (mass A) (mem_univ v)]
  have e : leftOver A v v = 0 := by simp [leftOver,ind]
  have f : ∑ x ∈ univ.erase v, ind (v ≠ x ∧ twins A v x) = mass A v := by
    unfold mass
    rw [← sum_erase_add univ (fun y => ind (v ≠ y ∧ twins A v y)) (mem_univ v)]
    simp [ind]
  rw [f] at h
  rw [e]; omega

lemma score_le (v : Fin n) : score A ≤ after A v + 2 * mass A v := by
  by_cases h : 0 < mass A v
  · exact (dropEq h).ge
  have one : ∀ y, v ≠ y → ¬ twins A v y := fun y ne t => h ((hasTwin v).mpr ⟨y,ne,t⟩)
  apply le_trans _ (Nat.le_add_right _ _)
  unfold score after
  apply sum_le_sum
  intro x _
  unfold mass leftOver
  apply sum_le_sum
  intro y _
  by_cases a : x ≠ y ∧ twins A x y
  · have xv : x ≠ v := by rintro rfl; exact one _ a.1 a.2
    have yv : y ≠ v := by rintro rfl; exact one _ a.1.symm (flip a.2)
    have s : same A v x y := fun z _ => a.2 z
    simp [ind,xv,yv,s,a.1,a.2]
  simp [ind,a]

lemma anyTwin (h : 0 < score A) : ∃ v, 0 < mass A v := by
  by_contra! e
  have z (v) : mass A v = 0 := Nat.eq_zero_of_le_zero (e v)
  simp [score,z] at h

lemma cardIso {v w} (e : Equiv.Perm (Fin n)) (ev : e v = w)
    (iso : ∀ x y, x ≠ v → y ≠ v → (A x y ↔ B (e x) (e y))) :
    ∀ x, leftOver A v x = leftOver B w (e x) := by
  subst w
  intro x
  unfold leftOver
  conv_rhs => rw [← Equiv.sum_comp e]
  refine sum_congr rfl fun y _ => ?_
  by_cases hx : x = v
  · simp [hx]
  by_cases hy : y = v
  · simp [hy]
  have H : same A v x y ↔ same B (e v) (e x) (e y) := by
    constructor
    · intro h t
      obtain ⟨z,rfl⟩ := e.surjective t
      intro ne
      have nz := mt (congrArg e) ne
      rw [← iso x z hx nz,← iso y z hy nz,← iso z x nz hx,← iso z y nz hy]
      exact h z nz
    · intro h z nz
      rw [iso x z hx nz,iso y z hy nz,iso z x nz hx,iso z y nz hy]
      exact h (e z) (e.injective.ne nz)
  simp [H]

lemma after_eq {v w} (h : Isomorphic (deleteVertex A v) (deleteVertex B w)) :
    after A v = after B w := by
  obtain ⟨e,ev,iso,_⟩ := liftCard v w h
  unfold after
  conv_rhs => rw [← Equiv.sum_comp e]
  exact sum_congr rfl fun x _ => cardIso e ev iso x

lemma pos_sum (g : Fin n → ℕ) : 0 < ∑ x, g x ↔ ∃ x, 0 < g x := by
  constructor
  · intro l
    by_contra! h
    have z (x) := Nat.eq_zero_of_le_zero (h x)
    simp [z] at l
  · rintro ⟨x,hx⟩
    rw [← sum_erase_add _ _ (mem_univ x)]
    omega

/-- At most n-1 coordinates can each be the sole distinction between
two rows of the two-sided adjacency table. -/
lemma positive (hn : 0 < n) (all : ∀ v, 0 < after A v) : 0 < score A := by
  classical
  by_contra no
  let row (S : Finset (Fin n)) (x z : Fin n) :=
    if z ∈ S then (A x z,A z x) else (False,False)
  have aug (S : Finset (Fin n)) : S.card < (univ.image (row S)).card := by
    induction S using Finset.induction_on with
    | empty =>
      simp only [card_empty]
      exact card_pos.mpr ⟨_,mem_image_of_mem _ (mem_univ (⟨0,hn⟩ : Fin n))⟩
    | @insert v S hv ih =>
      rw [card_insert_of_notMem hv]
      have h := all v
      unfold after at h
      obtain ⟨x,hx⟩ := (pos_sum _).mp h
      unfold leftOver at hx
      obtain ⟨y,hy⟩ := (pos_sum _).mp hx
      have pair : x ≠ v ∧ y ≠ v ∧ x ≠ y ∧ same A v x y := by
        by_contra l
        simp [ind,l] at hy
      let cut (r : Fin n → Prop × Prop) := fun z => if z ∈ S then r z else (False,False)
      have proj (u) : cut (row (insert v S) u) = row S u := by
        funext z
        by_cases hz : z ∈ S <;> simp [cut,row,hz]
      have eq : (univ.image (row (insert v S))).image cut = univ.image (row S) := by
        rw [image_image]
        exact image_congr (fun u _ => proj u)
      by_contra! bad
      have inj := injOn_of_card_image_eq (le_antisymm (card_image_le (f:=cut))
        (by rw [eq]; omega) : ((univ.image (row (insert v S))).image cut).card =
          (univ.image (row (insert v S))).card)
      have e : row S x = row S y := by
        funext z
        by_cases hz : z ∈ S
        · have e := pair.2.2.2 z (fun h => hv (h ▸ hz))
          simp [row,hz,e.1,e.2]
        simp [row,hz]
      have E := inj (mem_image_of_mem _ (mem_univ x)) (mem_image_of_mem _ (mem_univ y))
        (by rw [proj,proj,e])
      have t : twins A x y := by
        intro z
        by_cases zv : z = v
        · subst z
          simpa [row] using congrFun E v
        exact pair.2.2.2 z zv
      exact no ((pos_sum _).mpr ⟨x,(hasTwin x).mpr ⟨y,pair.2.2.1,t⟩⟩)
  exact (not_lt_of_ge card_image_le) (aug univ)

def wide (A : Fin n → Fin n → Prop) := ∀ v w : Fin n, ∃ t, t ≠ v ∧ t ≠ w ∧ 0 < mass A t

lemma survives (wideA : wide A) (v : Fin n) : 0 < after A v := by
  by_cases hv : 0 < mass A v
  · obtain ⟨w,ne,tw⟩ := (hasTwin _).mp hv
    obtain ⟨t,tv,tw',ht⟩ := wideA v w
    have h := dropEq hv
    have m := mass_eq tw
    unfold score at h
    rw [← sum_erase_add _ _ (mem_univ v),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ w⟩),
      ← sum_erase_add _ _ (mem_erase.mpr ⟨tw',mem_erase.mpr ⟨tv,mem_univ t⟩⟩)] at h
    omega
  obtain ⟨x,_,_,hx⟩ := wideA v v
  have p : 0 < score A := (pos_sum _).mpr ⟨x,hx⟩
  have s := score_le (A:=A) v
  omega

lemma compareScores (f : Equiv.Perm (Fin n)) (matchC : ∀ v, after A v = after B (f v))
    (p : 0 < score A) (h : score A < score B) (wideAB : wide A ∨ wide B) : False := by
  obtain ⟨v,hv⟩ := anyTwin p
  obtain ⟨w,ne,tw⟩ := (hasTwin _).mp hv
  have hw : 0 < mass A w := (mass_eq tw) ▸ hv
  let D := score B - score A
  have l (x) (hx : 0 < mass A x) : 2 * mass A x + D ≤ 2 * mass B (f x) := by
    have a := dropEq hx
    rw [matchC] at a
    have b := score_le (A:=B) (f x)
    unfold D
    omega
  have third : ∃ t, t ≠ v ∧ t ≠ w ∧ 2 * mass A t < 2 * mass B (f t) := by
    rcases wideAB with a | b
    · obtain ⟨t,tv,tw',ht⟩ := a v w
      exact ⟨t,tv,tw',by have := l t ht; unfold D at this; omega⟩
    obtain ⟨z,zv,zw,hz⟩ := b (f v) (f w)
    obtain ⟨t,rfl⟩ := f.surjective z
    refine ⟨t,mt (congrArg f) zv,mt (congrArg f) zw,?_⟩
    by_cases ht : 0 < mass A t
    · have := l t ht
      unfold D at this
      omega
    omega
  obtain ⟨t,tv,tw',lt⟩ := third
  have point (x) : 2 * mass A x + (if x=v then D else 0) +
      (if x=w then D else 0) + (if x=t then 1 else 0) ≤ 2 * mass B (f x) := by
    by_cases xv : x = v
    · subst x; simpa [ne,tv.symm] using l v hv
    by_cases xw : x = w
    · subst x; simpa [ne.symm,tw'.symm] using l w hw
    by_cases xt : x = t
    · subst x; simpa [tv,tw'] using lt
    simp only [if_neg xv,if_neg xw,if_neg xt,add_zero]
    by_cases hx : 0 < mass A x
    · have := l x hx; omega
    omega
  have s := sum_le_sum (s:=univ) (fun x _ => point x)
  simp only [sum_add_distrib,← mul_sum,Equiv.sum_comp f] at s
  change 2 * score A + _ + _ + _ ≤ 2 * score B at s
  simp at s
  unfold D at s
  omega

lemma mass_card (A : Fin n → Fin n → Prop) (x) :
    Nat.card {y // ∀ z, (A y z ↔ A x z) ∧ (A z y ↔ A z x)} = mass A x + 1 := by
  classical
  change Nat.card {y // twins A y x} = _
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  unfold mass
  rw [← ind_sum,← sum_erase_add _ _ (mem_univ x),
    ← sum_erase_add univ (fun y => ind (x ≠ y ∧ twins A x y)) (mem_univ x)]
  rw [show ind (twins A x x) = 1 from if_pos (fun _ => ⟨Iff.rfl,Iff.rfl⟩),
    show ind (x ≠ x ∧ twins A x x) = 0 by simp [ind],add_zero]
  congr 1
  apply sum_congr rfl
  intro y hy
  rw [and_iff_right (mem_erase.mp hy).1.symm]
  exact congrArg ind (propext ⟨flip,flip⟩)

lemma many (hn : 9 ≤ n) {v} (pos : 0 < mass A v) (gap : ∀ y, mass A v ≠ mass A y + 1) :
    wide A := by
  intro u w
  by_contra h
  have sub (x) (hx : 0 < mass A x) : x ∈ ({u,w} : Finset (Fin n)) := by
    by_cases xu : x = u
    · simp [xu]
    by_cases xw : x = w
    · simp [xw]
    exact (h ⟨x,xu,xw,hx⟩).elim
  have small : ({u,w} : Finset (Fin n)).card ≤ 2 := by
    by_cases e : u = w <;> simp [e]
  have e : mass A v + 1 ≤ 2 := by
    rw [← mass_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
    apply le_trans _ small
    apply card_le_card
    intro x hx
    have H : twins A x v := (mem_filter.mp hx).2
    exact sub x (by rw [mass_eq H]; exact pos)
  have l : (univ : Finset (Fin n)) ⊆ {u,w} := by
    intro x _
    exact sub x (by have := gap x; omega)
  have q := (card_le_card l).trans small
  rw [card_univ,Fintype.card_fin] at q
  omega

lemma clones (hn : 9 ≤ n) (hd : HaveSameDeck A B) (v) (pos : 0 < mass A v)
    (gap : ∀ y, mass A v ≠ mass A y + 1) : Isomorphic A B := by
  have W := many hn pos gap
  obtain ⟨f,hf⟩ := hd
  have eq (x) := after_eq (hf x)
  have revEq (y) : after B y = after A (f.symm y) := by simpa using (eq (f.symm y)).symm
  have pa : 0 < score A := (pos_sum _).mpr ⟨v,pos⟩
  have pb : 0 < score B := positive (by omega) fun y => by rw [revEq]; exact survives W _
  have E : score A = score B := by
    exact le_antisymm (le_of_not_gt fun h => compareScores f.symm revEq pb h (.inr W))
      (le_of_not_gt fun h => compareScores f eq pa h (.inl W))
  have masses (x) : mass A x = mass B (f x) := by
    have a := score_le (A:=A) x
    have b := score_le (A:=B) (f x)
    have ee := eq x
    by_cases h : 0 < mass A x
    · have h' := dropEq h
      have g : 0 < mass B (f x) := by omega
      have := dropEq g
      omega
    by_cases g : 0 < mass B (f x)
    · have := dropEq g; omega
    omega
  obtain ⟨e,ev,iso,_⟩ := liftCard v (f v) (hf v)
  obtain ⟨x,vx,tx⟩ := (hasTwin _).mp pos
  have twin : twins B (f v) (e x) := by
    by_contra h
    have a := left_drop vx.symm pos
    have b := left_drop (show e x ≠ f v from ev ▸ e.injective.ne vx.symm)
      (show 0 < mass B (f v) by rw [← masses]; exact pos)
    rw [cardIso e ev iso,← mass_eq tx] at a
    simp [ind,h] at b
    simp [ind,vx,tx] at a
    obtain ⟨u,hu⟩ := f.surjective (e x)
    have g := gap u
    rw [masses u,hu] at g
    omega
  rw [← ev] at twin
  refine ⟨e,fun y z => ?_⟩
  by_cases yv : y = v
  · subst y
    by_cases zv : z = v
    · subst z
      exact (tx v).1.trans ((tx x).2.trans ((iso x x vx.symm vx.symm).trans
        ((twin (e x)).2.symm.trans (twin (e v)).1.symm)))
    exact (tx z).1.trans ((iso x z vx.symm zv).trans (twin (e z)).1.symm)
  by_cases zv : z = v
  · subst z
    exact (tx y).2.trans ((iso y x yv vx.symm).trans (twin (e y)).2.symm)
  exact iso y z yv zv

end
end JointDeck
open JointDeck

theorem OMA.solution : OMA.R_mo_105613_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hn A B ha hb g hd
  rcases g with h | h
  · apply joint hn ha hb hd
    simpa only [supp,← card_deg,rev] using h
  · obtain ⟨v,p,gap⟩ := h
    simp only [mass_card] at p
    apply clones hn hd v (by omega)
    intro y
    have e := gap y
    simp only [mass_card] at e
    omega

