import OMAReductions.R_g_condorcet_dimension_4_or_5_R2
import Mathlib

/-!
# Four choices with disjoint head-to-head ties

Suppose a positive number of voters each rank all candidates in strict order.
Let C be a nonempty set of at most 36 candidates. Suppose each member of C
beats every candidate outside C by a strict majority and ties with at most
one other member of C. Then there is a set S of at most four candidates such
that for each candidate outside S, fewer than half the voters rank that
candidate ahead of every member of S.

## Scope

This proves H1. It proves neither H2 nor the conjecture for all elections.

## Credit

Esther Szekeres and G. Szekeres, On a Problem of Schütte and Erdös (1965),
proved a general lower bound that gives at least 47 vertices for a
tournament of order at least four in which every four vertices have a
common predecessor.
K. B. Reid, A. A. McRae, S. M. Hedetniemi and S. T. Hedetniemi,
Domination and irredundance in tournaments (2004), Proposition 14,
used common predecessors and indegrees to show that a tournament of
domination number at least five has at least 47 vertices.
The proof below adapts that counting argument to disjoint ties.
No priority is claimed.

## Outline

Within C, draw an arrow from x to y if at least half the voters rank x ahead of y.
If the conclusion fails, every subset of C of size at most four has a common predecessor in C.
Uniqueness of tie partners forces at least four common predecessors for each triple in C.
Counting arrows gives at least eight for each pair and at least eighteen for each singleton.
At size 36, each member must have a tie partner and exactly eighteen predecessors in C.
Counting ties across the boundaries of these predecessor sets in two ways gives a contradiction.
-/

namespace OMA.CondorcetMatching

open Finset OMA.S_g_condorcet_dimension_4_or_5
open scoped Classical

variable {m : ℕ}

def beats {n : ℕ} (P : Fin n → (Fin m ≃ Fin m)) (a b : Fin m) : Prop :=
  n ≤ 2 * (univ.filter fun v => P v a < P v b).card

def paired (R : Fin m → Fin m → Prop) (x y : Fin m) : Prop :=
  R x y ∧ R y x

def matching (R : Fin m → Fin m → Prop) (C : Finset (Fin m)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, paired R x y → paired R x z → y = z

noncomputable def ends (R : Fin m → Fin m → Prop) (C : Finset (Fin m)) :=
  C.filter fun x => ∃ y ∈ C, paired R x y

noncomputable def incoming (R : Fin m → Fin m → Prop)
    (C : Finset (Fin m)) (x : Fin m) := C.filter fun y => R y x

structure Game (m : ℕ) where
  C : Finset (Fin m)
  R : Fin m → Fin m → Prop
  irr : ∀ x, ¬ R x x
  total : ∀ x y, x ≠ y → R x y ∨ R y x
  one : matching R C
  bad : ∀ S ⊆ C, S.card ≤ 4 → ∃ x ∈ C, ∀ y ∈ S, R x y

namespace Game
variable (G : Game m) {S H : Finset (Fin m)} {x y : Fin m}

noncomputable def F (S : Finset (Fin m)) :=
  G.C.filter fun x => ∀ y ∈ S, G.R x y

theorem mem {S : Finset (Fin m)} {x : Fin m} :
    x ∈ G.F S ↔ x ∈ G.C ∧ ∀ y ∈ S, G.R x y := mem_filter

theorem sub (S : Finset (Fin m)) : G.F S ⊆ G.C := filter_subset _ _

theorem nonempty (hs : S ⊆ G.C) (hn : S.card ≤ 4) : (G.F S).Nonempty := by
  obtain ⟨x,hx,h⟩ := G.bad S hs hn
  exact ⟨x,G.mem.mpr ⟨hx,h⟩⟩

theorem ext_eq (S : Finset (Fin m)) (x : Fin m) :
    G.F (insert x S) = incoming G.R (G.F S) x := by
  ext y
  simp only [incoming, mem_filter, mem, forall_mem_insert]
  tauto

theorem next (hs : S ⊆ G.C) (hn : S.card ≤ 3) (hx : x ∈ G.C) :
    ∃ y ∈ G.F S, G.R y x := by
  have hh := card_insert_le x S
  have h := G.nonempty (insert_subset hx hs) (by omega)
  rw [G.ext_eq] at h
  obtain ⟨y,hy⟩ := h
  exact ⟨y,mem_filter.mp hy⟩

theorem two (hs : S ⊆ G.C) (hn : S.card ≤ 3) : 2 ≤ (G.F S).card := by
  obtain ⟨x,hx⟩ := G.nonempty hs (by omega)
  obtain ⟨y,hy,h⟩ := G.next hs hn (G.sub _ hx)
  exact one_lt_card.mpr ⟨y,hy,x,hx,fun he => G.irr x (he ▸ h)⟩

theorem mate (hs : S ⊆ G.C) (hn : S.card ≤ 3) (hx : x ∈ G.F (G.F S)) :
    ∃ y ∈ G.F S, paired G.R x y := by
  obtain ⟨y,hy,h⟩ := G.next hs hn (G.sub _ hx)
  exact ⟨y,hy,(G.mem.mp hx).2 y hy,h⟩

theorem outside (hs : S ⊆ G.C) (hn : S.card ≤ 3) (hx : x ∈ G.F (G.F S)) :
    x ∉ S := by
  intro ha
  obtain ⟨y,hy,z,hz,hne⟩ := one_lt_card.mp (G.two hs hn)
  have h (a) (h₁ : a ∈ G.F S) : paired G.R x a :=
    ⟨(G.mem.mp hx).2 a h₁,(G.mem.mp h₁).2 x ha⟩
  exact hne (G.one x (hs ha) y (G.sub _ hy) z (G.sub _ hz) (h y hy) (h z hz))

theorem four (hs : S ⊆ G.C) (hn : S.card ≤ 3) : 4 ≤ (G.F S).card := by
  by_contra! hh
  have h3 : (G.F S).card ≤ 3 := by omega
  have f := G.sub S
  have inj : (G.F (G.F S)).card ≤ (G.F S).card := by
    have help : ∀ a ∈ G.F (G.F S), ∃ b ∈ G.F S, paired G.R a b :=
      fun _ ha => G.mate hs hn ha
    choose! p hp hpair using help
    apply card_le_card_of_injOn p hp
    intro a ha b hb eq
    have h := hpair b hb
    rw [← eq] at h
    exact G.one _ (f (hp a ha)) _ (G.sub _ ha) _ (G.sub _ hb)
      ⟨(hpair a ha).2,(hpair a ha).1⟩ ⟨h.2,h.1⟩
  obtain ⟨z,hz⟩ := G.nonempty (G.sub (G.F S)) (by omega)
  obtain ⟨w,hw,hwz⟩ := G.mate f h3 hz
  obtain ⟨b,hb,hwb⟩ := G.mate hs hn hw
  have eq := G.one w (G.sub _ hw) z (G.sub _ hz) b (f hb) ⟨hwz.2,hwz.1⟩ hwb
  exact G.outside f h3 hz (eq.symm ▸ hb)

theorem ends_mem {x : Fin m} : x ∈ ends G.R H ↔ x ∈ H ∧ ∃ y ∈ H, paired G.R x y :=
  mem_filter

theorem row (hs : H ⊆ G.C) (hx : x ∈ H) :
    (incoming G.R H x).card + (H.filter fun y => G.R x y).card + 1 =
      H.card + if x ∈ ends G.R H then 1 else 0 := by
  let I := incoming G.R H x
  let O := H.filter fun y => G.R x y
  have hu : I ∪ O = H.erase x := by
    ext y
    simp only [I,O,incoming,mem_union,mem_filter,mem_erase]
    by_cases h : y = x
    · subst y
      simp [G.irr]
    · have h' := G.total y x h
      tauto
  have hi : (I ∩ O).card = if x ∈ ends G.R H then 1 else 0 := by
    by_cases he : x ∈ ends G.R H
    · obtain ⟨_,y,hy,hxy⟩ := G.ends_mem.mp he
      rw [if_pos he]
      apply card_eq_one.mpr
      use y
      ext z
      simp only [I,O,incoming,mem_inter,mem_filter,mem_singleton]
      constructor
      · rintro ⟨⟨hz,hzx⟩,_,hxz⟩
        exact G.one _ (hs hx) _ (hs hz) _ (hs hy) ⟨hxz,hzx⟩ hxy
      · rintro rfl
        exact ⟨⟨hy,hxy.2⟩,hy,hxy.1⟩
    · rw [if_neg he,card_eq_zero]
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      obtain ⟨h₁,h₂⟩ := mem_inter.mp hy
      exact he (G.ends_mem.mpr ⟨hx,y,(mem_filter.mp h₁).1,(mem_filter.mp h₂).2,
        (mem_filter.mp h₁).2⟩)
  have hc := card_union_add_card_inter I O
  rw [hu,hi] at hc
  change I.card + O.card + 1 = _
  have := card_erase_add_one hx
  omega

theorem bool_count (H : Finset (Fin m)) (p : Fin m → Prop) [DecidablePred p] :
    (H.filter p).card = ∑ x ∈ H, if p x then 1 else 0 := by
  simp [sum_boole]

theorem count (hs : H ⊆ G.C) :
    2 * (∑ x ∈ H, (incoming G.R H x).card) + H.card =
      H.card * H.card + (ends G.R H).card := by
  have swap : (∑ x ∈ H, (H.filter fun y => G.R x y).card) =
      ∑ x ∈ H, (incoming G.R H x).card := by
    simp only [incoming, bool_count]
    exact sum_comm
  have e : (H.filter fun x => x ∈ ends G.R H) = ends G.R H := by
    ext x
    simp [ends]
  have h := sum_congr (s₁ := H) (s₂ := H) rfl (fun x hx => G.row hs hx)
  simp only [sum_add_distrib,swap,sum_const,nsmul_eq_mul,Nat.cast_id,mul_one,← bool_count,e] at h
  omega

theorem children (hs : S ⊆ G.C) (hn : S.card ≤ 2) (hx : x ∈ G.F S) :
    4 ≤ (incoming G.R (G.F S) x).card := by
  rw [← G.ext_eq]
  have := card_insert_le x S
  exact G.four (insert_subset (G.sub S hx) hs) (by omega)

theorem gap (hs : H ⊆ G.C) {k : ℕ}
    (h : ∀ x ∈ H, k ≤ (incoming G.R H x).card) :
    (2*k+1)*H.card ≤ H.card*H.card + (ends G.R H).card := by
  have hsum := sum_le_sum h
  rw [sum_const,nsmul_eq_mul,Nat.cast_id] at hsum
  rw [← G.count hs]
  nlinarith

theorem twice (hs : H ⊆ G.C) (hp : H.Nonempty) {k : ℕ}
    (h : ∀ x ∈ H, k ≤ (incoming G.R H x).card) :
    2*k ≤ H.card ∧ (H.card = 2*k → ends G.R H = H) := by
  have b := G.gap hs h
  have e : ends G.R H ⊆ H := filter_subset _ _
  have he := card_le_card e
  constructor
  · by_contra! hh
    have := Nat.mul_lt_mul_of_pos_right hh (card_pos.mpr hp)
    nlinarith
  · intro hh
    apply eq_of_subset_of_card_le e
    nlinarith

theorem eight (hs : S ⊆ G.C) (hn : S.card ≤ 2) :
    8 ≤ (G.F S).card ∧ ((G.F S).card = 8 → ends G.R (G.F S) = G.F S) :=
  G.twice (G.sub _) (G.nonempty hs (by omega)) (fun _ hx => G.children hs hn hx)

noncomputable def cross (H : Finset (Fin m)) :=
  (G.C \ H).filter fun a => ∃ b ∈ H, paired G.R a b

theorem budget (hs : H ⊆ G.C) :
    (G.cross H).card + (ends G.R H).card ≤ H.card := by
  let K := G.cross H
  have help (a) (ha : a ∈ K) : ∃ b ∈ H, paired G.R a b := (mem_filter.mp ha).2
  choose! p hp hm using help
  have pos (a) (ha : a ∈ K) : a ∈ G.C ∧ a ∉ H :=
    mem_sdiff.mp (mem_filter.mp ha).1
  have hi : K.card ≤ (H \ ends G.R H).card := by
    apply card_le_card_of_injOn p
    · intro a ha
      refine mem_sdiff.mpr ⟨hp a ha, ?_⟩
      intro he
      obtain ⟨_,b,hb,hb'⟩ := G.ends_mem.mp he
      have eq := G.one _ (hs (hp a ha)) a (pos _ ha).1 b (hs hb)
        ⟨(hm a ha).2,(hm a ha).1⟩ hb'
      exact (pos _ ha).2 (eq.symm ▸ hb)
    · intro a ha b hb he
      have h := hm b hb
      rw [← he] at h
      exact G.one _ (hs (hp a ha)) _ (pos _ ha).1 _ (pos _ hb).1
        ⟨(hm a ha).2,(hm a ha).1⟩ ⟨h.2,h.1⟩
  have sub : ends G.R H ⊆ H := filter_subset _ _
  have le := card_le_card sub
  rw [card_sdiff_of_subset sub] at hi
  change K.card + (ends G.R H).card ≤ H.card
  omega

theorem eight_child (hs : S ⊆ G.C) (hn : S.card ≤ 1) (hx : x ∈ G.F S) :
    8 ≤ (incoming G.R (G.F S) x).card ∧
    ((incoming G.R (G.F S) x).card = 8 →
      ends G.R (incoming G.R (G.F S) x) = incoming G.R (G.F S) x) := by
  rw [← G.ext_eq]
  have := card_insert_le x S
  exact G.eight (insert_subset (G.sub _ hx) hs) (by omega)

theorem lone (hs : S ⊆ G.C) (hn : S.card ≤ 1) (hx : x ∈ G.F S)
    (he : (incoming G.R (G.F S) x).card = 8) : x ∉ ends G.R (G.F S) := by
  intro h
  obtain ⟨_,y,hy,hxy⟩ := G.ends_mem.mp h
  have hy' : y ∈ ends G.R (incoming G.R (G.F S) x) := by
    rw [(G.eight_child hs hn hx).2 he]
    exact mem_filter.mpr ⟨hy,hxy.2⟩
  obtain ⟨_,z,hz,hyz⟩ := G.ends_mem.mp hy'
  obtain ⟨hz',hzx⟩ := mem_filter.mp hz
  have eq := G.one y (G.sub _ hy) z (G.sub _ hz') x (G.sub _ hx) hyz ⟨hxy.2,hxy.1⟩
  exact G.irr x (eq ▸ hzx)

theorem average (hs : S ⊆ G.C) (hn : S.card ≤ 1)
    (J : Finset (Fin m)) (hj : J ⊆ G.F S) :
    9 * J.card ≤ (∑ x ∈ J, (incoming G.R (G.F S) x).card) + 1 := by
  let H := G.F S
  let E := J.filter fun x => (incoming G.R H x).card = 8
  have sep (i j) (hi : i ∈ E) (hj0 : j ∈ E) : ¬ G.R i j := by
    intro h
    obtain ⟨hi',ei⟩ := mem_filter.mp hi
    obtain ⟨hj',ej⟩ := mem_filter.mp hj0
    have mem₁ : i ∈ ends G.R (incoming G.R H j) := by
      rw [(G.eight_child hs hn (hj hj')).2 ej]
      exact mem_filter.mpr ⟨hj hi',h⟩
    obtain ⟨_,z,hz,hiz⟩ := G.ends_mem.mp mem₁
    exact G.lone hs hn (hj hi') ei (G.ends_mem.mpr ⟨hj hi',z,(mem_filter.mp hz).1,hiz⟩)
  have e : E.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    by_contra he
    exact (G.total i j he).elim (sep i j hi hj) (sep j i hj hi)
  have lo : 9 * J.card ≤ (∑ x ∈ J, (incoming G.R H x).card) + E.card := by
    have h (x) (hx : x ∈ J) :
        9 ≤ (incoming G.R H x).card + if (incoming G.R H x).card = 8 then 1 else 0 := by
      have hb : 8 ≤ (incoming G.R H x).card := (G.eight_child hs hn (hj hx)).1
      split <;> omega
    have z := sum_le_sum h
    rw [sum_const,nsmul_eq_mul,Nat.cast_id,mul_comm,sum_add_distrib,← bool_count] at z
    exact z
  exact le_trans lo (Nat.add_le_add_left e _)

theorem eighteen (hs : S ⊆ G.C) (hn : S.card ≤ 1) : 18 ≤ (G.F S).card := by
  let H := G.F S
  have h₀ := (G.eight hs (by omega)).1
  have lo := G.average hs hn H (Subset.refl _)
  change 9 * H.card ≤ (∑ x ∈ H, (incoming G.R H x).card) + 1 at lo
  have cc := G.count (H := H) (G.sub _)
  have et : (ends G.R H).card ≤ H.card := card_filter_le _ _
  have h8 : 8 ≤ H.card := h₀
  change 18 ≤ H.card
  by_contra! h
  have le := Nat.mul_le_mul_right H.card (show H.card ≤ 17 by omega)
  omega

theorem lower (x : Fin m) (hx : x ∈ G.C) :
    18 ≤ (incoming G.R G.C x).card := by
  have eq : incoming G.R G.C x = G.F {x} := by
    ext y
    simp [incoming,mem]
  rw [eq]
  exact G.eighteen (singleton_subset_iff.mpr hx) (by simp)

theorem exclude36 (size : G.C.card = 36)
    (perfect : ends G.R G.C = G.C)
    (lo : ∀ x ∈ G.C, 18 ≤ (incoming G.R G.C x).card) : False := by
  have cc := G.count (H := G.C) (Subset.refl _)
  rw [perfect,size] at cc
  have sizeH (x) (hx : x ∈ G.C) : (G.F {x}).card = 18 := by
    have h := sum_le_sum (s := G.C.erase x) (fun z hz => lo z (mem_erase.mp hz).2)
    rw [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    have es := card_erase_add_one hx
    have sum := sum_erase_add _ (fun z => (incoming G.R G.C z).card) hx
    have eq : G.F {x} = incoming G.R G.C x := by
      ext y
      simp [incoming,mem]
    rw [eq]
    have := lo x hx
    omega
  have bound (x) (hx : x ∈ G.C) :
      (G.cross (G.F {x})).card ≤ 2 ∧
      ∀ y ∈ G.F {x}, 7 ≤ ((G.F {x}).filter fun z => G.R y z).card := by
    have hs : ({x} : Finset (Fin m)) ⊆ G.C := singleton_subset_iff.mpr hx
    have avg := G.average hs (by simp)
    let H := G.F {x}
    have eq : H.card = 18 := sizeH x hx
    have hc := G.count (H := H) (G.sub _)
    have hh := G.budget (H := H) (G.sub _)
    have ha := avg H (Subset.refl _)
    change 9 * H.card ≤ (∑ z ∈ H, (incoming G.R H z).card) + 1 at ha
    constructor
    · change (G.cross H).card ≤ 2
      rw [eq] at hc ha hh
      omega
    intro y hy
    have hyH : y ∈ H := hy
    have h := avg (H.erase y) (erase_subset _ _)
    change 9 * (H.erase y).card ≤ (∑ z ∈ H.erase y, (incoming G.R H z).card) + 1 at h
    have sum := sum_erase_add _ (fun z => (incoming G.R H z).card) hyH
    have er := card_erase_add_one hyH
    have hr := G.row (H := H) (G.sub _) hyH
    change 7 ≤ (H.filter fun z => G.R y z).card
    rw [eq] at hc
    omega
  have row_min (x) (hx : x ∈ G.C) :
      7 ≤ (G.C.filter fun z => x ∈ G.cross (G.F {z})).card := by
    have h : x ∈ ends G.R G.C := by rw [perfect]; exact hx
    obtain ⟨_,y,hy,hxy⟩ := G.ends_mem.mp h
    have hy' : y ∈ G.F {x} := by simp [mem,hy,hxy.2]
    apply le_trans ((bound x hx).2 y hy')
    apply card_le_card
    intro z hz
    obtain ⟨hz',hyz⟩ := mem_filter.mp hz
    have hzc := G.sub _ hz'
    have no : x ∉ G.F {z} := by
      intro h'
      have hxz := (G.mem.mp h').2 z (mem_singleton_self _)
      have hzx := (G.mem.mp hz').2 x (mem_singleton_self _)
      have ey := G.one x hx y hy z hzc hxy ⟨hxz,hzx⟩
      exact G.irr z (ey ▸ hyz)
    have hyz' : y ∈ G.F {z} := by simp [mem,hy,hyz]
    exact mem_filter.mpr ⟨hzc,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx,no⟩,y,hyz',hxy⟩⟩
  have col_max (z) (hz : z ∈ G.C) :
      (G.C.filter fun x => x ∈ G.cross (G.F {z})).card ≤ 2 :=
    (card_le_card (fun _ h => (mem_filter.mp h).2)).trans (bound z hz).1
  have swap : (∑ x ∈ G.C, (G.C.filter fun z => x ∈ G.cross (G.F {z})).card) =
      ∑ z ∈ G.C, (G.C.filter fun x => x ∈ G.cross (G.F {z})).card := by
    simp only [bool_count]
    exact sum_comm
  have a := sum_le_sum row_min
  have b := sum_le_sum col_max
  rw [swap,sum_const,nsmul_eq_mul,Nat.cast_id,size] at a
  rw [sum_const,nsmul_eq_mul,Nat.cast_id,size] at b
  omega

end Game

theorem partition_votes {n : ℕ} (P : Fin n → (Fin m ≃ Fin m)) (x y : Fin m) (h : x ≠ y) :
    (univ.filter fun v => P v x < P v y).card +
      (univ.filter fun v => P v y < P v x).card = n := by
  have e : (univ.filter fun v => ¬ P v x < P v y) =
      (univ.filter fun v => P v y < P v x) := by
    ext v
    have ne := (P v).injective.ne h
    simp only [mem_filter,mem_univ,true_and]
    exact ⟨fun hlt => lt_of_le_of_ne (le_of_not_gt hlt) ne.symm,fun hlt => not_lt.mpr hlt.le⟩
  have c := card_filter_add_card_filter_not (s := univ) (fun v => P v x < P v y)
  rw [e,card_univ,Fintype.card_fin] at c
  exact c

theorem proved : OMA.R_g_condorcet_dimension_4_or_5_R2.H1 := by
  intro n m P hn h
  obtain ⟨C,hC,hsize,hout,htie⟩ := h
  by_contra fail
  have bad (S : Finset (Fin m)) (hs : S ⊆ C) (hh : S.card ≤ 4) :
      ∃ x ∈ C, ∀ y ∈ S, beats P x y := by
    by_cases hS : S = ∅
    · obtain ⟨x,hx⟩ := hC
      exact ⟨x,hx,by simp [hS]⟩
    have hw : ¬ winning P S := fun w => fail ⟨S,hh,w⟩
    unfold winning at hw
    push Not at hw
    obtain ⟨x,_,hc⟩ := hw
    have all (y) (hy : y ∈ S) : beats P x y := by
      apply le_trans hc
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro v hv
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2 y hy⟩
    obtain ⟨y,hy⟩ := nonempty_iff_ne_empty.mpr hS
    exact ⟨x,Classical.byContradiction fun ho => (not_le.mpr (hout y (hs hy) x ho)) (all y hy),all⟩
  have irr (x) : ¬ beats P x x := by simp [beats,hn.ne']
  have total (x y : Fin m) (h : x ≠ y) : beats P x y ∨ beats P y x := by
    have := partition_votes P x y h
    unfold beats
    omega
  have tied (x y : Fin m) (h : paired (beats P) x y) :
      2 * (univ.filter fun v => P v x < P v y).card = n := by
    have := partition_votes P x y (fun e => irr y (e ▸ h.1))
    obtain ⟨h₁,h₂⟩ := h
    unfold beats at h₁ h₂
    omega
  have hmatch : matching (beats P) C := by
    intro x hx y hy z hz hxy hxz
    exact htie x hx y hy z hz (tied x y hxy) (tied x z hxz)
  let G : Game m := ⟨C,beats P,irr,total,hmatch,bad⟩
  obtain ⟨lb,eq⟩ := G.twice (H := C) (Subset.refl C) hC (k := 18) G.lower
  have he : C.card = 36 := le_antisymm hsize lb
  exact G.exclude36 he (eq he) G.lower

end OMA.CondorcetMatching

theorem OMA.solution : OMA.R_g_condorcet_dimension_4_or_5_R2.H1 := OMA.CondorcetMatching.proved
