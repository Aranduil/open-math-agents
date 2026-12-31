import OMAStatements.S_mo_373829
import Mathlib

/-
SPDX-License-Identifier: Apache-2.0
Formal statement by @AkiRA-COM-FP (upstream commit aa5f8e834d7f1d00626e7e8e76a0d62c620f7a2a).
Proof from @bufoproover (PR #201393, commit 5506b5607e98fd48f5206d10fb100523f7261e74).
Source: https://github.com/bufoproover/open-math-agents/blob/5506b5607e98fd48f5206d10fb100523f7261e74/proofs/mo-373829.lean
Changes: one induction over the anchors, with a uniform count and a universe-polymorphic poset.
-/
namespace RigidCounter

abbrev V := Fin 21

def anchor : Fin 3 → V := ![18, 19, 20]
def near : Fin 3 → V := ![14, 16, 4]
def w (i : V) : ℕ := if i = 18 then 360 else if i = 19 then 120 else if i = 20 then 40 else 1

universe u
structure Point : Type u where
  fst : V
  snd : Fin (w fst)
  deriving DecidableEq


instance : Finite Point.{u} := Finite.of_injective (fun x : Point.{u} => (⟨x.1,x.2⟩ : Σ i : V, Fin (w i))) (by
  rintro ⟨i,a⟩ ⟨j,b⟩ h
  cases h; rfl)

def base (i : V) : Point.{u} := ⟨i, ⟨0, by unfold w; split_ifs <;> decide⟩⟩

@[simp] lemma base_idx (i : V) : (base i).1 = i := rfl

def edge (i j : V) : Prop := (i.val, j.val) ∈
  ([(0,1),(2,1),(2,3),(4,3),(4,5),(6,5),(6,7),(8,7),(8,9),(10,9),(10,11),(0,11),
    (0,12),(6,13),(14,12),(15,13),(14,18),(15,18),(2,16),(8,17),(19,16),(19,17),(4,20),(10,20)] : List (ℕ × ℕ))

instance (i j : V) : Decidable (edge i j) := by unfold edge; infer_instance

def low (i : V) : Prop := i.val ∈ ([0,2,4,6,8,10,14,15,19] : List ℕ)

instance (i : V) : Decidable (low i) := by unfold low; infer_instance

lemma roles : ∀ i j : V, edge i j → low i ∧ ¬ low j := by decide

instance : PartialOrder Point.{u} where
  le x y := x = y ∨ edge x.1 y.1
  le_refl x := Or.inl rfl
  le_trans x y z h h' := by
    rcases h with rfl | h
    · exact h'
    rcases h' with rfl | h'
    · exact Or.inr h
    exact ((roles _ _ h).2 (roles _ _ h').1).elim
  le_antisymm x y h h' := by
    rcases h with h | h
    · exact h
    rcases h' with h' | h'
    · exact h'.symm
    exact ((roles _ _ h).2 (roles _ _ h').1).elim

lemma leP (x y : Point.{u}) : x ≤ y ↔ x = y ∨ edge x.1 y.1 := Iff.rfl

def step (i j : V) : Prop := i = j ∨ edge i j ∨ edge j i

instance (i j : V) : Decidable (step i j) := by unfold step; infer_instance

lemma step_symm : ∀ {i j : V}, step i j → step j i := by decide

lemma map_le_step (f : Point.{u} →o Point.{u}) {x y : Point.{u}} (h : x ≤ y) : step (f x).1 (f y).1 :=
  ((leP _ _).mp (f.monotone h)).imp (congrArg Point.fst) Or.inl

lemma map_step (f : Point.{u} →o Point.{u}) {x y : Point.{u}} (h : step x.1 y.1) (hne : x.1 ≠ y.1) :
    step (f x).1 (f y).1 := by
  rcases h with h | h | h
  · exact (hne h).elim
  · exact map_le_step f (Or.inr h)
  · exact step_symm (map_le_step f (Or.inr h))

def dist (k : Fin 3) (i : V) : ℕ :=
  (![![3,4,5,6,5,4,3,4,5,6,5,4,2,2,1,1,6,6,0,7,6],
     ![4,3,2,3,4,5,4,3,2,3,4,5,5,5,6,6,1,1,7,0,5],
     ![3,4,3,2,1,2,3,4,3,2,1,2,4,4,5,5,4,4,6,5,0]] : Fin 3 → V → ℕ) k i

set_option maxHeartbeats 3000000 in
lemma lip : ∀ (k : Fin 3) (i j : V), step i j → dist k i ≤ dist k j + 1 := by decide

set_option maxHeartbeats 3000000 in
lemma prev : ∀ (k : Fin 3) (i : V), i ≠ anchor k →
    ∃ j : V, step i j ∧ j ≠ i ∧ dist k j + 1 = dist k i := by decide

lemma dist_zero : ∀ k : Fin 3, dist k (anchor k) = 0 := by decide

def flipV : V → V := ![6,7,8,9,10,11,0,1,2,3,4,5,13,12,15,14,17,16,18,19,20]

set_option maxHeartbeats 3000000 in
lemma dom : ∀ i j : V, (∀ k : Fin 3, dist k j ≤ dist k i) → j = i ∨ j = flipV i := by decide

lemma shortSlot : ∀ i : V, i.val < 18 → w i = 1 := by decide

lemma small_eq {x y : Point.{u}} (hx : x.1.val < 18) (h : x.1 = y.1) : x = y := by
  obtain ⟨i,a⟩ := x
  obtain ⟨j,b⟩ := y
  dsimp at hx h
  subst j
  have := shortSlot i hx
  congr 1
  exact Fin.ext (by omega)

lemma dist_map (f : Point.{u} →o Point.{u}) (k : Fin 3) {a : Point.{u}} (ha : a.1 = anchor k)
    (hfa : (f a).1 = anchor k) (x : Point.{u}) (hx : x.1 ≠ anchor k) :
    dist k (f x).1 ≤ dist k x.1 := by
  suffices goal : ∀ n (y : Point.{u}), dist k y.1 = n → (y = a ∨ y.1 ≠ anchor k) →
      dist k (f y).1 ≤ n by
    exact goal _ x rfl (Or.inr hx)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro y hy he
    rcases he with rfl | he
    · rw [hfa, dist_zero]
      exact Nat.zero_le _
    obtain ⟨j, hj, hjne, hd⟩ := prev k y.1 he
    have hex : ∃ z : Point.{u}, z.1 = j ∧ (z = a ∨ z.1 ≠ anchor k) := by
      by_cases hja : j = anchor k
      · exact ⟨a, ha.trans hja.symm, Or.inl rfl⟩
      · exact ⟨base j, rfl, Or.inr hja⟩
    obtain ⟨z, hz, hz'⟩ := hex
    have hs : step (f y).1 (f z).1 := map_step f (hz ▸ hj) (by rw [hz]; exact Ne.symm hjne)
    have hb := lip k _ _ hs
    have hc := ih (dist k z.1) (by rw [hz]; omega) z rfl hz'
    rw [hz] at hc
    omega

lemma near_ok : ∀ k : Fin 3, step (anchor k) (near k) ∧ anchor k ≠ near k := by decide

lemma same_dist (f : Point.{u} →o Point.{u}) (k : Fin 3) {a x : Point.{u}} (ha : a.1 = anchor k)
    (hfa : (f a).1 = anchor k) (hx : x.1 = anchor k) : dist k (f x).1 ≤ 2 := by
  have hn := near_ok k
  have h₁ : step (f x).1 (f (base (near k))).1 :=
    map_step f (by simpa only [hx, base_idx] using hn.1) (by simpa only [hx, base_idx] using hn.2)
  have h₂ : step (f a).1 (f (base (near k))).1 :=
    map_step f (by simpa only [ha, base_idx] using hn.1) (by simpa only [ha, base_idx] using hn.2)
  have h₃ := lip k _ _ h₁
  have h₄ := lip k _ _ (step_symm h₂)
  rw [hfa, dist_zero] at h₄
  omega

def Rigid (f : Point.{u} →o Point.{u}) : Prop := ∀ e : Point.{u} ≃o Point.{u},
  Function.Commute (f : Point.{u} → Point.{u}) (e : Point.{u} → Point.{u}) → e = OrderIso.refl Point.{u}

lemma swapFix {B : Type*} {x y : Point.{u}} (g : Point.{u} → B) (h : g x = g y) (z : Point.{u}) :
    g (Equiv.swap x y z) = g z := by
  rw [Equiv.swap_apply_def]
  split_ifs <;> subst_vars <;> simp_all

lemma unhit_inj (f : Point.{u} →o Point.{u}) (hr : Rigid f) {x y : Point.{u}} (hxy : x.1 = y.1)
    (hx : x ∉ Set.range f) (hy : y ∉ Set.range f) (hf : f x = f y) : x = y := by
  classical
  by_contra hn
  let s := Equiv.swap x y
  let e : Point.{u} ≃o Point.{u} := ⟨s, by intro a b; simp [leP, show ∀ z, (s z).1 = z.1 from swapFix Point.fst hxy]⟩
  have hc : Function.Commute (f : Point.{u} → Point.{u}) (e : Point.{u} → Point.{u}) := by
    intro z
    change f (s z) = s (f z)
    rw [swapFix f hf, Equiv.swap_apply_of_ne_of_ne (fun h => hx ⟨z,h⟩) (fun h => hy ⟨z,h⟩)]
  have he := congrArg (fun g : Point.{u} ≃o Point.{u} => g x) (hr e hc)
  exact hn (by simpa [e,s] using he.symm)

open Finset
def block (i : V) : Finset Point.{u} :=
  Finset.univ.map ⟨fun a : Fin (w i) => ⟨i, a⟩, by intro a b h; cases h; rfl⟩

@[simp] lemma mem_block {i : V} {x : Point.{u}} : x ∈ block i ↔ x.1 = i := by
  cases x with
  | mk j a =>
    constructor
    · intro h
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp h
      exact (congrArg Point.fst hb).symm
    · intro h
      change j = i at h
      subst j
      exact Finset.mem_map.mpr ⟨a, Finset.mem_univ _, rfl⟩

@[simp] lemma card_block (i : V) : (block i).card = w i := by simp [block]

def cut (k : Fin 3) : Finset V := Finset.univ.filter (fun i : V => i.val < 18 ∨ 18 + k.val < i.val)

def region (k : Fin 3) : Finset Point.{u} := (cut k).biUnion block

@[simp] lemma mem_region {k : Fin 3} {x : Point.{u}} : x ∈ region k ↔ x.1 ∈ cut k := by
  simp [region, Finset.mem_biUnion, eq_comm]

def Touch (f : Point.{u} →o Point.{u}) (k : Fin 3) : Prop := ∃ a : Point.{u}, a.1 = anchor k ∧ (f a).1 = anchor k

lemma cut_cases : ∀ (k : Fin 3) (i : V), i ∈ cut k ∨ i = anchor k ∨ ∃ l : Fin 3, l < k ∧ i = anchor l := by decide

lemma far : ∀ k l : Fin 3, k ≠ l → 2 < dist k (anchor l) := by decide

lemma pre_region (f : Point.{u} →o Point.{u}) (k : Fin 3) (hprev : ∀ l, l < k → Touch f l)
    (hno : ¬ Touch f k) (x : Point.{u}) (hfx : f x ∈ block (anchor k)) : x ∈ region k := by
  have hf := mem_block.mp hfx
  rcases cut_cases k x.1 with hc | he | ⟨l, hl, hx⟩
  · exact mem_region.mpr hc
  · exact (hno ⟨x, he, hf⟩).elim
  · obtain ⟨a, ha, hfa⟩ := hprev l hl
    have hm := same_dist f l ha hfa hx
    rw [hf] at hm
    exact ((not_lt_of_ge hm) (far l k (ne_of_lt hl))).elim

-- Previous anchors rule out a move into a block of the same polarity.
-- A move to the opposite polarity collapses the edge to the nearest vertex.
set_option maxHeartbeats 3000000 in
lemma direction : ∀ k l : Fin 3, l < k →
    (∀ j, j < k → dist j (anchor l) ≤ dist j (anchor k)) →
      (edge (anchor k) (near k) ∧ ∀ i, ¬ edge (anchor l) i) ∨
      (edge (near k) (anchor k) ∧ ∀ i, ¬ edge i (anchor l)) := by decide

lemma capacity : ∀ k, 2*(∑ i ∈ cut k, w i)+1 < w (anchor k) := by decide

lemma all_touch (f : Point.{u} →o Point.{u}) (hr : Rigid f) (k : Fin 3) : Touch f k := by
  induction k using WellFoundedLT.induction with
  | ind k ih =>
    by_contra hn
    let z : Point.{u} := base (near k)
    have out (x : Point.{u}) (hx : x.1 = anchor k) : f x ∈ insert (f z) (region k) := by
      rw [mem_insert,mem_region]
      rcases cut_cases k (f x).1 with hc|he|⟨l,hl,he⟩
      · exact Or.inr hc
      · exact (hn ⟨x,hx,he⟩).elim
      left
      have h (j : Fin 3) (hj : j < k) : dist j (anchor l) ≤ dist j (anchor k) := by
        obtain ⟨a,ha,hfa⟩ := ih j hj
        have hne : x.1 ≠ anchor j := by
          rw [hx]; exact (show Function.Injective anchor by
            intro a b;exact (by decide : ∀ i j : Fin 3, anchor i = anchor j → i=j) a b).ne hj.ne'
        simpa only [hx,he] using dist_map f j ha hfa x hne
      rcases direction k l hl h with ⟨hc,hh⟩|⟨hc,hh⟩
      · have h := f.monotone (show x ≤ z from Or.inr (by rw [hx]; exact hc))
        exact ((leP _ _).mp h).resolve_right (by rw [he];exact hh _)
      have h := f.monotone (show z ≤ x from Or.inr (by rw [hx];exact hc))
      exact (((leP _ _).mp h).resolve_right (by rw [he];exact hh _)).symm
    let R : Finset Point.{u} := region k
    let B : Finset Point.{u} := block (anchor k)
    have hu (x : Point.{u}) (hx : x ∈ B \ R.image f) : x ∉ Set.range f := by
      rintro ⟨y,rfl⟩
      obtain ⟨hb,hn'⟩ := mem_sdiff.mp hx
      exact hn' (mem_image.mpr ⟨y,pre_region f k ih hn y hb,rfl⟩)
    have t : #(B \ R.image f) ≤ #(insert (f z) R) := by
      apply card_le_card_of_injOn f
      · intro x hx
        exact out x (mem_block.mp (mem_sdiff.mp hx).1)
      intro x hx y hy
      exact unhit_inj f hr ((mem_block.mp (mem_sdiff.mp hx).1).trans
        (mem_block.mp (mem_sdiff.mp hy).1).symm) (hu x hx) (hu y hy)
    have r : #R ≤ ∑ i ∈ cut k,w i := by
      simpa only [R,region,card_block] using (card_biUnion_le (s := cut k) (t := block.{u}))
    have b := card_le_card_sdiff_add_card.trans
      (Nat.add_le_add (t.trans (card_insert_le _ _)) (card_image_le (f := f) (s := R)))
    have hb : #B = w (anchor k) := card_block _
    have := capacity k
    omega
lemma small_ne : ∀ (i : V) (k : Fin 3), i.val < 18 → i ≠ anchor k := by decide

def parent : V → V := ![0,0,1,2,3,4,5,6,7,8,9,10,0,6,12,13,2,8,0,0,0]

lemma flipV_involutive : Function.Involutive flipV := by
  change ∀ i : V, flipV (flipV i) = i
  decide

lemma flipV_small : ∀ i : V, i.val < 18 → (flipV i).val < 18 := by decide
lemma flipV_big : ∀ i : V, ¬ i.val < 18 → flipV i = i := by decide
lemma flipV_edge : ∀ i j : V, edge (flipV i) (flipV j) ↔ edge i j := by decide

def flip (x : Point.{u}) : Point.{u} := if x.1.val < 18 then base (flipV x.1) else x

@[simp] lemma flip_idx (x : Point.{u}) : (flip x).1 = flipV x.1 := by
  by_cases hx : x.1.val < 18
  · simp [flip, hx]
  · simpa [flip, hx] using (flipV_big x.1 hx).symm

lemma flip_involutive : Function.Involutive flip := by
  intro x
  by_cases hx : x.1.val < 18
  · apply (small_eq hx _).symm
    rw [flip_idx, flip_idx, flipV_involutive]
  · rw [show flip x = x from if_neg hx, show flip x = x from if_neg hx]

def flipIso : Point.{u} ≃o Point.{u} :=
  ⟨⟨flip, flip, flip_involutive, flip_involutive⟩, by
    intro x y
    change flip x ≤ flip y ↔ x ≤ y
    simp only [leP, flip_idx, flipV_edge, flip_involutive.injective.eq_iff]⟩

-- Each short vertex has the same choice as its parent.
def actV (b : Bool) (i : V) := if b then flipV i else i

set_option maxHeartbeats 4000000 in
lemma forced : ∀ (b : Bool) (i j : V), i.val < 18 → i ≠ 0 →
    (parent i < i ∧ step i (parent i)) ∧
    ((j=i ∨ j=flipV i) → step j (actV b (parent i)) → j=actV b i) := by decide

set_option maxHeartbeats 4000000 in
lemma pinned : ∀ (b : Bool) (i j : V), ¬ i.val < 18 →
    (∀ l : V, l.val < 18 → step i l → step j (actV b l)) → j=i := by decide

lemma commuteV : ∀ (b : Bool) (i : V), actV b (flipV i) = flipV (actV b i) := by decide

lemma no_rigid (f : Point.{u} →o Point.{u}) (hr : Rigid f) : False := by
  have ht := all_touch f hr
  have hp (i : V) (hi : i.val < 18) : (f (base i)).1=i ∨ (f (base i)).1=flipV i := by
    apply dom
    intro k
    obtain ⟨a,ha,hfa⟩ := ht k
    exact dist_map f k ha hfa (base i) (small_ne i k hi)
  obtain ⟨b,hb⟩ : ∃ b, (f (base 0)).1 = actV b 0 := by
    rcases hp 0 (by decide) with h|h
    · exact ⟨false,h⟩
    exact ⟨true,h⟩
  have sm (i : V) (hi : i.val < 18) : (f (base i)).1 = actV b i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      by_cases e : i=0
      · exact e.symm ▸ hb
      obtain ⟨⟨hlt,hs⟩,h⟩ := forced b i (f (base i)).1 hi e
      apply h (hp i hi)
      rw [← ih _ hlt (Nat.lt_trans hlt hi)]
      exact map_step f hs hlt.ne'
  have allV (x : Point.{u}) : (f x).1 = actV b x.1 := by
    by_cases hx : x.1.val < 18
    · simpa only [small_eq (x := base x.1) (y := x) hx rfl] using sm x.1 hx
    have hh : (f x).1=x.1 := by
      apply pinned b _ _ hx
      intro i hi hs
      rw [← sm i hi]
      exact map_step f hs (fun e => hx (e.symm ▸ hi))
    simp [hh,actV,flipV_big x.1 hx]
  have hc : Function.Commute (f : Point.{u} → Point.{u}) (flipIso : Point.{u} → Point.{u}) := by
    intro x
    change f (flip x) = flip (f x)
    by_cases hx : x.1.val < 18
    · have hs : (flip x).1.val < 18 := by rw [flip_idx]; exact flipV_small _ hx
      apply small_eq (by rw [allV];unfold actV;split;exact flipV_small _ hs;exact hs)
      rw [allV,flip_idx,flip_idx,allV,commuteV]
    have h : (f x).1=x.1 := by simp [allV,actV,flipV_big x.1 hx]
    rw [show flip x=x from if_neg hx,show flip (f x) = f x from if_neg (by rwa [h])]
  have he := congrArg (fun e : Point.{u} ≃o Point.{u} => (e (base 0)).1) (hr flipIso hc)
  exact (by decide : (6 : V) ≠ 0) he

end RigidCounter

open RigidCounter
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_373829.main) := by
  intro h
  obtain ⟨f,hf⟩ := h Point
  exact no_rigid f hf
