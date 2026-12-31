import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H1_R1
import Mathlib

-- Credit: @Qwert-ly
/-
The following combinatorial lemmas are adapted from jtraverso/grotzsch-ore
https://github.com/jtraverso/grotzsch-ore
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under the Apache License, Version 2.0, reproduced in _roadmap.md.
Changes include combining selected modules, removing unused results,
and adapting imports and sections for Lean 4.33.1.
-/

-- Adapted from LeanPool/K5MinorFreeChoosability/Basic.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

variable {V C : Type*}

def ListColourable (G : SimpleGraph V) (L : V → Finset C) : Prop :=
  ∃ c : G.Coloring C, ∀ v, c v ∈ L v

def ChoosableWith (G : SimpleGraph V) (C : Type*) (k : ℕ) : Prop :=
  ∀ L : V → Finset C, (∀ v, k ≤ (L v).card) → ListColourable G L

structure CliqueMinorModel (G : SimpleGraph V) (k : ℕ) where
  branch : Fin k → Finset V
  branch_nonempty : ∀ i, (branch i).Nonempty
  branch_connected : ∀ i, (G.induce (↑(branch i) : Set V)).Connected
  branch_disjoint : ∀ i j, i ≠ j → Disjoint (branch i) (branch j)
  branch_adjacent : ∀ i j, i ≠ j →
    ∃ u ∈ branch i, ∃ v ∈ branch j, G.Adj u v

def CliqueMinorFree (G : SimpleGraph V) (k : ℕ) : Prop :=
  ¬ Nonempty (CliqueMinorModel G k)

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Reach.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

variable {W : Type*}

def RIn (G : SimpleGraph W) (s : Set W) : W → W → Prop :=
  Relation.ReflTransGen (fun a b => G.Adj a b ∧ a ∈ s ∧ b ∈ s)

def ConnSet (G : SimpleGraph W) (s : Set W) : Prop :=
  s.Nonempty ∧ ∀ a ∈ s, ∀ b ∈ s, RIn G s a b

def restrict (G : SimpleGraph W) (s : Set W) : SimpleGraph W where
  Adj a b := G.Adj a b ∧ a ∈ s ∧ b ∈ s
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

@[simp] theorem restrict_adj {G : SimpleGraph W} {s : Set W} {a b : W} :
    (restrict G s).Adj a b ↔ G.Adj a b ∧ a ∈ s ∧ b ∈ s := Iff.rfl

theorem restrict_le (G : SimpleGraph W) (s : Set W) : restrict G s ≤ G :=
  fun _ _ h => h.1

namespace RIn

variable {G G' : SimpleGraph W} {s t : Set W} {a b c : W}

theorem refl (a : W) : RIn G s a a := Relation.ReflTransGen.refl

theorem trans (h₁ : RIn G s a b) (h₂ : RIn G s b c) : RIn G s a c :=
  Relation.ReflTransGen.trans h₁ h₂

theorem single (h : G.Adj a b) (ha : a ∈ s) (hb : b ∈ s) : RIn G s a b :=
  Relation.ReflTransGen.single ⟨h, ha, hb⟩

theorem tail (h₁ : RIn G s a b) (h : G.Adj b c) (hb : b ∈ s) (hc : c ∈ s) : RIn G s a c :=
  Relation.ReflTransGen.tail h₁ ⟨h, hb, hc⟩

theorem head (h : G.Adj a b) (ha : a ∈ s) (hb : b ∈ s) (h₁ : RIn G s b c) : RIn G s a c :=
  Relation.ReflTransGen.head ⟨h, ha, hb⟩ h₁

theorem symm (h : RIn G s a b) : RIn G s b a := by
  induction h with
  | refl => exact refl _
  | tail _ hbc ih => exact head hbc.1.symm hbc.2.2 hbc.2.1 ih

theorem mono (h : RIn G s a b) (hG : G ≤ G') (hs : s ⊆ t) : RIn G' t a b := by
  induction h with
  | refl => exact refl _
  | tail _ hbc ih => exact ih.tail (hG hbc.1) (hs hbc.2.1) (hs hbc.2.2)

theorem mono_set (h : RIn G s a b) (hs : s ⊆ t) : RIn G t a b := h.mono le_rfl hs

theorem mono_graph (h : RIn G s a b) (hG : G ≤ G') : RIn G' s a b := h.mono hG subset_rfl

theorem mem (h : RIn G s a b) (ha : a ∈ s) : b ∈ s := by
  induction h with
  | refl => exact ha
  | tail _ hbc _ => exact hbc.2.2

theorem map {W' : Type*} {G' : SimpleGraph W'} {t : Set W'} (f : W → W')
    (hf : ∀ x y, G.Adj x y → x ∈ s → y ∈ s → RIn G' t (f x) (f y))
    (h : RIn G s a b) : RIn G' t (f a) (f b) := by
  induction h with
  | refl => exact refl _
  | tail _ hbc ih => exact ih.trans (hf _ _ hbc.1 hbc.2.1 hbc.2.2)

theorem exit {P : Set W} (h : RIn G s a b) (haP : a ∈ P) (hbP : b ∉ P) :
    ∃ p q, RIn G (s ∩ P) a p ∧ p ∈ s ∧ p ∈ P ∧ q ∈ s ∧ q ∉ P ∧ G.Adj p q := by
  have key : (∃ p q, RIn G (s ∩ P) a p ∧ p ∈ s ∧ p ∈ P ∧ q ∈ s ∧ q ∉ P ∧ G.Adj p q) ∨
      (b ∈ P ∧ RIn G (s ∩ P) a b) := by
    clear hbP
    induction h with
    | refl => exact Or.inr ⟨haP, refl _⟩
    | @tail c d _ hcd ih =>
      rcases ih with hex | ⟨hc, hac⟩
      · exact Or.inl hex
      · by_cases hd : d ∈ P
        · exact Or.inr ⟨hd, hac.tail hcd.1 ⟨hcd.2.1, hc⟩ ⟨hcd.2.2, hd⟩⟩
        · exact Or.inl ⟨c, d, hac, hcd.2.1, hc, hcd.2.2, hd, hcd.1⟩
  rcases key with hex | ⟨hb, _⟩
  · exact hex
  · exact absurd hb hbP

theorem avoid (h : RIn G s a b) {t : W} (ht : ¬ RIn G s a t) : RIn G (s \ {t}) a b := by
  induction h with
  | refl => exact refl _
  | @tail c d hac hcd ih =>
    have hc : c ≠ t := fun hct => ht (hct ▸ hac)
    have hd : d ≠ t := fun hdt => ht (hdt ▸ RIn.tail hac hcd.1 hcd.2.1 hcd.2.2)
    exact ih.tail hcd.1 ⟨hcd.2.1, hc⟩ ⟨hcd.2.2, hd⟩

theorem adj_of_pair (h : RIn G {a, b} a b) (hab : a ≠ b) : G.Adj a b := by
  obtain ⟨p, q, _, _, hp, hq, hqP, hpq⟩ :=
    h.exit (P := {a}) (by simp) (by simpa using hab.symm)
  simp only [Set.mem_singleton_iff] at hp hqP
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hq
  subst hp
  rcases hq with rfl | rfl
  · exact absurd rfl hqP
  · exact hpq

end RIn

theorem connSet_iff_induce_connected (G : SimpleGraph W) (s : Set W) :
    ConnSet G s ↔ (G.induce s).Connected := by
  constructor
  · rintro ⟨⟨a, ha⟩, h⟩
    have : Nonempty s := ⟨⟨a, ha⟩⟩
    refine SimpleGraph.Connected.mk ?_
    rintro ⟨x, hx⟩ ⟨y, hy⟩
    have hxy := h x hx y hy
    have key : ∀ z, RIn G s x z → ∀ hz : z ∈ s,
        (G.induce s).Reachable ⟨x, hx⟩ ⟨z, hz⟩ := by
      intro z hz
      induction hz with
      | refl => exact fun _ => SimpleGraph.Reachable.refl _
      | @tail c d _ hcd ih =>
        intro hd
        exact (ih hcd.2.1).trans (SimpleGraph.Adj.reachable (by simpa using hcd.1))
    exact key y hxy hy
  · intro h
    obtain ⟨⟨a, ha⟩⟩ := h.nonempty
    refine ⟨⟨a, ha⟩, fun x hx y hy => ?_⟩
    have hr := (SimpleGraph.reachable_iff_reflTransGen _ _).1 (h.preconnected ⟨x, hx⟩ ⟨y, hy⟩)
    have := Relation.ReflTransGen.lift (p := fun a b => G.Adj a b ∧ a ∈ s ∧ b ∈ s)
      Subtype.val (fun u v huv => ⟨by simpa using huv, u.2, v.2⟩) _ _ hr
    exact this

theorem ConnSet.mono {G G' : SimpleGraph W} {s : Set W} (h : ConnSet G s) (hG : G ≤ G') :
    ConnSet G' s :=
  ⟨h.1, fun a ha b hb => (h.2 a ha b hb).mono_graph hG⟩

theorem connSet_singleton (G : SimpleGraph W) (a : W) : ConnSet G {a} :=
  ⟨⟨a, rfl⟩, fun x hx y hy => by
    rw [Set.mem_singleton_iff] at hx hy
    subst hx; subst hy; exact RIn.refl _⟩

theorem ConnSet.insert_adj {G : SimpleGraph W} {s : Set W} (h : ConnSet G s) {a b : W}
    (hb : b ∈ s) (hab : G.Adj a b) : ConnSet G (insert a s) := by
  have hsub : s ⊆ insert a s := Set.subset_insert _ _
  have ha : ∀ x ∈ s, RIn G (insert a s) a x := fun x hx =>
    RIn.head hab (Set.mem_insert _ _) (hsub hb) ((h.2 b hb x hx).mono_set hsub)
  refine ⟨⟨a, Set.mem_insert _ _⟩, fun x hx y hy => ?_⟩
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact RIn.refl _
  · exact ha y hy
  · exact (ha x hx).symm
  · exact (h.2 x hx y hy).mono_set hsub

theorem connSet_reach (G : SimpleGraph W) (s : Set W) {a : W} (ha : a ∈ s) :
    ConnSet G {x | x ∈ s ∧ RIn G s a x} := by
  have key : ∀ x, RIn G s a x → RIn G {x | x ∈ s ∧ RIn G s a x} a x := by
    intro x hx
    induction hx with
    | refl => exact RIn.refl _
    | @tail c d hac hcd ih =>
      exact RIn.tail ih hcd.1 ⟨hcd.2.1, hac⟩ ⟨hcd.2.2, RIn.tail hac hcd.1 hcd.2.1 hcd.2.2⟩
  exact ⟨⟨a, ha, RIn.refl _⟩, fun x hx y hy => (key x hx.2).symm.trans (key y hy.2)⟩

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Minor.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability
section Apex

variable {V : Type*}

def apexExtend (G : SimpleGraph V) (B : Set V) : SimpleGraph (Option V) where
  Adj
    | some a, some b => G.Adj a b
    | none, some b => b ∈ B
    | some a, none => a ∈ B
    | none, none => False
  symm := ⟨by
    rintro (_ | a) (_ | b) h
    · exact h
    · exact h
    · exact h
    · exact h.symm⟩
  loopless := ⟨by
    rintro (_ | a) h
    · exact h
    · exact G.irrefl h⟩

@[simp] theorem apexExtend_some_some {G : SimpleGraph V} {B : Set V} {a b : V} :
    (apexExtend G B).Adj (some a) (some b) ↔ G.Adj a b := Iff.rfl

@[simp] theorem apexExtend_none_some {G : SimpleGraph V} {B : Set V} {b : V} :
    (apexExtend G B).Adj none (some b) ↔ b ∈ B := Iff.rfl

@[simp] theorem apexExtend_some_none {G : SimpleGraph V} {B : Set V} {a : V} :
    (apexExtend G B).Adj (some a) none ↔ a ∈ B := Iff.rfl

@[simp] theorem apexExtend_none_none {G : SimpleGraph V} {B : Set V} :
    ¬ (apexExtend G B).Adj none none := id

end Apex
end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/Orbits.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {α : Type*}

noncomputable def numClasses (s : Setoid α) : ℕ := Nat.card (Quotient s)

def addPairSetoid (s : Setoid α) (x y : α) : Setoid α where
  r a b := s a b ∨ (s a x ∧ s y b) ∨ (s a y ∧ s x b)
  iseqv := by
    refine ⟨fun a => Or.inl (s.refl a), ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact Or.inl (s.symm h)
      · exact Or.inr (Or.inr ⟨s.symm h2, s.symm h1⟩)
      · exact Or.inr (Or.inl ⟨s.symm h2, s.symm h1⟩)
    · rintro a b c (h | ⟨h1, h2⟩ | ⟨h1, h2⟩) (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
      · exact Or.inl (s.trans h k)
      · exact Or.inr (Or.inl ⟨s.trans h k1, k2⟩)
      · exact Or.inr (Or.inr ⟨s.trans h k1, k2⟩)
      · exact Or.inr (Or.inl ⟨h1, s.trans h2 k⟩)
      · exact Or.inr (Or.inl ⟨h1, k2⟩)
      · exact Or.inl (s.trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, s.trans h2 k⟩)
      · exact Or.inl (s.trans h1 k2)
      · exact Or.inr (Or.inr ⟨h1, k2⟩)

theorem addPairSetoid_of_rel {s : Setoid α} {x y a b : α} (h : s a b) :
    addPairSetoid s x y a b := Or.inl h

theorem addPairSetoid_pair (s : Setoid α) (x y : α) : addPairSetoid s x y x y :=
  Or.inr (Or.inl ⟨s.refl x, s.refl y⟩)

theorem numClasses_congr {s t : Setoid α} (h : ∀ a b, s a b ↔ t a b) :
    numClasses s = numClasses t := by
  have : s = t := Setoid.ext h
  subst this; rfl

theorem numClasses_le_of_le [Finite α] {s t : Setoid α} (h : ∀ a b, s a b → t a b) :
    numClasses t ≤ numClasses s := by
  refine Nat.card_le_card_of_surjective
    (Quotient.lift (fun a => Quotient.mk t a) (fun a b hab => Quotient.sound (h a b hab))) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h a => exact ⟨Quotient.mk s a, rfl⟩

theorem numClasses_le_card [Finite α] (s : Setoid α) : numClasses s ≤ Nat.card α :=
  Nat.card_le_card_of_surjective (Quotient.mk s) Quotient.mk_surjective

theorem numClasses_congr_equiv {β : Type*} {s : Setoid α} {t : Setoid β} (e : α ≃ β)
    (h : ∀ a b, s a b ↔ t (e a) (e b)) : numClasses s = numClasses t :=
  Nat.card_congr (Quotient.congr e h)

private theorem injOn_lift_addPair (s : Setoid α) (x y : α) :
    Set.InjOn (Quotient.lift (fun a => Quotient.mk (addPairSetoid s x y) a)
      (fun _ _ hab => Quotient.sound (Or.inl hab)) : Quotient s → _)
      {q | q ≠ Quotient.mk s y} := by
  intro p hp q hq hpq
  induction p using Quotient.inductionOn with
  | h a =>
  induction q using Quotient.inductionOn with
  | h b =>
  simp only [Set.mem_ofPred_eq, ne_eq] at hp hq
  have hab : addPairSetoid s x y a b := Quotient.exact hpq
  rcases hab with h | ⟨_, h2⟩ | ⟨h1, _⟩
  · exact Quotient.sound h
  · exact absurd (Quotient.sound (s.symm h2)) hq
  · exact absurd (Quotient.sound h1) hp

theorem numClasses_le_addPair_succ [Finite α] (s : Setoid α) (x y : α) :
    numClasses s ≤ numClasses (addPairSetoid s x y) + 1 := by
  classical
  have := Fintype.ofFinite α
  set f := (Quotient.lift (fun a => Quotient.mk (addPairSetoid s x y) a)
      (fun a b hab => Quotient.sound (Or.inl hab)) : Quotient s → _) with hf
  have hinj : Set.InjOn f ↑(Finset.univ.erase (Quotient.mk s y)) := by
    intro p hp q hq hpq
    exact injOn_lift_addPair s x y (by simpa using hp) (by simpa using hq) hpq
  have h1 := Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
    hinj
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Finset.card_univ] at h1
  simp only [numClasses, Nat.card_eq_fintype_card]
  omega

theorem numClasses_addPair_of_not [Finite α] {s : Setoid α} {x y : α} (hxy : ¬ s x y) :
    numClasses s = numClasses (addPairSetoid s x y) + 1 := by
  classical
  have := Fintype.ofFinite α
  set f := (Quotient.lift (fun a => Quotient.mk (addPairSetoid s x y) a)
      (fun a b hab => Quotient.sound (Or.inl hab)) : Quotient s → _) with hf
  have hinj : Set.InjOn f ↑(Finset.univ.erase (Quotient.mk s y)) := by
    intro p hp q hq hpq
    exact injOn_lift_addPair s x y (by simpa using hp) (by simpa using hq) hpq
  have himg : (Finset.univ.erase (Quotient.mk s y)).image f = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
    rw [Finset.mem_image]
    by_cases ha : Quotient.mk s a = Quotient.mk s y
    · refine ⟨Quotient.mk s x, ?_, ?_⟩
      · rw [Finset.mem_erase]
        exact ⟨fun h => hxy (Quotient.exact h), Finset.mem_univ _⟩
      · have hay : s a y := Quotient.exact ha
        exact Quotient.sound (Or.inr (Or.inl ⟨s.refl x, s.symm hay⟩))
    · exact ⟨Quotient.mk s a, Finset.mem_erase.2 ⟨ha, Finset.mem_univ _⟩, rfl⟩
  have h1 := Finset.card_image_of_injOn hinj
  rw [himg, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
    Finset.card_univ] at h1
  have hpos : 0 < Fintype.card (Quotient s) :=
    Fintype.card_pos_iff.2 ⟨Quotient.mk s x⟩
  simp only [numClasses, Nat.card_eq_fintype_card]
  omega

theorem mul_numClasses_le [Finite α] (s : Setoid α) (k : ℕ)
    (hk : ∀ a, k ≤ Nat.card {b // s a b}) : k * numClasses s ≤ Nat.card α := by
  classical
  have := Fintype.ofFinite α
  have hsum := Finset.card_eq_sum_card_fiberwise
    (f := Quotient.mk s) (s := (Finset.univ : Finset α)) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))
  have hfib : ∀ q : Quotient s, k ≤ (Finset.univ.filter fun a => Quotient.mk s a = q).card := by
    intro q
    induction q using Quotient.inductionOn with
    | h a =>
    refine le_trans (hk a) ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    apply Finset.card_le_card
    intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact Quotient.sound (s.symm hb)
  have : ∑ q : Quotient s, k ≤ ∑ q : Quotient s,
      (Finset.univ.filter fun a => Quotient.mk s a = q).card :=
    Finset.sum_le_sum fun q _ => hfib q
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at this
  simp only [numClasses, Nat.card_eq_fintype_card]
  rw [Finset.card_univ] at hsum
  rw [mul_comm]
  omega

theorem numClasses_eq_restrict (s : Setoid α) (p : α → Prop) (t : Setoid (Subtype p))
    (ht : ∀ a b : Subtype p, t a b ↔ s a b) (hout : ∀ a b, ¬ p a → s a b → a = b)
    [Finite α] :
    numClasses s = numClasses t + Nat.card {x // ¬ p x} := by
  classical
  let g : Quotient t ⊕ {x // ¬ p x} → Quotient s := fun
    | Sum.inl q => Quotient.lift (fun a : Subtype p => Quotient.mk s a.1)
        (fun a b hab => Quotient.sound ((ht a b).1 hab)) q
    | Sum.inr x => Quotient.mk s x.1
  have hg : Function.Bijective g := by
    constructor
    · rintro (q | x) (q' | x') h
      · induction q using Quotient.inductionOn with
        | h a =>
        induction q' using Quotient.inductionOn with
        | h b =>
        exact congrArg Sum.inl (Quotient.sound ((ht a b).2 (Quotient.exact h)))
      · induction q using Quotient.inductionOn with
        | h a =>
        have h' : s x'.1 a.1 := s.symm (Quotient.exact h)
        exact absurd (hout _ _ x'.2 h' ▸ a.2) x'.2
      · induction q' using Quotient.inductionOn with
        | h a =>
        have h' : s x.1 a.1 := Quotient.exact h
        exact absurd (hout _ _ x.2 h' ▸ a.2) x.2
      · have h' : s x.1 x'.1 := Quotient.exact h
        exact congrArg Sum.inr (Subtype.ext (hout _ _ x.2 h'))
    · intro q
      induction q using Quotient.inductionOn with
      | h a =>
      by_cases ha : p a
      · exact ⟨Sum.inl (Quotient.mk t ⟨a, ha⟩), rfl⟩
      · exact ⟨Sum.inr ⟨a, ha⟩, rfl⟩
  have := Fintype.ofFinite α
  have h1 := Nat.card_eq_of_bijective g hg
  rw [Nat.card_sum] at h1
  exact h1.symm

noncomputable def cycleCount (π : Perm α) : ℕ := numClasses (SameCycle.setoid π)

theorem sameCycle_of_step (s : Setoid α) {π : Perm α} (h : ∀ z, s z (π z)) {a b : α}
    (hab : SameCycle π a b) : s a b := by
  obtain ⟨i, rfl⟩ := hab
  induction i using Int.induction_on with
  | zero => exact s.refl a
  | succ i ih =>
    rw [add_comm, zpow_add, zpow_one, Perm.mul_apply]
    exact s.trans ih (h _)
  | pred i ih =>
    have h2 := h ((π ^ (-(i : ℤ) - 1)) a)
    rw [← Perm.mul_apply, ← zpow_one_add] at h2
    rw [show (1 : ℤ) + (-(i : ℤ) - 1) = -i by ring] at h2
    exact s.trans ih (s.symm h2)

variable [DecidableEq α]

theorem sameCycle_le_addPair_mulSwap (π : Perm α) (x y : α) {a b : α}
    (h : SameCycle π a b) : addPairSetoid (SameCycle.setoid (π * swap x y)) x y a b := by
  refine sameCycle_of_step _ (fun z => ?_) h
  by_cases hzx : z = x
  · subst hzx
    refine Or.inr (Or.inl ⟨SameCycle.refl _ _, ?_⟩)
    have : π z = (π * swap z y) y := by simp
    rw [this]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)
  by_cases hzy : z = y
  · subst hzy
    refine Or.inr (Or.inr ⟨SameCycle.refl _ _, ?_⟩)
    have : π z = (π * swap x z) x := by simp
    rw [this]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)
  · refine Or.inl ?_
    have : π z = (π * swap x y) z := by simp [swap_apply_of_ne_of_ne hzx hzy]
    rw [this]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)

theorem sameCycle_of_sameCycle_mulSwap {π : Perm α} {x y : α} (hxy : SameCycle π x y)
    {a b : α} (h : SameCycle (π * swap x y) a b) : SameCycle π a b := by
  refine sameCycle_of_step (SameCycle.setoid π) (fun z => ?_) h
  change SameCycle π z ((π * swap x y) z)
  by_cases hzx : z = x
  · subst hzx
    simp only [Perm.mul_apply, swap_apply_left]
    exact hxy.trans ((sameCycle_apply_right).2 (SameCycle.refl _ _))
  by_cases hzy : z = y
  · subst hzy
    simp only [Perm.mul_apply, swap_apply_right]
    exact hxy.symm.trans ((sameCycle_apply_right).2 (SameCycle.refl _ _))
  · simp only [Perm.mul_apply, swap_apply_of_ne_of_ne hzx hzy]
    exact (sameCycle_apply_right).2 (SameCycle.refl _ _)

theorem mulSwap_mulSwap (π : Perm α) (x y : α) : π * swap x y * swap x y = π := by
  rw [mul_assoc, swap_mul_self, mul_one]

theorem pow_mulSwap_apply (π : Perm α) (x y : α) (m : ℕ)
    (hm : ∀ i, 0 < i → i < m → (π ^ i) x ≠ x ∧ (π ^ i) x ≠ y) :
    ∀ j, 0 < j → j ≤ m → ((π * swap x y) ^ j) y = (π ^ j) x := by
  intro j hj hjm
  induction j with
  | zero => exact absurd hj (lt_irrefl 0)
  | succ j ih =>
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · simp
    · rw [pow_succ', Perm.mul_apply, ih hj0 (by omega), pow_succ' π, Perm.mul_apply π]
      obtain ⟨h1, h2⟩ := hm j hj0 (by omega)
      simp [swap_apply_of_ne_of_ne h1 h2]

omit [DecidableEq α] in
private theorem exists_min_pow (π : Perm α) [Finite α] (x t : α) (ht : SameCycle π x t) :
    ∃ m, 0 < m ∧ (π ^ m) x = t ∧ ∀ i, 0 < i → i < m → (π ^ i) x ≠ t := by
  classical
  have hex : ∃ m, 0 < m ∧ (π ^ m) x = t := by
    obtain ⟨i, hi⟩ := ht.exists_nat_pow_eq
    refine ⟨i + orderOf π, ?_, ?_⟩
    · have := orderOf_pos π
      omega
    · rw [add_comm, pow_add, pow_orderOf_eq_one, one_mul, hi]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro i hi hlt heq
  exact Nat.find_min hex hlt ⟨hi, heq⟩

theorem sameCycle_mulSwap_of_not [Finite α] {π : Perm α} {x y : α}
    (h : ¬ SameCycle π x y) : SameCycle (π * swap x y) x y := by
  obtain ⟨m, hm0, hmx, hmin⟩ := exists_min_pow π x x (SameCycle.refl _ _)
  have key := pow_mulSwap_apply π x y m (fun i hi hlt => ⟨hmin i hi hlt, fun he =>
    h (he ▸ ⟨(i : ℤ), by simp⟩)⟩) m hm0 le_rfl
  rw [hmx] at key
  have h2 : SameCycle (π * swap x y) y x := ⟨(m : ℤ), by simpa using key⟩
  exact h2.symm

omit [DecidableEq α] in
private theorem pow_apply_mod {π : Perm α} {y : α} {m : ℕ} (hm : (π ^ m) y = y) (k : ℕ) :
    (π ^ k) y = (π ^ (k % m)) y := by
  conv_lhs => rw [← Nat.mod_add_div k m, pow_add, Perm.mul_apply, pow_mul]
  congr 1
  induction k / m with
  | zero => simp
  | succ n ih => rw [pow_succ, Perm.mul_apply, hm, ih]

theorem not_sameCycle_mulSwap_of_sameCycle [Finite α] {π : Perm α} {x y : α} (hne : x ≠ y)
    (h : SameCycle π x y) : ¬ SameCycle (π * swap x y) x y := by
  obtain ⟨m, hm0, hmy, hmin⟩ := exists_min_pow π x y h
  have hnx : ∀ i, 0 < i → i < m → (π ^ i) x ≠ x := by
    intro i hi hlt he
    apply hmin (m - i) (by omega) (by omega)
    have : (π ^ m) x = (π ^ (m - i)) ((π ^ i) x) := by
      rw [← Perm.mul_apply, ← pow_add, Nat.sub_add_cancel hlt.le]
    rw [he] at this
    rw [← this, hmy]
  have key := pow_mulSwap_apply π x y m (fun i hi hlt => ⟨hnx i hi hlt, hmin i hi hlt⟩)
  have hper : ((π * swap x y) ^ m) y = y := by rw [key m hm0 le_rfl, hmy]
  intro hs
  obtain ⟨k, hk⟩ := hs.symm.exists_nat_pow_eq
  rw [pow_apply_mod hper] at hk
  have hlt : k % m < m := Nat.mod_lt _ hm0
  rcases Nat.eq_zero_or_pos (k % m) with h0 | h0
  · rw [h0] at hk
    exact hne (by simpa using hk.symm)
  · rw [key _ h0 hlt.le] at hk
    exact hnx _ h0 hlt hk

theorem cycleCount_mul_swap_of_sameCycle [Finite α] {π : Perm α} {x y : α} (hne : x ≠ y)
    (h : SameCycle π x y) : cycleCount (π * swap x y) = cycleCount π + 1 := by
  have hn := not_sameCycle_mulSwap_of_sameCycle hne h
  have hiff : ∀ a b, SameCycle.setoid π a b ↔
      addPairSetoid (SameCycle.setoid (π * swap x y)) x y a b := by
    intro a b
    refine ⟨sameCycle_le_addPair_mulSwap π x y, ?_⟩
    rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
    · exact sameCycle_of_sameCycle_mulSwap h k
    · exact ((sameCycle_of_sameCycle_mulSwap h k1).trans h).trans
        (sameCycle_of_sameCycle_mulSwap h k2)
    · exact ((sameCycle_of_sameCycle_mulSwap h k1).trans h.symm).trans
        (sameCycle_of_sameCycle_mulSwap h k2)
  unfold cycleCount
  rw [numClasses_congr hiff,
    numClasses_addPair_of_not (s := SameCycle.setoid (π * swap x y)) hn]

theorem cycleCount_mul_swap_of_not_sameCycle [Finite α] {π : Perm α} {x y : α}
    (h : ¬ SameCycle π x y) : cycleCount (π * swap x y) + 1 = cycleCount π := by
  have hs := sameCycle_mulSwap_of_not h
  have hle : ∀ {a b}, SameCycle π a b → SameCycle (π * swap x y) a b := by
    intro a b k
    have k' : SameCycle (π * swap x y * swap x y) a b := by rwa [mulSwap_mulSwap]
    exact sameCycle_of_sameCycle_mulSwap hs k'
  have hiff : ∀ a b, SameCycle.setoid (π * swap x y) a b ↔
      addPairSetoid (SameCycle.setoid π) x y a b := by
    intro a b
    constructor
    · intro k
      have := sameCycle_le_addPair_mulSwap (π * swap x y) x y k
      rwa [mulSwap_mulSwap] at this
    · rintro (k | ⟨k1, k2⟩ | ⟨k1, k2⟩)
      · exact hle k
      · exact ((hle k1).trans hs).trans (hle k2)
      · exact ((hle k1).trans hs.symm).trans (hle k2)
  unfold cycleCount
  rw [numClasses_congr hiff, numClasses_addPair_of_not (s := SameCycle.setoid π) h]

omit [DecidableEq α] in
theorem cycleCount_le_card [Finite α] (π : Perm α) : cycleCount π ≤ Nat.card α :=
  numClasses_le_card _

omit [DecidableEq α] in

theorem cycleCount_one : cycleCount (1 : Perm α) = Nat.card α := by
  unfold cycleCount numClasses
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift id ?_) ⟨?_, ?_⟩)
  · intro a b h
    obtain ⟨i, hi⟩ := h
    simpa using hi
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (show SameCycle 1 a b from ⟨0, by simpa using hpq⟩)
  · intro a
    exact ⟨Quotient.mk _ a, rfl⟩

def removeFromCycle (π : Perm α) (z : α) : Perm α := π * swap (π⁻¹ z) z

theorem removeFromCycle_apply_self (π : Perm α) (z : α) : removeFromCycle π z z = z := by
  simp [removeFromCycle]

theorem removeFromCycle_apply (π : Perm α) {z u : α} (huz : u ≠ z) :
    removeFromCycle π z u = if π u = z then π z else π u := by
  unfold removeFromCycle
  by_cases hu : u = π⁻¹ z
  · subst hu
    simp
  · have hne : π u ≠ z := fun h => hu (by rw [← h]; simp)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hu huz]
    simp [hne]

theorem sameCycle_removeFromCycle {π : Perm α} {z u v : α} (hu : u ≠ z)
    (hv : v ≠ z) (h : SameCycle π u v) : SameCycle (removeFromCycle π z) u v := by
  have h' := sameCycle_le_addPair_mulSwap π (π⁻¹ z) z h
  have hfix : ∀ w, SameCycle (removeFromCycle π z) z w → w = z := fun w hw =>
    (hw.eq_of_left (removeFromCycle_apply_self π z)).symm
  rcases h' with k | ⟨_, k2⟩ | ⟨k1, _⟩
  · exact k
  · exact absurd (hfix v k2) hv
  · exact absurd (hfix u k1.symm) hu

theorem removeFromCycle_eq_of_fixed {π : Perm α} {z : α} (hz : π⁻¹ z = z) :
    removeFromCycle π z = π := by
  rw [removeFromCycle, hz, swap_self]
  exact mul_one π

omit [DecidableEq α] in
theorem sameCycle_inv_apply_self (π : Perm α) (z : α) : SameCycle π (π⁻¹ z) z :=
  ⟨1, by simp⟩

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/Hypermap.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {D : Type*}

def compSetoid (σ α : Perm D) : Setoid D where
  r := Relation.EqvGen (fun a b => b = σ a ∨ b = α a)
  iseqv := Relation.EqvGen.is_equivalence _

noncomputable def numComponents (σ α : Perm D) : ℕ := numClasses (compSetoid σ α)

noncomputable def eulerDefect (σ α : Perm D) : ℤ :=
  (Nat.card D : ℤ) + 2 * (numComponents σ α : ℤ) - cycleCount σ - cycleCount α -
    cycleCount (σ * α)

theorem compSetoid_le (r : Setoid D) {σ α : Perm D} (hσ : ∀ z, r z (σ z))
    (hα : ∀ z, r z (α z)) {a b : D} (h : compSetoid σ α a b) : r a b := by
  change Relation.EqvGen _ a b at h
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · exact hσ x
    · exact hα x
  | refl x => exact r.refl x
  | symm x y _ ih => exact r.symm ih
  | trans x y z _ _ ih1 ih2 => exact r.trans ih1 ih2

theorem compSetoid_left (σ α : Perm D) (z : D) : compSetoid σ α z (σ z) :=
  Relation.EqvGen.rel _ _ (Or.inl rfl)

theorem compSetoid_right (σ α : Perm D) (z : D) : compSetoid σ α z (α z) :=
  Relation.EqvGen.rel _ _ (Or.inr rfl)

theorem compSetoid_of_sameCycle_left {σ α : Perm D} {a b : D} (h : SameCycle σ a b) :
    compSetoid σ α a b :=
  sameCycle_of_step _ (compSetoid_left σ α) h

theorem compSetoid_of_sameCycle_right {σ α : Perm D} {a b : D} (h : SameCycle α a b) :
    compSetoid σ α a b :=
  sameCycle_of_step _ (compSetoid_right σ α) h

theorem compSetoid_of_sameCycle_mul {σ α : Perm D} {a b : D} (h : SameCycle (σ * α) a b) :
    compSetoid σ α a b :=
  sameCycle_of_step _ (fun z => (compSetoid σ α).trans (compSetoid_right σ α z)
    (compSetoid_left σ α (α z))) h

section Swap

variable [DecidableEq D]

theorem addPair_apply_of_mulSwap (s : Setoid D) (π : Perm D) (x y : D)
    (h : ∀ z, s z ((π * swap x y) z)) (z : D) : addPairSetoid s x y z (π z) := by
  by_cases hzx : z = x
  · subst hzx
    refine Or.inr (Or.inl ⟨s.refl _, ?_⟩)
    simpa using h y
  by_cases hzy : z = y
  · subst hzy
    refine Or.inr (Or.inr ⟨s.refl _, ?_⟩)
    simpa using h x
  · refine Or.inl ?_
    simpa [swap_apply_of_ne_of_ne hzx hzy] using h z

theorem rel_apply_of_mulSwap (s : Setoid D) (π : Perm D) (x y : D)
    (h : ∀ z, s z ((π * swap x y) z)) (hxy : s x y) (z : D) : s z (π z) := by
  rcases addPair_apply_of_mulSwap s π x y h z with k | ⟨k1, k2⟩ | ⟨k1, k2⟩
  · exact k
  · exact s.trans (s.trans k1 hxy) k2
  · exact s.trans (s.trans k1 (s.symm hxy)) k2

variable [Finite D]

theorem eulerDefect_le_of_step {σ α σ' α' : Perm D} {a b x y : D} (hab : a ≠ b)
    (hc : cycleCount σ' + cycleCount α' = cycleCount σ + cycleCount α + 1)
    (hφ : σ' * α' = σ * α * swap a b)
    (hK1 : ∀ u v, compSetoid σ α u v → addPairSetoid (compSetoid σ' α') x y u v)
    (hK2 : compSetoid σ' α' a b → ∀ u v, compSetoid σ α u v → compSetoid σ' α' u v) :
    eulerDefect σ' α' ≤ eulerDefect σ α := by
  have hK : numComponents σ' α' ≤ numComponents σ α + 1 := by
    have h1 := numClasses_le_addPair_succ (compSetoid σ' α') x y
    have h2 := numClasses_le_of_le hK1
    unfold numComponents
    omega
  unfold eulerDefect
  by_cases hs : SameCycle (σ * α) a b
  · have h1 := cycleCount_mul_swap_of_sameCycle hab hs
    rw [hφ, h1]
    push_cast
    omega
  · have h1 := cycleCount_mul_swap_of_not_sameCycle hs
    have hs' : SameCycle (σ' * α') a b := hφ ▸ sameCycle_mulSwap_of_not hs
    have hK' : numComponents σ' α' ≤ numComponents σ α :=
      numClasses_le_of_le (hK2 (compSetoid_of_sameCycle_mul hs'))
    rw [hφ]
    omega

theorem eulerDefect_mul_swap_right {σ α : Perm D} {x y : D} (hne : x ≠ y)
    (h : SameCycle α x y) : eulerDefect σ (α * swap x y) ≤ eulerDefect σ α := by
  refine eulerDefect_le_of_step (a := x) (b := y) (x := x) (y := y) hne ?_ (mul_assoc _ _ _)
    ?_ ?_
  · rw [cycleCount_mul_swap_of_sameCycle hne h]
    ring
  · intro u v huv
    exact compSetoid_le _ (fun z => Or.inl (compSetoid_left _ _ z))
      (addPair_apply_of_mulSwap _ α x y (compSetoid_right _ _)) huv
  · intro hxy u v huv
    exact compSetoid_le _ (compSetoid_left _ _)
      (rel_apply_of_mulSwap _ α x y (compSetoid_right _ _) hxy) huv

theorem eulerDefect_mul_swap_left {σ α : Perm D} {x y : D} (hne : x ≠ y)
    (h : SameCycle σ x y) : eulerDefect (σ * swap x y) α ≤ eulerDefect σ α := by
  have hab : α⁻¹ x ≠ α⁻¹ y := fun e => hne (by simpa using congrArg α e)
  refine eulerDefect_le_of_step (a := α⁻¹ x) (b := α⁻¹ y) (x := x) (y := y) hab ?_ ?_ ?_ ?_
  · rw [cycleCount_mul_swap_of_sameCycle hne h]
    ring
  · rw [swap_apply_apply, inv_inv]
    group
  · intro u v huv
    exact compSetoid_le _ (addPair_apply_of_mulSwap _ σ x y (compSetoid_left _ _))
      (fun z => Or.inl (compSetoid_right _ _ z)) huv
  · intro hab' u v huv
    have hxy : compSetoid (σ * swap x y) α x y := by
      have h1 := compSetoid_right (σ * swap x y) α (α⁻¹ x)
      have h2 := compSetoid_right (σ * swap x y) α (α⁻¹ y)
      rw [show α (α⁻¹ x) = x by simp] at h1
      rw [show α (α⁻¹ y) = y by simp] at h2
      exact (compSetoid _ _).trans ((compSetoid _ _).trans ((compSetoid _ _).symm h1) hab') h2
    exact compSetoid_le _ (rel_apply_of_mulSwap _ σ x y (compSetoid_left _ _) hxy)
      (compSetoid_right _ _) huv

theorem eulerDefect_removeFromCycle (σ α : Perm D) (z : D) :
    eulerDefect (removeFromCycle σ z) α ≤ eulerDefect σ α := by
  by_cases hz : σ⁻¹ z = z
  · rw [removeFromCycle_eq_of_fixed hz]
  · exact eulerDefect_mul_swap_left hz (sameCycle_inv_apply_self σ z)

theorem eulerDefect_merge {σ α : Perm D} {x y : D} (hne : x ≠ y) (hαx : α x = y)
    (hαy : α y = x) (h : ¬ SameCycle σ x y) :
    eulerDefect (σ * swap x y) (α * swap x y) ≤ eulerDefect σ α := by
  have hc1 := cycleCount_mul_swap_of_not_sameCycle h
  have hαs : SameCycle α x y := ⟨1, by simp [hαx]⟩
  have hc2 := cycleCount_mul_swap_of_sameCycle hne hαs
  have hφ : σ * swap x y * (α * swap x y) = σ * α := by
    ext z
    simp only [Perm.mul_apply]
    by_cases hzx : z = x
    · subst hzx; simp [hαx, hαy]
    by_cases hzy : z = y
    · subst hzy; simp [hαx, hαy]
    have h1 : α z ≠ x := fun e => hzy (α.injective (e.trans hαy.symm))
    have h2 : α z ≠ y := fun e => hzx (α.injective (e.trans hαx.symm))
    rw [swap_apply_of_ne_of_ne hzx hzy, swap_apply_of_ne_of_ne h1 h2]
  have hxy : compSetoid (σ * swap x y) (α * swap x y) x y :=
    compSetoid_of_sameCycle_left (sameCycle_mulSwap_of_not h)
  have hK : numComponents (σ * swap x y) (α * swap x y) ≤ numComponents σ α := by
    refine numClasses_le_of_le (fun u v huv => ?_)
    exact compSetoid_le _ (rel_apply_of_mulSwap _ σ x y (compSetoid_left _ _) hxy)
      (rel_apply_of_mulSwap _ α x y (compSetoid_right _ _) hxy) huv
  unfold eulerDefect
  rw [hφ]
  omega

end Swap

theorem eulerDefect_one_right [Finite D] (σ : Perm D) : eulerDefect σ 1 = 0 := by
  have hK : numComponents σ 1 = cycleCount σ := by
    refine numClasses_congr (fun a b => ⟨fun h => ?_, compSetoid_of_sameCycle_left⟩)
    exact compSetoid_le (SameCycle.setoid σ) (fun z => ⟨1, by simp⟩)
      (fun z => SameCycle.refl _ _) h
  unfold eulerDefect
  rw [hK, mul_one, cycleCount_one]
  ring

theorem eulerDefect_nonneg [Finite D] (σ α : Perm D) : 0 ≤ eulerDefect σ α := by
  classical
  induction hm : Nat.card D - cycleCount α using Nat.strong_induction_on generalizing α with
  | _ m ih =>
  by_cases hα : α = 1
  · subst hα
    rw [eulerDefect_one_right]
  · obtain ⟨z, hz⟩ : ∃ z, α z ≠ z := by
      by_contra hcon
      push Not at hcon
      exact hα (Equiv.ext hcon)
    have hs : SameCycle α z (α z) := ⟨1, by simp⟩
    have hc := cycleCount_mul_swap_of_sameCycle (Ne.symm hz) hs
    have hle := cycleCount_le_card (α * swap z (α z))
    have h1 := ih (Nat.card D - cycleCount (α * swap z (α z))) (by omega) _ rfl
    exact h1.trans (eulerDefect_mul_swap_right (Ne.symm hz) hs)

theorem sameCycle_permCongr_iff {D' : Type*} (e : D ≃ D') (π : Perm D) (a b : D) :
    SameCycle π a b ↔ SameCycle (e.permCongr π) (e a) (e b) := by
  constructor
  · intro h
    have := sameCycle_of_step (Setoid.comap e (SameCycle.setoid (e.permCongr π)))
      (fun z => by
        rw [Setoid.comap_rel]
        change SameCycle _ _ _
        have : (e.permCongr π) (e z) = e (π z) := by simp [permCongr_apply]
        rw [← this]
        exact ⟨1, by simp⟩) h
    rwa [Setoid.comap_rel] at this
  · intro h
    have := sameCycle_of_step (Setoid.comap e.symm (SameCycle.setoid π))
      (fun z => by
        rw [Setoid.comap_rel]
        change SameCycle _ _ _
        rw [permCongr_apply, symm_apply_apply]
        exact ⟨1, by simp⟩) h
    rw [Setoid.comap_rel, symm_apply_apply, symm_apply_apply] at this
    exact this

theorem cycleCount_permCongr {D' : Type*} (e : D ≃ D') (π : Perm D) :
    cycleCount (e.permCongr π) = cycleCount π :=
  (numClasses_congr_equiv e (sameCycle_permCongr_iff e π)).symm

theorem compSetoid_permCongr_iff {D' : Type*} (e : D ≃ D') (σ α : Perm D) (a b : D) :
    compSetoid σ α a b ↔ compSetoid (e.permCongr σ) (e.permCongr α) (e a) (e b) := by
  constructor
  · intro h
    have := compSetoid_le (Setoid.comap e (compSetoid (e.permCongr σ) (e.permCongr α)))
      (fun z => by
        rw [Setoid.comap_rel]
        have := compSetoid_left (e.permCongr σ) (e.permCongr α) (e z)
        simpa [permCongr_apply] using this)
      (fun z => by
        rw [Setoid.comap_rel]
        have := compSetoid_right (e.permCongr σ) (e.permCongr α) (e z)
        simpa [permCongr_apply] using this) h
    rwa [Setoid.comap_rel] at this
  · intro h
    have := compSetoid_le (Setoid.comap e.symm (compSetoid σ α))
      (fun z => by
        rw [Setoid.comap_rel, permCongr_apply, symm_apply_apply]
        exact compSetoid_left σ α _)
      (fun z => by
        rw [Setoid.comap_rel, permCongr_apply, symm_apply_apply]
        exact compSetoid_right σ α _) h
    rw [Setoid.comap_rel] at this
    simpa using this

theorem eulerDefect_permCongr {D' : Type*} (e : D ≃ D') (σ α : Perm D) :
    eulerDefect (e.permCongr σ) (e.permCongr α) = eulerDefect σ α := by
  unfold eulerDefect numComponents
  rw [← permCongr_mul, cycleCount_permCongr, cycleCount_permCongr, cycleCount_permCongr,
    ← numClasses_congr_equiv e (compSetoid_permCongr_iff e σ α), Nat.card_congr e]

section Subtype

variable (p : D → Prop) [DecidablePred p]

theorem cycleCount_ofSubtype [Finite D] (π : Perm (Subtype p)) :
    cycleCount (ofSubtype π) = cycleCount π + Nat.card {x // ¬ p x} := by
  refine numClasses_eq_restrict _ p _ (fun a b => ?_) (fun a b ha h => ?_)
  · change SameCycle π a b ↔ SameCycle (ofSubtype π) a b
    conv_lhs => rw [← subtypePerm_ofSubtype π]
    exact sameCycle_subtypePerm
  · exact h.eq_of_left (ofSubtype_apply_of_not_mem π ha)

theorem compSetoid_ofSubtype_iff (σ α : Perm (Subtype p)) (a b : Subtype p) :
    compSetoid σ α a b ↔ compSetoid (ofSubtype σ) (ofSubtype α) a.1 b.1 := by
  constructor
  · intro h
    have := compSetoid_le (Setoid.comap Subtype.val (compSetoid (ofSubtype σ) (ofSubtype α)))
      (fun z => by
        rw [Setoid.comap_rel, ← ofSubtype_apply_coe]
        exact compSetoid_left _ _ _)
      (fun z => by
        rw [Setoid.comap_rel, ← ofSubtype_apply_coe]
        exact compSetoid_right _ _ _) h
    rwa [Setoid.comap_rel] at this
  · intro h
    let g : D → Quotient (compSetoid σ α) ⊕ D := fun u =>
      if hu : p u then Sum.inl (Quotient.mk _ ⟨u, hu⟩) else Sum.inr u
    have key : ∀ (π : Perm (Subtype p)), (∀ z, compSetoid σ α z (π z)) →
        ∀ z, Setoid.ker g z (ofSubtype π z) := by
      intro π hπ z
      rw [Setoid.ker_def]
      by_cases hz : p z
      · have h1 : ofSubtype π z = (π ⟨z, hz⟩).1 := ofSubtype_apply_of_mem π hz
        have h2 : p (ofSubtype π z) := h1 ▸ (π ⟨z, hz⟩).2
        simp only [g, hz, h2, ↓reduceDIte]
        congr 1
        apply Quotient.sound
        have : (⟨ofSubtype π z, h2⟩ : Subtype p) = π ⟨z, hz⟩ := Subtype.ext h1
        rw [this]
        exact hπ _
      · rw [ofSubtype_apply_of_not_mem π hz]
    have := compSetoid_le (Setoid.ker g) (key σ (compSetoid_left σ α))
      (key α (compSetoid_right σ α)) h
    rw [Setoid.ker_def] at this
    simp only [g, a.2, b.2, ↓reduceDIte, Sum.inl.injEq] at this
    exact Quotient.exact this

theorem compSetoid_ofSubtype_out (σ α : Perm (Subtype p)) (u v : D) (hu : ¬ p u)
    (h : compSetoid (ofSubtype σ) (ofSubtype α) u v) : u = v := by
  have := compSetoid_le (Setoid.ker fun w => if p w then none else some w)
    (fun z => by
      rw [Setoid.ker_def]
      by_cases hz : p z
      · have h1 := ofSubtype_apply_of_mem σ hz
        have h2 : p (ofSubtype σ z) := h1 ▸ (σ ⟨z, hz⟩).2
        simp [hz, h2]
      · rw [ofSubtype_apply_of_not_mem σ hz])
    (fun z => by
      rw [Setoid.ker_def]
      by_cases hz : p z
      · have h1 := ofSubtype_apply_of_mem α hz
        have h2 : p (ofSubtype α z) := h1 ▸ (α ⟨z, hz⟩).2
        simp [hz, h2]
      · rw [ofSubtype_apply_of_not_mem α hz]) h
  rw [Setoid.ker_def] at this
  by_cases hv : p v
  · simp [hu, hv] at this
  · simpa [hu, hv] using this

theorem eulerDefect_ofSubtype [Finite D] (σ α : Perm (Subtype p)) :
    eulerDefect (ofSubtype σ) (ofSubtype α) = eulerDefect σ α := by
  have hK : numComponents (ofSubtype σ) (ofSubtype α) =
      numComponents σ α + Nat.card {x // ¬ p x} :=
    numClasses_eq_restrict _ p _ (fun a b => compSetoid_ofSubtype_iff p σ α a b)
      (compSetoid_ofSubtype_out p σ α)
  have hn : Nat.card D = Nat.card (Subtype p) + Nat.card {x // ¬ p x} := by
    rw [← Nat.card_sum]
    exact Nat.card_congr (Equiv.sumCompl p).symm
  unfold eulerDefect
  rw [← map_mul, hK, hn, cycleCount_ofSubtype, cycleCount_ofSubtype, cycleCount_ofSubtype]
  push_cast
  ring

end Subtype

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/Embedding.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} (G : SimpleGraph V)

def dartSymm : Perm G.Dart := Function.Involutive.toPerm _ SimpleGraph.Dart.symm_involutive

@[simp] theorem dartSymm_apply (d : G.Dart) : dartSymm G d = d.symm := rfl

structure IsRotationSystem (σ : Perm G.Dart) : Prop where
  fst_apply : ∀ d, (σ d).fst = d.fst
  sameCycle : ∀ d e : G.Dart, d.fst = e.fst → σ.SameCycle d e

structure PlaneMap where

  rot : Perm G.Dart
  isRotationSystem : IsRotationSystem G rot
  eulerDefect_eq_zero : eulerDefect rot (dartSymm G) = 0

def IsPlanar : Prop := Nonempty (PlaneMap G)

namespace PlaneMap

variable {G} (M : PlaneMap G)

def facePerm : Perm G.Dart := M.rot * dartSymm G

theorem facePerm_apply (d : G.Dart) : M.facePerm d = M.rot d.symm := rfl

def Face : Type _ := Quotient (SameCycle.setoid M.facePerm)

noncomputable def numFaces : ℕ := cycleCount M.facePerm

end PlaneMap

theorem sameCycle_dartSymm_iff {d e : G.Dart} :
    SameCycle (dartSymm G) d e ↔ e = d ∨ e = d.symm := by
  constructor
  · intro h
    have := sameCycle_of_step (Setoid.ker SimpleGraph.Dart.edge) (fun z => by
      rw [Setoid.ker_def]; simp) h
    rw [Setoid.ker_def, SimpleGraph.dart_edge_eq_iff] at this
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  · rintro (rfl | rfl)
    · exact SameCycle.refl _ _
    · exact ⟨1, by simp⟩

theorem card_edgeSet_eq_cycleCount : Nat.card G.edgeSet = cycleCount (dartSymm G) := by
  unfold cycleCount numClasses
  symm
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift (fun d : G.Dart => ⟨d.edge, d.edge_mem⟩)
    (fun a b h => ?_)) ⟨?_, ?_⟩)
  · have h' : SameCycle (dartSymm G) a b := h
    rw [sameCycle_dartSymm_iff] at h'
    rcases h' with rfl | rfl
    · rfl
    · simp
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    apply Quotient.sound
    change SameCycle _ _ _
    have : a.edge = b.edge := congrArg Subtype.val hpq
    rw [SimpleGraph.dart_edge_eq_iff] at this
    rw [sameCycle_dartSymm_iff]
    rcases this with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (by simp)
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h x y =>
    exact ⟨Quotient.mk _ ⟨(x, y), he⟩, rfl⟩

theorem card_dart_eq_two_mul [Finite V] : Nat.card G.Dart = 2 * cycleCount (dartSymm G) := by
  classical
  have := Fintype.ofFinite V
  rw [← card_edgeSet_eq_cycleCount, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    SimpleGraph.dart_card_eq_twice_card_edges, SimpleGraph.edgeFinset_card]

theorem PlaneMap.euler [Finite V] {G : SimpleGraph V} (M : PlaneMap G) :
    (cycleCount M.rot : ℤ) - Nat.card G.edgeSet + M.numFaces =
      2 * numComponents M.rot (dartSymm G) := by
  have h := M.eulerDefect_eq_zero
  have h2 := card_dart_eq_two_mul G
  rw [card_edgeSet_eq_cycleCount]
  unfold eulerDefect at h
  unfold PlaneMap.numFaces PlaneMap.facePerm
  omega

theorem isPlanar_of_edgeless [Finite V] (h : ∀ u v, ¬ G.Adj u v) : IsPlanar G := by
  have hD : IsEmpty G.Dart := ⟨fun d => h _ _ d.adj⟩
  refine ⟨⟨1, ⟨fun d => hD.elim d, fun d => hD.elim d⟩, ?_⟩⟩
  unfold eulerDefect numComponents cycleCount numClasses
  simp [Nat.card_of_isEmpty]

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/MinorModel.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

variable {V W : Type*}

structure MinorModel (G : SimpleGraph V) (H : SimpleGraph W) where
  branch : W → Finset V
  branch_nonempty : ∀ w, (branch w).Nonempty
  branch_connected : ∀ w, (G.induce (↑(branch w) : Set V)).Connected
  branch_disjoint : ∀ w w', w ≠ w' → Disjoint (branch w) (branch w')
  branch_adjacent : ∀ w w', H.Adj w w' → ∃ u ∈ branch w, ∃ v ∈ branch w', G.Adj u v

def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (MinorModel G H)

abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

instance : DecidableRel K33.Adj := fun u v =>
  decidable_of_iff ((u.isLeft ∧ v.isRight) ∨ (u.isRight ∧ v.isLeft)) Iff.rfl

def K33MinorFree (G : SimpleGraph V) : Prop := ¬ IsMinor K33 G

variable {G : SimpleGraph V} {k : ℕ}

def CliqueMinorModel.toMinorModel (M : CliqueMinorModel G k) :
    MinorModel G (⊤ : SimpleGraph (Fin k)) where
  branch := M.branch
  branch_nonempty := M.branch_nonempty
  branch_connected := M.branch_connected
  branch_disjoint := M.branch_disjoint
  branch_adjacent i j h := M.branch_adjacent i j h

def MinorModel.toCliqueMinorModel (M : MinorModel G (⊤ : SimpleGraph (Fin k))) :
    CliqueMinorModel G k where
  branch := M.branch
  branch_nonempty := M.branch_nonempty
  branch_connected := M.branch_connected
  branch_disjoint := M.branch_disjoint
  branch_adjacent i j h := M.branch_adjacent i j h

theorem cliqueMinorFree_iff_not_isMinor :
    CliqueMinorFree G k ↔ ¬ IsMinor (⊤ : SimpleGraph (Fin k)) G :=
  ⟨fun h ⟨M⟩ => h ⟨M.toCliqueMinorModel⟩, fun h ⟨M⟩ => h ⟨M.toMinorModel⟩⟩

def MinorModel.ofIso {H : SimpleGraph W} (e : H ≃g G) : MinorModel G H where
  branch w := {e w}
  branch_nonempty w := Finset.singleton_nonempty _
  branch_connected w := by
    rw [← connSet_iff_induce_connected]
    simpa using connSet_singleton G (e w)
  branch_disjoint w w' h := by
    simpa using fun h' => h (e.injective h')
  branch_adjacent w w' h := ⟨e w, by simp, e w', by simp, e.map_adj_iff.2 h⟩

namespace MinorModel

variable {H : SimpleGraph W} (M : MinorModel G H)

theorem eq_of_mem {w w' : W} {v : V} (hv : v ∈ M.branch w) (hv' : v ∈ M.branch w') :
    w = w' := by
  by_contra h
  exact Finset.disjoint_left.1 (M.branch_disjoint w w' h) hv hv'

theorem connSet (w : W) : ConnSet G ↑(M.branch w) :=
  (connSet_iff_induce_connected _ _).2 (M.branch_connected w)

include M in

theorem finite_of_finite [Finite V] : Finite W := by
  classical
  refine Finite.of_injective (fun w => (M.branch_nonempty w).choose) (fun w w' h => ?_)
  have h1 := (M.branch_nonempty w).choose_spec
  have h2 := (M.branch_nonempty w').choose_spec
  simp only at h
  rw [h] at h1
  exact M.eq_of_mem h1 h2

end MinorModel

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/MinorClosed.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

namespace MinorModel

variable (M : MinorModel G H)

def SameBranch (u v : V) : Prop := u = v ∨ ∃ w, u ∈ M.branch w ∧ v ∈ M.branch w

theorem SameBranch.symm {M : MinorModel G H} {u v : V} (h : M.SameBranch u v) :
    M.SameBranch v u := by
  rcases h with rfl | ⟨w, hu, hv⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨w, hv, hu⟩

theorem SameBranch.trans {M : MinorModel G H} {u v x : V} (h : M.SameBranch u v)
    (h' : M.SameBranch v x) : M.SameBranch u x := by
  rcases h with rfl | ⟨w, hu, hv⟩
  · exact h'
  rcases h' with rfl | ⟨w', hv', hx⟩
  · exact Or.inr ⟨w, hu, hv⟩
  · obtain rfl := M.eq_of_mem hv hv'
    exact Or.inr ⟨w, hu, hx⟩

def Internal (z : G.Dart) : Prop := ∃ w, z.fst ∈ M.branch w ∧ z.snd ∈ M.branch w

theorem internal_symm {z : G.Dart} : M.Internal z.symm ↔ M.Internal z := by
  constructor <;> rintro ⟨w, h1, h2⟩ <;> exact ⟨w, h2, h1⟩

theorem exists_symm_choice :
    ∃ cd : H.Dart → G.Dart, (∀ e, (cd e).fst ∈ M.branch e.fst) ∧
      (∀ e, (cd e).snd ∈ M.branch e.snd) ∧ ∀ e, cd e.symm = (cd e).symm := by
  classical
  have hf : ∀ e : H.Dart, ∃ d : G.Dart, d.fst ∈ M.branch e.fst ∧ d.snd ∈ M.branch e.snd := by
    intro e
    obtain ⟨u, hu, v, hv, huv⟩ := M.branch_adjacent e.fst e.snd e.adj
    exact ⟨⟨(u, v), huv⟩, hu, hv⟩
  choose f hf1 hf2 using hf
  refine ⟨fun e => if WellOrderingRel e.fst e.snd then f e else (f e.symm).symm, ?_, ?_, ?_⟩
  · intro e
    dsimp only
    split_ifs
    · exact hf1 e
    · exact hf2 e.symm
  · intro e
    dsimp only
    split_ifs
    · exact hf2 e
    · exact hf1 e.symm
  · intro e
    have hne : e.fst ≠ e.snd := e.adj.ne
    have hs1 : e.symm.fst = e.snd := rfl
    have hs2 : e.symm.snd = e.fst := rfl
    dsimp only
    rw [hs1, hs2, SimpleGraph.Dart.symm_symm]
    by_cases h : WellOrderingRel e.fst e.snd
    · simp [h, asymm h]
    · have h' : WellOrderingRel e.snd e.fst := by
        rcases trichotomous_of WellOrderingRel e.fst e.snd with h1 | h1 | h1
        · exact absurd h1 h
        · exact absurd h1 hne
        · exact h1
      simp [h, h']

end MinorModel

section Reduction

variable (M : MinorModel G H) (inK : G.Dart → Prop)

structure RedInv (A : Finset G.Dart) (σ α : Perm G.Dart) (r : V → V) : Prop where
  fix_out : ∀ z, z ∉ A → σ z = z ∧ α z = z
  symm_mem : ∀ z ∈ A, z.symm ∈ A
  α_eq : ∀ z ∈ A, α z = z.symm
  r_rot : ∀ z, r (σ z).fst = r z.fst
  cyc : ∀ z ∈ A, ∀ w ∈ A, r z.fst = r w.fst → SameCycle σ z w
  r_inj : ∀ u v, r u = r v → M.SameBranch u v
  internal : ∀ z, z ∉ A → M.Internal z → r z.fst = r z.snd
  K_sub : ∀ z, inK z → z ∈ A

variable {M inK}

theorem r_eq_of_sameCycle {σ : Perm G.Dart} {r : V → V} (hr : ∀ z, r (σ z).fst = r z.fst)
    {a b : G.Dart} (h : SameCycle σ a b) : r a.fst = r b.fst := by
  have := sameCycle_of_step (Setoid.ker fun d : G.Dart => r d.fst)
    (fun z => by rw [Setoid.ker_def]; exact (hr z).symm) h
  rwa [Setoid.ker_def] at this

variable [DecidableEq V]

theorem removeFromCycle_preserves {D β : Type*} [DecidableEq D] (f : D → β) {π : Perm D}
    (hf : ∀ u, f (π u) = f u) (z : D) (u : D) : f (removeFromCycle π z u) = f u := by
  by_cases huz : u = z
  · rw [huz, removeFromCycle_apply_self]
  · rw [removeFromCycle_apply π huz]
    split_ifs with h
    · rw [hf z, ← h, hf u]
    · exact hf u

theorem removeFromCycle_fix {D : Type*} [DecidableEq D] {π : Perm D} {z u : D} (hu : π u = u)
    (huz : u ≠ z) : removeFromCycle π z u = u := by
  rw [removeFromCycle_apply π huz]
  simp [hu, huz]

theorem RedInv.finish {A : Finset G.Dart} {σ α σ₁ : Perm G.Dart} {r r' : V → V}
    (I : RedInv M inK A σ α r) {z : G.Dart} (hzA : z ∈ A) (hzK : ¬ inK z)
    (hKsymm : ∀ z, inK z → inK z.symm)
    (P1 : ∀ u, u ∉ A → σ₁ u = u) (P2 : ∀ u, r' (σ₁ u).fst = r' u.fst)
    (P3 : ∀ u ∈ A, ∀ v ∈ A, u ≠ z → u ≠ z.symm → v ≠ z → v ≠ z.symm →
      r' u.fst = r' v.fst → SameCycle σ₁ u v)
    (P4 : ∀ u v, r' u = r' v → M.SameBranch u v)
    (P5 : ∀ u, (u ∉ A ∨ u = z ∨ u = z.symm) → M.Internal u → r' u.fst = r' u.snd) :
    RedInv M inK ((A.erase z).erase z.symm)
      (removeFromCycle (removeFromCycle σ₁ z) z.symm) (α * swap z z.symm) r' := by
  have hzz : z ≠ z.symm := (SimpleGraph.Dart.symm_ne z).symm
  have hz'A : z.symm ∈ A := I.symm_mem z hzA
  have hmem : ∀ u, u ∈ (A.erase z).erase z.symm ↔ u ≠ z.symm ∧ u ≠ z ∧ u ∈ A := by
    intro u; simp [Finset.mem_erase]
  have hz'K : ¬ inK z.symm := fun h => hzK (by simpa using hKsymm _ h)
  refine ⟨?_, ?_, ?_, ?_, ?_, P4, ?_, ?_⟩
  · intro u hu
    rw [hmem] at hu
    constructor
    · by_cases h1 : u = z.symm
      · rw [h1, removeFromCycle_apply_self]
      by_cases h2 : u = z
      · rw [h2]
        exact removeFromCycle_fix (removeFromCycle_apply_self _ _) hzz
      have h3 : u ∉ A := by tauto
      have h4 : σ₁ u = u := P1 u h3
      exact removeFromCycle_fix (removeFromCycle_fix h4 h2) h1
    · simp only [Perm.mul_apply]
      by_cases h1 : u = z.symm
      · rw [h1, swap_apply_right, I.α_eq z hzA]
      by_cases h2 : u = z
      · rw [h2, swap_apply_left, I.α_eq _ hz'A, SimpleGraph.Dart.symm_symm]
      have h3 : u ∉ A := by tauto
      rw [swap_apply_of_ne_of_ne h2 h1]
      exact (I.fix_out u h3).2
  · intro u hu
    rw [hmem] at hu ⊢
    refine ⟨fun h => hu.2.1 ?_, fun h => hu.1 ?_, I.symm_mem u hu.2.2⟩
    · simpa using congrArg SimpleGraph.Dart.symm h
    · simpa using congrArg SimpleGraph.Dart.symm h
  · intro u hu
    rw [hmem] at hu
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hu.2.1 hu.1, I.α_eq u hu.2.2]
  · intro u
    exact removeFromCycle_preserves (fun d : G.Dart => r' d.fst)
      (removeFromCycle_preserves (fun d : G.Dart => r' d.fst) P2 z) z.symm u
  · intro u hu v hv huv
    rw [hmem] at hu hv
    exact sameCycle_removeFromCycle hu.1 hv.1
      (sameCycle_removeFromCycle hu.2.1 hv.2.1
        (P3 u hu.2.2 v hv.2.2 hu.2.1 hu.1 hv.2.1 hv.1 huv))
  · intro u hu hint
    rw [hmem] at hu
    exact P5 u (by tauto) hint
  · intro u hu
    rw [hmem]
    refine ⟨fun h => hz'K (h ▸ hu), fun h => hzK (h ▸ hu), I.K_sub u hu⟩

theorem RedInv.step [Finite G.Dart] {A : Finset G.Dart} {σ α : Perm G.Dart}
    {r : V → V} (I : RedInv M inK A σ α r) {z : G.Dart} (hzA : z ∈ A) (hzK : ¬ inK z)
    (hKsymm : ∀ z, inK z → inK z.symm) :
    ∃ σ' α' r', RedInv M inK ((A.erase z).erase z.symm) σ' α' r' ∧
      eulerDefect σ' α' ≤ eulerDefect σ α := by
  have hzz : z ≠ z.symm := (SimpleGraph.Dart.symm_ne z).symm
  have hz'A : z.symm ∈ A := I.symm_mem z hzA
  have hαz : α z = z.symm := I.α_eq z hzA
  have hαz' : α z.symm = z := by rw [I.α_eq _ hz'A, SimpleGraph.Dart.symm_symm]
  by_cases hcase : M.Internal z ∧ r z.fst ≠ r z.snd
  · -- contraction
    obtain ⟨hint, hne⟩ := hcase
    set a := z.fst
    set b := z.snd
    let r' : V → V := fun x => if r x = r b then r a else r x
    have hr'resp : ∀ x y, r x = r y → r' x = r' y := by
      intro x y h; simp only [r', h]
    have hr'a : r' a = r a := by simp [r']
    have hr'b : r' b = r a := by simp [r']
    have hnot : ¬ SameCycle σ z z.symm := fun h => hne (r_eq_of_sameCycle I.r_rot h)
    set σ₁ := σ * swap z z.symm
    have hzz₁ : SameCycle σ₁ z z.symm := sameCycle_mulSwap_of_not hnot
    have hle : ∀ {x y}, SameCycle σ x y → SameCycle σ₁ x y := by
      intro x y h
      have h' : SameCycle (σ₁ * swap z z.symm) x y := by
        simp only [σ₁]; rwa [mulSwap_mulSwap]
      exact sameCycle_of_sameCycle_mulSwap hzz₁ h'
    refine ⟨_, _, r', I.finish hzA hzK hKsymm (σ₁ := σ₁) ?_ ?_ ?_ ?_ ?_, ?_⟩
    · intro u hu
      have h1 : u ≠ z := fun h => hu (h ▸ hzA)
      have h2 : u ≠ z.symm := fun h => hu (h ▸ hz'A)
      simp only [σ₁, Perm.mul_apply, swap_apply_of_ne_of_ne h1 h2]
      exact (I.fix_out u hu).1
    · intro u
      simp only [σ₁, Perm.mul_apply]
      by_cases h1 : u = z
      · rw [h1, swap_apply_left]
        rw [hr'resp _ _ (I.r_rot z.symm)]
        change r' b = r' a
        rw [hr'a, hr'b]
      by_cases h2 : u = z.symm
      · rw [h2, swap_apply_right]
        rw [hr'resp _ _ (I.r_rot z)]
        change r' a = r' b
        rw [hr'a, hr'b]
      · rw [swap_apply_of_ne_of_ne h1 h2]
        exact hr'resp _ _ (I.r_rot u)
    · intro u hu v hv _ _ _ _ huv
      simp only [r'] at huv
      have hzb : r z.symm.fst = r b := rfl
      by_cases hu' : r u.fst = r b <;> by_cases hv' : r v.fst = r b <;>
        simp only [hu', hv', ↓reduceIte] at huv
      · exact hle (I.cyc u hu v hv (hu'.trans hv'.symm))
      · have k1 := hle (I.cyc u hu _ hz'A (hu'.trans hzb.symm))
        have k2 := hle (I.cyc _ hzA v hv huv)
        exact (k1.trans hzz₁.symm).trans k2
      · have k1 := hle (I.cyc u hu _ hzA huv)
        have k2 := hle (I.cyc _ hz'A v hv (hzb.trans hv'.symm))
        exact (k1.trans hzz₁).trans k2
      · exact hle (I.cyc u hu v hv huv)
    · intro u v huv
      have hab : M.SameBranch a b := by
        obtain ⟨w, h1, h2⟩ := hint
        exact Or.inr ⟨w, h1, h2⟩
      simp only [r'] at huv
      by_cases hu' : r u = r b <;> by_cases hv' : r v = r b <;>
        simp only [hu', hv', ↓reduceIte] at huv
      · exact I.r_inj u v (hu'.trans hv'.symm)
      · exact (I.r_inj u b hu').trans (hab.symm.trans (I.r_inj a v huv))
      · exact (I.r_inj u a huv).trans (hab.trans (I.r_inj b v hv'.symm))
      · exact I.r_inj u v huv
    · intro u hu hint'
      rcases hu with hu | rfl | rfl
      · exact hr'resp _ _ (I.internal u hu hint')
      · change r' a = r' b
        rw [hr'a, hr'b]
      · change r' b = r' a
        rw [hr'a, hr'b]
    · calc eulerDefect (removeFromCycle (removeFromCycle σ₁ z) z.symm) (α * swap z z.symm)
          ≤ eulerDefect (removeFromCycle σ₁ z) (α * swap z z.symm) :=
            eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ₁ (α * swap z z.symm) := eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ α := eulerDefect_merge hzz hαz hαz' hnot
  · -- deletion
    refine ⟨_, _, r, I.finish hzA hzK hKsymm (σ₁ := σ) (fun u hu => (I.fix_out u hu).1)
      I.r_rot (fun u hu v hv _ _ _ _ h => I.cyc u hu v hv h) I.r_inj ?_, ?_⟩
    · intro u hu hint
      rcases hu with hu | rfl | rfl
      · exact I.internal u hu hint
      · by_contra h
        exact hcase ⟨hint, h⟩
      · rw [M.internal_symm] at hint
        by_contra h
        exact hcase ⟨hint, fun h' => h (by simpa using h'.symm)⟩
    · have hs : SameCycle α z z.symm := ⟨1, by simp [hαz]⟩
      calc eulerDefect (removeFromCycle (removeFromCycle σ z) z.symm) (α * swap z z.symm)
          ≤ eulerDefect (removeFromCycle σ z) (α * swap z z.symm) :=
            eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ (α * swap z z.symm) := eulerDefect_removeFromCycle _ _ _
        _ ≤ eulerDefect σ α := eulerDefect_mul_swap_right hzz hs

omit [DecidableEq V] in

theorem RedInv.reduce [Finite G.Dart] (hKsymm : ∀ z, inK z → inK z.symm) :
    ∀ (n : ℕ) (A : Finset G.Dart) (σ α : Perm G.Dart) (r : V → V), A.card = n →
      RedInv M inK A σ α r → ∃ A' σ' α' r', RedInv M inK A' σ' α' r' ∧
        (∀ z ∈ A', inK z) ∧ eulerDefect σ' α' ≤ eulerDefect σ α := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro A σ α r hn I
  by_cases hall : ∀ z ∈ A, inK z
  · exact ⟨A, σ, α, r, I, hall, le_rfl⟩
  push Not at hall
  obtain ⟨z, hzA, hzK⟩ := hall
  obtain ⟨σ', α', r', I', hδ⟩ := I.step hzA hzK hKsymm
  have hcard : ((A.erase z).erase z.symm).card < n := by
    have hz'A : z.symm ∈ A.erase z :=
      Finset.mem_erase.2 ⟨SimpleGraph.Dart.symm_ne z, I.symm_mem z hzA⟩
    rw [Finset.card_erase_of_mem hz'A, Finset.card_erase_of_mem hzA]
    have : 0 < A.card := Finset.card_pos.2 ⟨z, hzA⟩
    omega
  obtain ⟨A'', σ'', α'', r'', I'', hK'', hδ''⟩ := ih _ hcard _ _ _ _ rfl I'
  exact ⟨A'', σ'', α'', r'', I'', hK'', hδ''.trans hδ⟩

end Reduction

theorem isPlanar_of_minorModel [Finite V] (hG : IsPlanar G) (M : MinorModel G H) :
    IsPlanar H := by
  classical
  have := Fintype.ofFinite V
  have hW : Finite W := M.finite_of_finite
  have hDfin : Finite G.Dart := inferInstance
  obtain ⟨P⟩ := hG
  obtain ⟨cd, hcd1, hcd2, hcds⟩ := M.exists_symm_choice
  have hcd_inj : Function.Injective cd := by
    intro e e' h
    have h1 : e.fst = e'.fst := M.eq_of_mem (hcd1 e) (h ▸ hcd1 e')
    have h2 : e.snd = e'.snd := M.eq_of_mem (hcd2 e) (h ▸ hcd2 e')
    exact SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  let inK : G.Dart → Prop := fun z => ∃ e, cd e = z
  have hKsymm : ∀ z, inK z → inK z.symm := by
    rintro z ⟨e, rfl⟩
    exact ⟨e.symm, hcds e⟩
  have I0 : RedInv M inK Finset.univ P.rot (dartSymm G) id := by
    refine ⟨fun z hz => absurd (Finset.mem_univ z) hz, fun z _ => Finset.mem_univ _,
      fun z _ => rfl, fun z => ?_, fun z _ w _ h => P.isRotationSystem.sameCycle z w h,
      fun u v h => Or.inl h, fun z hz => absurd (Finset.mem_univ z) hz,
      fun z _ => Finset.mem_univ _⟩
    simp [P.isRotationSystem.fst_apply z]
  obtain ⟨A, σ, α, r, I, hAK, hδ⟩ := RedInv.reduce hKsymm _ _ _ _ _ rfl I0
  rw [P.eulerDefect_eq_zero] at hδ
  have hmemA : ∀ e, cd e ∈ A := fun e => I.K_sub _ ⟨e, rfl⟩
  -- `r` is constant on branch sets
  have hconst : ∀ w x y, x ∈ M.branch w → y ∈ M.branch w → r x = r y := by
    intro w x y hx hy
    have hr := (M.connSet w).2 x hx y hy
    clear hy
    induction hr with
    | refl => rfl
    | @tail b c _ hbc ih =>
      obtain ⟨hadj, hb, hc⟩ := hbc
      refine ih.trans ?_
      let d : G.Dart := ⟨(b, c), hadj⟩
      have hdA : d ∉ A := by
        intro hd
        obtain ⟨e, he⟩ := hAK d hd
        have h1 : e.fst = w := M.eq_of_mem (hcd1 e) (by rw [he]; exact hb)
        have h2 : e.snd = w := M.eq_of_mem (hcd2 e) (by rw [he]; exact hc)
        exact e.adj.ne (h1.trans h2.symm)
      exact I.internal d hdA ⟨w, hb, hc⟩
  -- restriction to the kept darts
  have hσA : ∀ x, σ x ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [(I.fix_out x hx).1] at h
      exact hx h
    · intro h
      by_contra hx
      have h2 : σ x = x := σ.injective (I.fix_out _ hx).1
      rw [h2] at hx
      exact hx h
  have hαA : ∀ x, α x ∈ A ↔ x ∈ A := by
    intro x
    constructor
    · intro h
      by_contra hx
      rw [(I.fix_out x hx).2] at h
      exact hx h
    · intro h
      rw [I.α_eq x h]
      exact I.symm_mem x h
  let g : H.Dart → {z // z ∈ A} := fun e => ⟨cd e, hmemA e⟩
  have hg : Function.Bijective g := by
    refine ⟨fun e e' h => hcd_inj (congrArg Subtype.val h), fun ⟨z, hz⟩ => ?_⟩
    obtain ⟨e, he⟩ := hAK z hz
    exact ⟨e, Subtype.ext he⟩
  let eA : {z // z ∈ A} ≃ H.Dart := (Equiv.ofBijective g hg).symm
  have heA_symm : ∀ e, eA.symm e = g e := fun e => rfl
  have heA : ∀ e, eA (g e) = e := fun e => eA.apply_symm_apply e
  let σH : Perm H.Dart := eA.permCongr (σ.subtypePerm hσA)
  have hσH : ∀ e, cd (σH e) = σ (cd e) := by
    intro e
    have : g (σH e) = σ.subtypePerm hσA (g e) := by
      simp only [σH, permCongr_apply, heA_symm]
      exact eA.symm_apply_apply _
    exact congrArg Subtype.val this
  have hαH : eA.permCongr (α.subtypePerm hαA) = dartSymm H := by
    ext1 e
    apply hcd_inj
    have : g (eA.permCongr (α.subtypePerm hαA) e) = α.subtypePerm hαA (g e) := by
      simp only [permCongr_apply, heA_symm]
      exact eA.symm_apply_apply _
    have h2 : cd (eA.permCongr (α.subtypePerm hαA) e) = α (cd e) := congrArg Subtype.val this
    rw [h2, dartSymm_apply, hcds]
    exact I.α_eq _ (hmemA e)
  refine ⟨⟨σH, ⟨fun e => ?_, fun e1 e2 h12 => ?_⟩, ?_⟩⟩
  · have h1 : r (cd (σH e)).fst = r (cd e).fst := by rw [hσH]; exact I.r_rot _
    rcases I.r_inj _ _ h1 with h | ⟨w, hw1, hw2⟩
    · exact M.eq_of_mem (hcd1 _) (h ▸ hcd1 e)
    · exact (M.eq_of_mem (hcd1 _) hw1).trans (M.eq_of_mem (hcd1 e) hw2).symm
  · have hr : r (cd e1).fst = r (cd e2).fst := hconst e1.fst _ _ (hcd1 e1) (h12 ▸ hcd1 e2)
    have hs := I.cyc _ (hmemA e1) _ (hmemA e2) hr
    have hs' : SameCycle (σ.subtypePerm hσA) (g e1) (g e2) := sameCycle_subtypePerm.2 hs
    rw [sameCycle_permCongr_iff eA, heA, heA] at hs'
    exact hs'
  · have hfin : Finite H.Dart := Finite.of_equiv _ eA
    have hle : eulerDefect σH (dartSymm H) ≤ 0 := by
      rw [← hαH, eulerDefect_permCongr, ← eulerDefect_ofSubtype,
        ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (I.fix_out x h).1),
        ofSubtype_subtypePerm _ (fun x hx => by_contra fun h => hx (I.fix_out x h).2)]
      exact hδ
    exact le_antisymm hle (eulerDefect_nonneg _ _)

theorem isPlanar_of_iso [Finite V] (hG : IsPlanar G) (e : H ≃g G) : IsPlanar H :=
  isPlanar_of_minorModel hG (MinorModel.ofIso e)

theorem IsPlanar.of_isMinor [Finite V] (hG : IsPlanar G) (h : IsMinor H G) : IsPlanar H :=
  h.elim fun M => isPlanar_of_minorModel hG M

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/Nonplanar.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} {G : SimpleGraph V}

theorem le_natCard_of_list {D : Type*} [Finite D] {P : D → Prop} (l : List D) (hl : l.Nodup)
    (hP : ∀ x ∈ l, P x) : l.length ≤ Nat.card {x // P x} := by
  classical
  have := Fintype.ofFinite D
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← List.toFinset_card_of_nodup hl]
  exact Finset.card_le_card fun x hx => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hP x (List.mem_toFinset.1 hx)

theorem card_neighbor_le_card_sameCycle [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (d : G.Dart) :
    Nat.card {u // G.Adj d.fst u} ≤ Nat.card {e // SameCycle σ d e} := by
  classical
  have := Fintype.ofFinite V
  refine Nat.card_le_card_of_injective (fun u => ⟨⟨(d.fst, u.1), u.2⟩,
    hσ.sameCycle d _ rfl⟩) fun u u' h => ?_
  have := congrArg (fun e : {e // SameCycle σ d e} => e.1.snd) h
  exact Subtype.ext this

section Faces

variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ

theorem facePerm_fst (d : G.Dart) : ((σ * dartSymm G) d).fst = d.snd := by
  simp [hσ.fst_apply]

theorem face_ne_self (d : G.Dart) : (σ * dartSymm G) d ≠ d := fun h => by
  have := facePerm_fst hσ d
  rw [h] at this
  exact d.adj.ne this

theorem face_face_ne_self [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (d : G.Dart) : (σ * dartSymm G) ((σ * dartSymm G) d) ≠ d := by
  intro h
  set e := (σ * dartSymm G) d with he
  have h1 : e.fst = d.snd := facePerm_fst hσ d
  have h2 : e.snd = d.fst := by
    have := facePerm_fst hσ e
    rw [h] at this
    exact this.symm
  have hed : e = d.symm := SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  have hfix : σ d.symm = d.symm := by
    have : (σ * dartSymm G) d = σ d.symm := rfl
    rw [← this, ← he, hed]
  have hall : ∀ u (hu : G.Adj d.snd u), (⟨(d.snd, u), hu⟩ : G.Dart) = d.symm := by
    intro u hu
    exact ((hσ.sameCycle d.symm ⟨(d.snd, u), hu⟩ rfl).eq_of_left hfix).symm
  have hnt : Nontrivial {u // G.Adj d.snd u} :=
    Finite.one_lt_card_iff_nontrivial.1 (by have := hdeg d.snd; omega)
  obtain ⟨⟨u, hu⟩, ⟨u', hu'⟩, hne⟩ := hnt.exists_pair_ne
  have k1 := hall u hu
  have k2 := hall u' hu'
  apply hne
  have := congrArg (fun e : G.Dart => e.snd) (k1.trans k2.symm)
  exact Subtype.ext this

theorem three_le_card_face [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (d : G.Dart) : 3 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self hσ hdeg d
  have n3 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  refine le_natCard_of_list [d, φ d, φ (φ d)] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))

theorem four_le_card_face [Finite V] (hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u})
    (side : V → Bool) (hside : ∀ u v, G.Adj u v → side u ≠ side v) (d : G.Dart) :
    4 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have hs : ∀ e : G.Dart, side (φ e).fst = !side e.fst := by
    intro e
    rw [facePerm_fst hσ]
    have := hside _ _ e.adj
    revert this
    cases side e.fst <;> cases side e.snd <;> simp
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self hσ hdeg d
  have n3 : φ (φ (φ d)) ≠ d := by
    intro h
    have := hs (φ (φ d))
    rw [h, hs, hs] at this
    cases side d.fst <;> simp at this
  have m1 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  have m2 : φ (φ (φ d)) ≠ φ d := face_face_ne_self hσ hdeg (φ d)
  have m3 : φ (φ (φ d)) ≠ φ (φ d) := face_ne_self hσ (φ (φ d))
  refine le_natCard_of_list [d, φ d, φ (φ d), φ (φ (φ d))] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm m1, Ne.symm m2, Ne.symm m3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2
        (sameCycle_apply_right.2 (SameCycle.refl _ _)))

end Faces

theorem one_le_numComponents {D : Type*} [Finite D] [Nonempty D] (σ α : Perm D) :
    1 ≤ numComponents σ α := by
  have : Nonempty (Quotient (compSetoid σ α)) := ⟨Quotient.mk _ (Classical.arbitrary D)⟩
  exact Nat.card_pos

theorem not_isPlanar_K5 : ¬ IsPlanar (⊤ : SimpleGraph (Fin 5)) := by
  rintro ⟨P⟩
  have h0 := P.eulerDefect_eq_zero
  have hn : Nat.card (⊤ : SimpleGraph (Fin 5)).Dart = 20 := by
    rw [Nat.card_eq_fintype_card]; decide
  have hdeg : ∀ v : Fin 5, 4 ≤ Nat.card {u // (⊤ : SimpleGraph (Fin 5)).Adj v u} := by
    intro v
    rw [Nat.card_eq_fintype_card]
    revert v
    decide
  have hα := card_dart_eq_two_mul (⊤ : SimpleGraph (Fin 5))
  have hσ : 4 * cycleCount P.rot ≤ Nat.card (⊤ : SimpleGraph (Fin 5)).Dart :=
    mul_numClasses_le _ 4 fun d =>
      (hdeg d.fst).trans (card_neighbor_le_card_sameCycle P.isRotationSystem d)
  have hφ : 3 * cycleCount (P.rot * dartSymm _) ≤ Nat.card (⊤ : SimpleGraph (Fin 5)).Dart :=
    mul_numClasses_le _ 3 fun d =>
      three_le_card_face P.isRotationSystem (fun v => le_trans (by norm_num) (hdeg v)) d
  have hne : Nonempty (⊤ : SimpleGraph (Fin 5)).Dart :=
    ⟨⟨((0 : Fin 5), (1 : Fin 5)), by decide⟩⟩
  have hK := one_le_numComponents P.rot (dartSymm (⊤ : SimpleGraph (Fin 5)))
  unfold eulerDefect at h0
  omega

theorem cliqueMinorFree_five_of_isPlanar [Finite V] (hG : IsPlanar G) : CliqueMinorFree G 5 :=
  fun ⟨M⟩ => not_isPlanar_K5 (isPlanar_of_minorModel hG M.toMinorModel)

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/Examples.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} {G : SimpleGraph V}

theorem cycleCount_eq_card_nonisolated {σ : Perm G.Dart} (hσ : IsRotationSystem G σ) :
    cycleCount σ = Nat.card {v // ∃ u, G.Adj v u} := by
  unfold cycleCount numClasses
  refine Nat.card_congr (Equiv.ofBijective (Quotient.lift
    (fun d : G.Dart => (⟨d.fst, d.snd, d.adj⟩ : {v // ∃ u, G.Adj v u})) ?_) ⟨?_, ?_⟩)
  · intro a b h
    exact Subtype.ext (r_eq_of_sameCycle (r := id) (fun z => hσ.fst_apply z) h)
  · intro p q hpq
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (hσ.sameCycle a b (congrArg Subtype.val hpq))
  · rintro ⟨v, u, h⟩
    exact ⟨Quotient.mk _ ⟨(v, u), h⟩, rfl⟩

theorem numComponents_le_one_of_connected [Finite V] {σ : Perm G.Dart}
    (hσ : IsRotationSystem G σ) (hG : G.Connected) : numComponents σ (dartSymm G) ≤ 1 := by
  classical
  have := Fintype.ofFinite V
  have key : ∀ (u v : V) (p : G.Walk u v) (d e : G.Dart), d.fst = u → e.fst = v →
      compSetoid σ (dartSymm G) d e := by
    intro u v p
    induction p with
    | nil => exact fun d e hd he =>
        compSetoid_of_sameCycle_left (hσ.sameCycle d e (hd.trans he.symm))
    | @cons a b c h p ih =>
      intro d e hd he
      let x : G.Dart := ⟨(a, b), h⟩
      have h1 : compSetoid σ (dartSymm G) d x := compSetoid_of_sameCycle_left (hσ.sameCycle d x hd)
      have h2 : compSetoid σ (dartSymm G) x x.symm := compSetoid_right _ _ x
      exact (compSetoid _ _).trans h1 ((compSetoid _ _).trans h2 (ih x.symm e rfl he))
  have hsub : Subsingleton (Quotient (compSetoid σ (dartSymm G))) := by
    constructor
    intro p q
    induction p using Quotient.inductionOn with
    | h a =>
    induction q using Quotient.inductionOn with
    | h b =>
    exact Quotient.sound (key _ _ (hG.preconnected a.fst b.fst).some a b rfl rfl)
  exact Finite.card_le_one_iff_subsingleton.2 hsub

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Frontier/PlanarDensity.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

variable {V : Type*} {G : SimpleGraph V}

section Faces

variable {σ : Perm G.Dart} (hσ : IsRotationSystem G σ)
include hσ

theorem face_face_ne_self_of_edge [Finite V]
    (hedge : ∀ d : G.Dart, 2 ≤ Nat.card {u // G.Adj d.fst u} ∨
      2 ≤ Nat.card {u // G.Adj d.snd u})
    (d : G.Dart) : (σ * dartSymm G) ((σ * dartSymm G) d) ≠ d := by
  intro h
  set e := (σ * dartSymm G) d with he
  have h1 : e.fst = d.snd := facePerm_fst hσ d
  have h2 : e.snd = d.fst := by
    have := facePerm_fst hσ e
    rw [h] at this
    exact this.symm
  have hed : e = d.symm := SimpleGraph.Dart.ext_iff _ _ |>.2 (Prod.ext h1 h2)
  have hfix1 : σ d.symm = d.symm := by
    have : (σ * dartSymm G) d = σ d.symm := rfl
    rw [← this, ← he, hed]
  have hfix2 : σ d = d := by
    have : (σ * dartSymm G) e = σ e.symm := rfl
    rw [h, hed, SimpleGraph.Dart.symm_symm] at this
    exact this.symm
  have hone : ∀ (x : G.Dart), σ x = x → Nat.card {u // G.Adj x.fst u} ≤ 1 := by
    intro x hx
    have hall : ∀ u (hu : G.Adj x.fst u), (⟨(x.fst, u), hu⟩ : G.Dart) = x := by
      intro u hu
      exact ((hσ.sameCycle x ⟨(x.fst, u), hu⟩ rfl).eq_of_left hx).symm
    refine Finite.card_le_one_iff_subsingleton.2 ⟨fun a b => ?_⟩
    have k1 := hall a.1 a.2
    have k2 := hall b.1 b.2
    exact Subtype.ext (congrArg (fun e : G.Dart => e.snd) (k1.trans k2.symm))
  have a1 := hone d hfix2
  have a2 := hone d.symm hfix1
  change Nat.card {u // G.Adj d.snd u} ≤ 1 at a2
  rcases hedge d with h | h <;> omega

theorem face_three_ne_self_of_cliqueFree (hG : G.CliqueFree 3) (d : G.Dart) :
    (σ * dartSymm G) ((σ * dartSymm G) ((σ * dartSymm G) d)) ≠ d := by
  classical
  intro h
  set φ := σ * dartSymm G
  have e1 : (φ d).fst = d.snd := facePerm_fst hσ d
  have e2 : (φ (φ d)).fst = (φ d).snd := facePerm_fst hσ (φ d)
  have e3 : d.fst = (φ (φ d)).snd := by
    have := facePerm_fst hσ (φ (φ d))
    rw [h] at this
    exact this
  have ab : G.Adj d.fst d.snd := d.adj
  have bc : G.Adj d.snd (φ d).snd := e1 ▸ (φ d).adj
  have ca : G.Adj (φ d).snd d.fst := by
    have := (φ (φ d)).adj
    rw [e2, ← e3] at this
    exact this
  apply hG {d.fst, d.snd, (φ d).snd}
  rw [SimpleGraph.is3Clique_triple_iff]
  exact ⟨ab, ca.symm, bc⟩

theorem three_le_card_face_of_edge [Finite V]
    (hedge : ∀ d : G.Dart, 2 ≤ Nat.card {u // G.Adj d.fst u} ∨
      2 ≤ Nat.card {u // G.Adj d.snd u})
    (d : G.Dart) : 3 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self_of_edge hσ hedge d
  have n3 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  refine le_natCard_of_list [d, φ d, φ (φ d)] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))

theorem four_le_card_face_of_cliqueFree [Finite V] (hG : G.CliqueFree 3)
    (hedge : ∀ d : G.Dart, 2 ≤ Nat.card {u // G.Adj d.fst u} ∨
      2 ≤ Nat.card {u // G.Adj d.snd u})
    (d : G.Dart) : 4 ≤ Nat.card {e // SameCycle (σ * dartSymm G) d e} := by
  classical
  have := Fintype.ofFinite V
  set φ := σ * dartSymm G
  have n1 : φ d ≠ d := face_ne_self hσ d
  have n2 : φ (φ d) ≠ d := face_face_ne_self_of_edge hσ hedge d
  have n3 : φ (φ (φ d)) ≠ d := face_three_ne_self_of_cliqueFree hσ hG d
  have m1 : φ (φ d) ≠ φ d := face_ne_self hσ (φ d)
  have m2 : φ (φ (φ d)) ≠ φ d := face_face_ne_self_of_edge hσ hedge (φ d)
  have m3 : φ (φ (φ d)) ≠ φ (φ d) := face_ne_self hσ (φ (φ d))
  refine le_natCard_of_list [d, φ d, φ (φ d), φ (φ (φ d))] ?_ ?_
  · simp [Ne.symm n1, Ne.symm n2, Ne.symm n3, Ne.symm m1, Ne.symm m2, Ne.symm m3]
  · intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact SameCycle.refl _ _
    · exact sameCycle_apply_right.2 (SameCycle.refl _ _)
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2 (SameCycle.refl _ _))
    · exact sameCycle_apply_right.2 (sameCycle_apply_right.2
        (sameCycle_apply_right.2 (SameCycle.refl _ _)))

end Faces
end LeanPool.K5MinorFreeChoosability
end

-- Adapted from LeanPool/K5MinorFreeChoosability/Planar/FaceApex.lean
noncomputable section
namespace LeanPool.K5MinorFreeChoosability

open Equiv Equiv.Perm

section Counting

variable {α : Type*}

theorem le_cycleCount_of_invariant [Finite α] {π : Perm α} {Q : Type*} (g : α → Q)
    (hg : ∀ x, g (π x) = g x) (hsurj : Function.Surjective g) : Nat.card Q ≤ cycleCount π := by
  unfold cycleCount numClasses
  refine Nat.card_le_card_of_surjective
    (Quotient.lift g (fun a b h => sameCycle_of_step (Setoid.ker g)
      (fun z => (hg z).symm) h)) ?_
  intro q
  obtain ⟨x, rfl⟩ := hsurj q
  exact ⟨Quotient.mk _ x, rfl⟩

theorem le_cycleCount_add_one_of_invariant [Finite α] {π : Perm α} {Q : Type*} (g : α → Q)
    (hg : ∀ x, g (π x) = g x) (q₀ : Q) (hsurj : ∀ q, q ≠ q₀ → ∃ x, g x = q) :
    Nat.card Q ≤ cycleCount π + 1 := by
  classical
  unfold cycleCount numClasses
  rw [← Finite.card_option]
  refine Nat.card_le_card_of_surjective (fun o => match o with
    | none => q₀
    | some c => Quotient.lift g (fun a b h => sameCycle_of_step (Setoid.ker g)
      (fun z => (hg z).symm) h) c) ?_
  intro q
  by_cases hq : q = q₀
  · exact ⟨none, hq.symm⟩
  · obtain ⟨x, rfl⟩ := hsurj q hq
    exact ⟨some (Quotient.mk _ x), rfl⟩

theorem numClasses_le_of_map [Finite α] {β : Type*} {s : Setoid α} {t : Setoid β}
    (h : α → β) (hst : ∀ a b, s a b → t (h a) (h b)) (hsurj : ∀ y, ∃ x, t (h x) y) :
    numClasses t ≤ numClasses s := by
  unfold numClasses
  refine Nat.card_le_card_of_surjective (Quotient.map h hst) ?_
  intro q
  induction q using Quotient.inductionOn with
  | h y =>
    obtain ⟨x, hx⟩ := hsurj y
    exact ⟨Quotient.mk _ x, Quotient.sound hx⟩

end Counting

namespace FaceApex

variable {V : Type*} {G : SimpleGraph V} (PM : PlaneMap G) (o : G.Dart)

abbrev F := {d : G.Dart // SameCycle PM.facePerm o d}

abbrev D := G.Dart ⊕ (F PM o × Bool)

variable {PM o}

theorem facePerm_symm (d : G.Dart) : PM.facePerm d.symm = PM.rot d := by
  rw [PlaneMap.facePerm_apply, SimpleGraph.Dart.symm_symm]

theorem mem_F_rot_iff (d : G.Dart) :
    SameCycle PM.facePerm o (PM.rot d) ↔ SameCycle PM.facePerm o d.symm := by
  rw [← facePerm_symm, sameCycle_apply_right]

theorem mem_F_rot_inv_symm_iff (d : G.Dart) :
    SameCycle PM.facePerm o (PM.rot⁻¹ d).symm ↔ SameCycle PM.facePerm o d := by
  rw [← sameCycle_apply_right, facePerm_symm]
  simp

variable (PM o)

def faceNext (e : F PM o) : F PM o := ⟨PM.facePerm e.1, sameCycle_apply_right.2 e.2⟩

def facePrev (e : F PM o) : F PM o :=
  ⟨PM.facePerm⁻¹ e.1, sameCycle_apply_right.1 (by simpa using e.2)⟩

theorem faceNext_facePrev (e : F PM o) : faceNext PM o (facePrev PM o e) = e :=
  Subtype.ext (by simp [faceNext, facePrev])

theorem facePrev_faceNext (e : F PM o) : facePrev PM o (faceNext PM o e) = e :=
  Subtype.ext (by simp [faceNext, facePrev])

def alphaFun : D PM o → D PM o
  | .inl d => .inl d.symm
  | .inr (e, b) => .inr (e, !b)

theorem alphaFun_involutive : Function.Involutive (alphaFun PM o) := by
  rintro (d | ⟨e, b⟩) <;> simp [alphaFun]

def alpha' : Perm (D PM o) := (alphaFun_involutive PM o).toPerm _

open Classical in

noncomputable def sigmaFun : D PM o → D PM o
  | .inl d => if h : SameCycle PM.facePerm o d.symm then
      .inr (⟨PM.rot d, (mem_F_rot_iff d).2 h⟩, true) else .inl (PM.rot d)
  | .inr (e, true) => .inl e.1
  | .inr (e, false) => .inr (facePrev PM o e, false)

open Classical in

noncomputable def sigmaInvFun : D PM o → D PM o
  | .inl d => if h : SameCycle PM.facePerm o d then .inr (⟨d, h⟩, true) else .inl (PM.rot⁻¹ d)
  | .inr (e, true) => .inl (PM.rot⁻¹ e.1)
  | .inr (e, false) => .inr (faceNext PM o e, false)

theorem sigmaInv_sigma (x : D PM o) : sigmaInvFun PM o (sigmaFun PM o x) = x := by
  rcases x with d | ⟨e, _ | _⟩
  · by_cases h : SameCycle PM.facePerm o d.symm
    · simp [sigmaFun, sigmaInvFun, h]
    · have h' : ¬ SameCycle PM.facePerm o (PM.rot d) := fun h' => h ((mem_F_rot_iff d).1 h')
      simp [sigmaFun, sigmaInvFun, h, h']
  · simp [sigmaFun, sigmaInvFun, faceNext_facePrev]
  · simp [sigmaFun, sigmaInvFun, e.2]

theorem sigma_sigmaInv (x : D PM o) : sigmaFun PM o (sigmaInvFun PM o x) = x := by
  rcases x with d | ⟨e, _ | _⟩
  · by_cases h : SameCycle PM.facePerm o d
    · simp [sigmaFun, sigmaInvFun, h]
    · have h' : ¬ SameCycle PM.facePerm o (PM.rot⁻¹ d).symm :=
        fun h' => h ((mem_F_rot_inv_symm_iff d).1 h')
      simp only [sigmaInvFun, h, ↓reduceDIte, sigmaFun, h']
      simp
  · simp [sigmaFun, sigmaInvFun, facePrev_faceNext]
  · have h : SameCycle PM.facePerm o (PM.rot⁻¹ e.1).symm := (mem_F_rot_inv_symm_iff _).2 e.2
    simp only [sigmaInvFun, sigmaFun, h, ↓reduceDIte]
    simp

noncomputable def sigma' : Perm (D PM o) :=
  ⟨sigmaFun PM o, sigmaInvFun PM o, sigmaInv_sigma PM o, sigma_sigmaInv PM o⟩

theorem sigma'_inl_of_mem {d : G.Dart} (h : SameCycle PM.facePerm o d.symm) :
    sigma' PM o (.inl d) = .inr (⟨PM.rot d, (mem_F_rot_iff d).2 h⟩, true) := by
  simp [sigma', sigmaFun, h]

theorem sigma'_inl_of_not_mem {d : G.Dart} (h : ¬ SameCycle PM.facePerm o d.symm) :
    sigma' PM o (.inl d) = .inl (PM.rot d) := by
  simp [sigma', sigmaFun, h]

@[simp] theorem sigma'_out (e : F PM o) : sigma' PM o (.inr (e, true)) = .inl e.1 := rfl

@[simp] theorem sigma'_in (e : F PM o) :
    sigma' PM o (.inr (e, false)) = .inr (facePrev PM o e, false) := rfl

@[simp] theorem alpha'_inl (d : G.Dart) : alpha' PM o (.inl d) = .inl d.symm := rfl

@[simp] theorem alpha'_inr (e : F PM o) (b : Bool) : alpha' PM o (.inr (e, b)) = .inr (e, !b) :=
  rfl

section Counts

variable [Finite V]

instance finite_dart : Finite G.Dart := by
  classical
  have := Fintype.ofFinite V
  infer_instance

theorem card_D : Nat.card (D PM o) = Nat.card G.Dart + 2 * Nat.card (F PM o) := by
  rw [Nat.card_sum, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]
  ring

theorem cycleCount_alpha'_ge :
    cycleCount (dartSymm G) + Nat.card (F PM o) ≤ cycleCount (alpha' PM o) := by
  suffices key : Nat.card (Quotient (SameCycle.setoid (dartSymm G)) ⊕ F PM o) ≤
      cycleCount (alpha' PM o) by
    rw [Nat.card_sum] at key; exact key
  refine le_cycleCount_of_invariant
    (fun x => match x with
      | .inl d => Sum.inl (Quotient.mk (SameCycle.setoid (dartSymm G)) d)
      | .inr (e, _) => Sum.inr e) (fun x => ?_) ?_
  · rcases x with d | ⟨e, b⟩
    · simp only [alpha'_inl, Sum.inl.injEq]
      apply Quotient.sound
      change SameCycle _ _ _
      exact (sameCycle_dartSymm_iff G).2 (Or.inr rfl) |>.symm
    · rfl
  · rintro (q | e)
    · induction q using Quotient.inductionOn with
      | h d => exact ⟨.inl d, rfl⟩
    · exact ⟨.inr (e, true), rfl⟩

theorem cycleCount_sigma'_ge : cycleCount PM.rot + 1 ≤ cycleCount (sigma' PM o) := by
  suffices key : Nat.card (Option (Quotient (SameCycle.setoid PM.rot))) ≤
      cycleCount (sigma' PM o) by
    rw [Finite.card_option] at key; exact key
  refine le_cycleCount_of_invariant
    (fun x => match x with
      | .inl d => some (Quotient.mk (SameCycle.setoid PM.rot) d)
      | .inr (e, true) => some (Quotient.mk (SameCycle.setoid PM.rot) e.1)
      | .inr (_, false) => none) (fun x => ?_) ?_
  · rcases x with d | ⟨e, _ | _⟩
    · by_cases h : SameCycle PM.facePerm o d.symm
      · rw [sigma'_inl_of_mem PM o h]
        simp only [Option.some.injEq]
        exact Quotient.sound (show SameCycle _ _ _ from ⟨1, by simp⟩).symm
      · rw [sigma'_inl_of_not_mem PM o h]
        simp only [Option.some.injEq]
        exact Quotient.sound (show SameCycle _ _ _ from ⟨1, by simp⟩).symm
    · rfl
    · rfl
  · rintro (_ | q)
    · exact ⟨.inr (⟨o, SameCycle.refl _ _⟩, false), rfl⟩
    · induction q using Quotient.inductionOn with
      | h d => exact ⟨.inl d, rfl⟩

omit [Finite V] in
open Classical in
theorem mul_inl (d : G.Dart) : (sigma' PM o * alpha' PM o) (.inl d) =
    if h : SameCycle PM.facePerm o d then
      .inr (⟨PM.facePerm d, sameCycle_apply_right.2 h⟩, true)
    else .inl (PM.facePerm d) := by
  rw [Perm.mul_apply, alpha'_inl]
  by_cases h : SameCycle PM.facePerm o d
  · have h' : SameCycle PM.facePerm o d.symm.symm := by simpa using h
    rw [sigma'_inl_of_mem PM o h']
    simp only [h, ↓reduceDIte]
    rfl
  · have h' : ¬ SameCycle PM.facePerm o d.symm.symm := by simpa using h
    rw [sigma'_inl_of_not_mem PM o h']
    simp only [h, ↓reduceDIte]
    rfl

theorem cycleCount_face_ge :
    cycleCount PM.facePerm + Nat.card (F PM o) ≤ cycleCount (sigma' PM o * alpha' PM o) + 1 := by
  classical
  suffices key : Nat.card (Quotient (SameCycle.setoid PM.facePerm) ⊕ F PM o) ≤
      cycleCount (sigma' PM o * alpha' PM o) + 1 by
    rw [Nat.card_sum] at key; exact key
  refine le_cycleCount_add_one_of_invariant
    (fun x => match x with
      | .inl d => if h : SameCycle PM.facePerm o d then Sum.inr ⟨d, h⟩
          else Sum.inl (Quotient.mk (SameCycle.setoid PM.facePerm) d)
      | .inr (e, true) => Sum.inr (facePrev PM o e)
      | .inr (e, false) => Sum.inr e) (fun x => ?_)
    (Sum.inl (Quotient.mk (SameCycle.setoid PM.facePerm) o)) ?_
  · rcases x with d | ⟨e, _ | _⟩
    · rw [mul_inl]
      by_cases h : SameCycle PM.facePerm o d
      · simp only [h, ↓reduceDIte]
        exact congrArg Sum.inr (Subtype.ext (by simp [facePrev]))
      · have h' : ¬ SameCycle PM.facePerm o (PM.facePerm d) := fun h' =>
          h (sameCycle_apply_right.1 h')
        simp only [h, h', ↓reduceDIte, Sum.inl.injEq]
        exact Quotient.sound (show SameCycle _ _ _ from ⟨1, by simp⟩).symm
    · simp [Perm.mul_apply, e.2]
    · simp [Perm.mul_apply]
  · rintro (q | e) hq
    · induction q using Quotient.inductionOn with
      | h d =>
        have h : ¬ SameCycle PM.facePerm o d := fun h => hq (congrArg Sum.inl
          (Quotient.sound h.symm))
        exact ⟨.inl d, by simp [h]⟩
    · exact ⟨.inr (e, false), rfl⟩

theorem numComponents_le :
    numComponents (sigma' PM o) (alpha' PM o) ≤ numComponents PM.rot (dartSymm G) := by
  refine numClasses_le_of_map (fun d => (Sum.inl d : D PM o)) (fun a b hab => ?_) ?_
  · refine compSetoid_le (Setoid.comap (fun d => (Sum.inl d : D PM o))
      (compSetoid (sigma' PM o) (alpha' PM o))) (fun z => ?_) (fun z => ?_) hab
    · rw [Setoid.comap_rel]
      by_cases h : SameCycle PM.facePerm o z.symm
      · have h1 := compSetoid_left (sigma' PM o) (alpha' PM o) (.inl z)
        rw [sigma'_inl_of_mem PM o h] at h1
        have h2 := compSetoid_left (sigma' PM o) (alpha' PM o)
          (.inr (⟨PM.rot z, (mem_F_rot_iff z).2 h⟩, true))
        rw [sigma'_out] at h2
        exact (compSetoid _ _).trans h1 h2
      · have h1 := compSetoid_left (sigma' PM o) (alpha' PM o) (.inl z)
        rw [sigma'_inl_of_not_mem PM o h] at h1
        exact h1
    · rw [Setoid.comap_rel]
      exact compSetoid_right (sigma' PM o) (alpha' PM o) (.inl z)
  · rintro (d | ⟨e, _ | _⟩)
    · exact ⟨d, (compSetoid _ _).refl _⟩
    · have h1 := compSetoid_right (sigma' PM o) (alpha' PM o) (.inr (e, false))
      have h2 := compSetoid_left (sigma' PM o) (alpha' PM o) (.inr (e, true))
      rw [alpha'_inr, Bool.not_false] at h1
      rw [sigma'_out] at h2
      exact ⟨e.1, (compSetoid _ _).symm ((compSetoid _ _).trans h1 h2)⟩
    · have h2 := compSetoid_left (sigma' PM o) (alpha' PM o) (.inr (e, true))
      rw [sigma'_out] at h2
      exact ⟨e.1, (compSetoid _ _).symm h2⟩

theorem eulerDefect_apex_le :
    eulerDefect (sigma' PM o) (alpha' PM o) ≤ eulerDefect PM.rot (dartSymm G) := by
  have h1 := card_D (PM := PM) (o := o)
  have h2 := cycleCount_alpha'_ge (PM := PM) (o := o)
  have h3 := cycleCount_sigma'_ge (PM := PM) (o := o)
  have h4 := cycleCount_face_ge (PM := PM) (o := o)
  have h5 := numComponents_le (PM := PM) (o := o)
  have h6 : cycleCount (PM.rot * dartSymm G) = cycleCount PM.facePerm := rfl
  unfold eulerDefect
  rw [h6]
  omega

end Counts

section Transport

def faceVerts : Set V := {v | ∃ e : F PM o, e.1.fst = v}

noncomputable def faceDartAt {v : V} (h : v ∈ faceVerts PM o) : F PM o := Classical.choose h

theorem faceDartAt_fst {v : V} (h : v ∈ faceVerts PM o) : (faceDartAt PM o h).1.fst = v :=
  Classical.choose_spec h

variable {PM o}

theorem mem_faceVerts (e : F PM o) : e.1.fst ∈ faceVerts PM o := ⟨e, rfl⟩

variable (PM o)

def toDart : D PM o → (apexExtend G (faceVerts PM o)).Dart
  | .inl d => ⟨(some d.fst, some d.snd), d.adj⟩
  | .inr (e, true) => ⟨(some e.1.fst, none), mem_faceVerts e⟩
  | .inr (e, false) => ⟨(none, some e.1.fst), mem_faceVerts e⟩

noncomputable def ofDart : (apexExtend G (faceVerts PM o)).Dart → D PM o
  | ⟨(some a, some b), h⟩ => .inl ⟨(a, b), h⟩
  | ⟨(some _, none), h⟩ => .inr (faceDartAt PM o h, true)
  | ⟨(none, some _), h⟩ => .inr (faceDartAt PM o h, false)
  | ⟨(none, none), h⟩ => absurd h (apexExtend_none_none)

variable {PM o}

theorem ofDart_toDart (hinj : ∀ e e' : F PM o, e.1.fst = e'.1.fst → e = e') (x : D PM o) :
    ofDart PM o (toDart PM o x) = x := by
  rcases x with d | ⟨e, _ | _⟩
  · rfl
  · exact congrArg (fun e => Sum.inr (e, false)) (hinj _ _ (faceDartAt_fst PM o _))
  · exact congrArg (fun e => Sum.inr (e, true)) (hinj _ _ (faceDartAt_fst PM o _))

theorem toDart_ofDart (y : (apexExtend G (faceVerts PM o)).Dart) :
    toDart PM o (ofDart PM o y) = y := by
  rcases y with ⟨⟨_ | a, _ | b⟩, h⟩
  · exact absurd h (apexExtend_none_none)
  · refine (SimpleGraph.Dart.ext_iff _ _).2 ?_
    exact Prod.ext rfl (congrArg some (faceDartAt_fst PM o (show b ∈ faceVerts PM o from h)))
  · refine (SimpleGraph.Dart.ext_iff _ _).2 ?_
    exact Prod.ext (congrArg some (faceDartAt_fst PM o (show a ∈ faceVerts PM o from h))) rfl
  · rfl

noncomputable def dartEquiv (hinj : ∀ e e' : F PM o, e.1.fst = e'.1.fst → e = e') :
    D PM o ≃ (apexExtend G (faceVerts PM o)).Dart :=
  ⟨toDart PM o, ofDart PM o, ofDart_toDart hinj, toDart_ofDart⟩

theorem toDart_alpha' (x : D PM o) : toDart PM o (alpha' PM o x) = (toDart PM o x).symm := by
  rcases x with d | ⟨e, _ | _⟩ <;> rfl

theorem fst_toDart_sigma' (x : D PM o) :
    (toDart PM o (sigma' PM o x)).fst = (toDart PM o x).fst := by
  rcases x with d | ⟨e, _ | _⟩
  · by_cases h : SameCycle PM.facePerm o d.symm
    · rw [sigma'_inl_of_mem PM o h]
      simp [toDart, PM.isRotationSystem.fst_apply]
    · rw [sigma'_inl_of_not_mem PM o h]
      simp [toDart, PM.isRotationSystem.fst_apply]
  · rfl
  · rfl

theorem sameCycle_sigma'_inl_rot (d : G.Dart) :
    SameCycle (sigma' PM o) (.inl d) (.inl (PM.rot d)) := by
  by_cases h : SameCycle PM.facePerm o d.symm
  · refine ⟨2, ?_⟩
    simp only [zpow_ofNat, pow_two, Perm.mul_apply]
    rw [sigma'_inl_of_mem PM o h, sigma'_out]
  · exact ⟨1, by simp [sigma'_inl_of_not_mem PM o h]⟩

theorem sameCycle_sigma'_inl_pow (d : G.Dart) (k : ℕ) :
    SameCycle (sigma' PM o) (.inl d) (.inl ((PM.rot ^ k) d)) := by
  induction k with
  | zero => exact SameCycle.refl _ _
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (sameCycle_sigma'_inl_rot _)

theorem sameCycle_sigma'_inl [Finite V] {d d' : G.Dart} (h : d.fst = d'.fst) :
    SameCycle (sigma' PM o) (.inl d) (.inl d') := by
  obtain ⟨k, hk⟩ := (PM.isRotationSystem.sameCycle d d' h).exists_nat_pow_eq
  rw [← hk]
  exact sameCycle_sigma'_inl_pow d k

theorem sameCycle_sigma'_out (e : F PM o) :
    SameCycle (sigma' PM o) (.inr (e, true)) (.inl e.1) := ⟨1, by simp⟩

theorem sameCycle_sigma'_in_next (e : F PM o) :
    SameCycle (sigma' PM o) (.inr (faceNext PM o e, false)) (.inr (e, false)) :=
  ⟨1, by simp [facePrev_faceNext]⟩

theorem faceNext_iterate_val (e : F PM o) (k : ℕ) :
    ((faceNext PM o)^[k] e).1 = (PM.facePerm ^ k) e.1 := by
  induction k generalizing e with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ', Perm.mul_apply, ← ih]
    rfl

theorem sameCycle_sigma'_in [Finite V] (e e' : F PM o) :
    SameCycle (sigma' PM o) (.inr (e, false)) (.inr (e', false)) := by
  have hk : ∀ k : ℕ, SameCycle (sigma' PM o) (.inr (e, false))
      (.inr ((faceNext PM o)^[k] e, false)) := by
    intro k
    induction k with
    | zero => exact SameCycle.refl _ _
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact ih.trans (sameCycle_sigma'_in_next _).symm
  have hF : SameCycle PM.facePerm e.1 e'.1 := e.2.symm.trans e'.2
  obtain ⟨k, hk'⟩ := hF.exists_nat_pow_eq
  have : (faceNext PM o)^[k] e = e' := Subtype.ext (by rw [faceNext_iterate_val, hk'])
  rw [← this]
  exact hk k

theorem sameCycle_sigma'_of_fst [Finite V] {x y : D PM o}
    (h : (toDart PM o x).fst = (toDart PM o y).fst) : SameCycle (sigma' PM o) x y := by
  rcases x with d | ⟨e, _ | _⟩ <;> rcases y with d' | ⟨e', _ | _⟩ <;>
    simp only [toDart, Option.some.injEq, reduceCtorEq] at h
  · exact sameCycle_sigma'_inl h
  · exact (sameCycle_sigma'_inl h).trans (sameCycle_sigma'_out e').symm
  · exact sameCycle_sigma'_in e e'
  · exact (sameCycle_sigma'_out e).trans (sameCycle_sigma'_inl h)
  · exact (sameCycle_sigma'_out e).trans ((sameCycle_sigma'_inl h).trans
      (sameCycle_sigma'_out e').symm)

end Transport

end FaceApex

open FaceApex in

theorem isPlanar_apexExtend_face {V : Type*} [Finite V] {G : SimpleGraph V} (PM : PlaneMap G) (o : G.Dart)
    (hinj : ∀ e e' : F PM o, e.1.fst = e'.1.fst → e = e') :
    IsPlanar (apexExtend G (faceVerts PM o)) := by
  set E := dartEquiv hinj with hE
  have hα : dartSymm (apexExtend G (faceVerts PM o)) = E.permCongr (alpha' PM o) := by
    refine Equiv.ext fun y => ?_
    obtain ⟨x, rfl⟩ := E.surjective y
    rw [dartSymm_apply, permCongr_apply, symm_apply_apply]
    exact (toDart_alpha' x).symm
  refine ⟨⟨E.permCongr (sigma' PM o), ⟨fun y => ?_, fun y y' hyy' => ?_⟩, ?_⟩⟩
  · obtain ⟨x, rfl⟩ := E.surjective y
    simp only [permCongr_apply, symm_apply_apply]
    exact fst_toDart_sigma' x
  · obtain ⟨x, rfl⟩ := E.surjective y
    obtain ⟨x', rfl⟩ := E.surjective y'
    exact (sameCycle_permCongr_iff E (sigma' PM o) x x').1 (sameCycle_sigma'_of_fst hyy')
  · rw [hα, eulerDefect_permCongr]
    exact le_antisymm ((eulerDefect_apex_le (PM := PM) (o := o)).trans PM.eulerDefect_eq_zero.le)
      (eulerDefect_nonneg _ _)

end LeanPool.K5MinorFreeChoosability
end

-- Adapted from Grotzsch/Ore.lean
noncomputable section
open Classical Finset

namespace Grotzsch

def eIn {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) : ℕ :=
  (G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ R).card

def pot {V : Type*} [Fintype V] (G : SimpleGraph V) (R : Finset V) : ℤ :=
  5 * (R.card : ℤ) - 3 * (eIn G R : ℤ)

structure IsCritical4 {V : Type*} (G : SimpleGraph V) : Prop where
  not_colorable : ¬ G.Colorable 3
  vertex : ∀ v, (G.induce {w | w ≠ v}).Colorable 3
  edge : ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).Colorable 3

def SmallColorable (N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < N →
    (∀ R : Finset W, R.Nonempty → 2 < pot H R) → H.Colorable 3

def SmallCritical (N : ℕ) : Prop :=
  ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < N → ¬ H.Colorable 3 →
    ∃ S : Finset W, S.Nonempty ∧ pot H S ≤ 2 ∧ ¬ (H.induce (S : Set W)).Colorable 3

structure MinCounter {V : Type} [Fintype V] (G : SimpleGraph V) : Prop where
  crit : IsCritical4 G
  big : 2 < pot G univ
  small : SmallCritical (Fintype.card V)

theorem exists_critical_subgraph {W : Type} [Fintype W] (H : SimpleGraph W)
    (h : ¬ H.Colorable 3) :
    ∃ (S : Finset W) (H' : SimpleGraph S), (∀ a b, H'.Adj a b → H.Adj a b) ∧ IsCritical4 H' := by
  have hex : ∃ n, ∃ (S : Finset W) (H' : SimpleGraph S), (∀ a b, H'.Adj a b → H.Adj a b) ∧
      ¬ H'.Colorable 3 ∧ S.card + H'.edgeSet.ncard = n := by
    refine ⟨_, univ, H.comap Subtype.val, fun a b h => h, ?_, rfl⟩
    rintro ⟨c⟩
    exact h ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v, mem_univ v⟩) (fun {a b} hab => c.valid hab)⟩
  obtain ⟨S, H', hsub, hnc, hn⟩ := Nat.find_spec hex
  have hmin : ∀ (S2 : Finset W) (H2 : SimpleGraph S2), (∀ a b, H2.Adj a b → H.Adj a b) →
      S2.card + H2.edgeSet.ncard < S.card + H'.edgeSet.ncard → H2.Colorable 3 := by
    intro S2 H2 hs hlt
    by_contra hc
    exact Nat.find_min hex (hn ▸ hlt) ⟨S2, H2, hs, hc, rfl⟩
  refine ⟨S, H', hsub, hnc, ?_, ?_⟩
  · intro v
    let f : (S.erase v.1) → S := fun w => ⟨w.1, mem_of_mem_erase w.2⟩
    have hf : Function.Injective f := fun a b hab =>
      Subtype.ext (congrArg Subtype.val hab :)
    have hlt : (S.erase v.1).card + (H'.comap f).edgeSet.ncard <
        S.card + H'.edgeSet.ncard := by
      have h1 := card_erase_of_mem v.2
      have h2 : 0 < S.card := card_pos.2 ⟨v.1, v.2⟩
      have h3 : (H'.comap f).edgeSet.ncard ≤ H'.edgeSet.ncard := by
        apply Set.ncard_le_ncard_of_injOn (Sym2.map f)
        · intro e he
          induction e using Sym2.ind with
          | _ a b => exact he
        · exact (Sym2.map.injective hf).injOn
      omega
    obtain ⟨c⟩ := hmin _ (H'.comap f) (fun a b hab => hsub _ _ hab) hlt
    exact ⟨SimpleGraph.Coloring.mk
      (fun w => c ⟨w.1.1, mem_erase.2 ⟨fun h => w.2 (Subtype.ext h), w.1.2⟩⟩)
      (fun {a b} hab => c.valid hab)⟩
  · intro e he
    apply hmin S (H'.deleteEdges {e})
      (fun a b hab => hsub a b (SimpleGraph.deleteEdges_adj.1 hab).1)
    have : (H'.deleteEdges {e}).edgeSet.ncard < H'.edgeSet.ncard := by
      apply Set.ncard_lt_ncard _ (Set.toFinite _)
      rw [SimpleGraph.edgeSet_deleteEdges]
      exact Set.sdiff_singleton_ssubset.2 he
    omega

theorem IsCritical4.three_le_degree {V : Type} [Fintype V] {G : SimpleGraph V}
    (h : IsCritical4 G) (v : V) : 3 ≤ G.degree v := by
  by_contra hlt
  push Not at hlt
  obtain ⟨c⟩ := h.vertex v
  set S : Finset (Fin 3) :=
    (G.neighborFinset v).image fun w => if hw : w = v then 0 else c ⟨w, hw⟩ with hS
  have hcard : S.card < (univ : Finset (Fin 3)).card := by
    calc S.card ≤ (G.neighborFinset v).card := card_image_le
      _ = G.degree v := SimpleGraph.card_neighborFinset_eq_degree G v
      _ < 3 := hlt
      _ = _ := by simp
  obtain ⟨a, -, ha⟩ := exists_mem_notMem_of_card_lt_card hcard
  apply h.not_colorable
  refine ⟨SimpleGraph.Coloring.mk (fun w => if hw : w = v then a else c ⟨w, hw⟩) ?_⟩
  intro x y hxy
  by_cases hx : x = v <;> by_cases hy : y = v
  · subst hx; subst hy; exact absurd hxy G.irrefl
  · subst hx
    simp only [hy, ↓reduceDIte]
    intro hc
    apply ha
    rw [hS, mem_image]
    exact ⟨y, (SimpleGraph.mem_neighborFinset _ _ _).2 hxy, by simp [hy, hc]⟩
  · subst hy
    simp only [hx, ↓reduceDIte]
    intro hc
    apply ha
    rw [hS, mem_image]
    exact ⟨x, (SimpleGraph.mem_neighborFinset _ _ _).2 hxy.symm, by simp [hx, hc]⟩
  · simp only [hx, hy, ↓reduceDIte]
    exact c.valid (by simpa using hxy)

theorem smallCritical_of_minimal (N : ℕ)
    (ih : ∀ (W : Type) [Fintype W] (H : SimpleGraph W), Fintype.card W < N →
      IsCritical4 H → pot H univ ≤ 2) :
    SmallCritical N := by
  intro W _ H hW hcol
  obtain ⟨S, H', hsub, hcrit⟩ := exists_critical_subgraph H hcol
  have hS : Fintype.card S < N :=
    lt_of_le_of_lt (by rw [Fintype.card_coe]; exact card_le_univ S) hW
  have hpot := ih S H' hS hcrit
  have hle : eIn H' univ ≤ eIn H S := by
    have hE' : eIn H' univ = #H'.edgeFinset := by
      unfold eIn; congr 1; ext e; simp
    rw [hE']
    unfold eIn
    apply card_le_card_of_injOn (Sym2.map Subtype.val)
    · intro e he
      induction e using Sym2.ind with
      | _ a b =>
      simp only [coe_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
        mem_coe] at he ⊢
      refine ⟨hsub a b he, ?_⟩
      intro v hv
      rw [Sym2.mem_map] at hv
      obtain ⟨u, -, rfl⟩ := hv
      exact u.2
    · intro e1 _ e2 _ h
      exact Sym2.map.injective Subtype.val_injective h
  refine ⟨S, ?_, ?_, ?_⟩
  · by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    subst hne
    apply hcrit.not_colorable
    exact ⟨SimpleGraph.Coloring.mk (fun v => (notMem_empty v.1 v.2).elim)
      (fun {v} => (notMem_empty v.1 v.2).elim)⟩
  · unfold pot at hpot ⊢
    rw [card_univ, Fintype.card_coe] at hpot
    omega
  · rintro ⟨c⟩
    apply hcrit.not_colorable
    exact ⟨SimpleGraph.Coloring.mk (fun v => c ⟨v.1, v.2⟩)
      (fun {a b} h => c.valid (by simpa using hsub a b h))⟩

theorem SmallCritical.smallColorable {N : ℕ} (h : SmallCritical N) : SmallColorable N := by
  intro W _ H hW hpot
  by_contra hcol
  obtain ⟨S, hS, hpotS, -⟩ := h W H hW hcol
  have := hpot S hS
  omega

section Claims

variable {V : Type} [Fintype V] {G : SimpleGraph V}

private def t2_cross {α : Type*} (G : SimpleGraph α) (S R : Finset α) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ R, if G.Adj a b then 1 else 0

private lemma t2_sum_four {V : Type*} {M : Type*} [AddCommMonoid M]
    (x y z a : V) (hxy : x ≠ y) (hxz : x ≠ z) (hxa : x ≠ a)
    (hyz : y ≠ z) (hya : y ≠ a) (hza : z ≠ a) (f : V → M) :
    (∑ u ∈ ({x, y, z, a} : Finset V), f u) = f x + f y + f z + f a := by
  rw [sum_insert (by simp [hxy, hxz, hxa])]
  rw [sum_insert (by simp [hyz, hya])]
  rw [sum_insert (by simp [hza])]
  rw [sum_singleton]
  simp [add_assoc]

private lemma t2_two_eIn {W : Type*} [Fintype W] (G : SimpleGraph W) (R : Finset W) :
    2 * eIn G R = t2_cross G R R := by
  have h1 : t2_cross G R R = #((R ×ˢ R).filter fun p => G.Adj p.1 p.2) := by
    rw [card_filter, sum_product]; rfl
  rw [h1, card_eq_sum_card_fiberwise (f := fun p => s(p.1, p.2))
    (t := G.edgeFinset.filter fun e => ∀ v ∈ e, v ∈ R)]
  · rw [eIn, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_congr rfl fun e he => ?_
    induction e using Sym2.ind with
    | _ a b =>
    simp only [mem_filter, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Sym2.mem_iff,
      forall_eq_or_imp, forall_eq] at he
    obtain ⟨he, ha, hb⟩ := he
    have : ({x ∈ (R ×ˢ R).filter (fun p => G.Adj p.1 p.2) | s(x.1, x.2) = s(a, b)}) =
        {(a, b), (b, a)} := by
      ext ⟨x, y⟩
      simp only [mem_filter, mem_product, Sym2.eq_iff, mem_insert, mem_singleton,
        Prod.mk.injEq]
      constructor
      · rintro ⟨-, h⟩; exact h
      · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
        · exact ⟨⟨⟨ha, hb⟩, he⟩, Or.inl ⟨rfl, rfl⟩⟩
        · exact ⟨⟨⟨hb, ha⟩, he.symm⟩, Or.inr ⟨rfl, rfl⟩⟩
    rw [this, card_pair]
    intro h
    simp only [Prod.mk.injEq] at h
    exact G.ne_of_adj he h.1
  · intro p hp
    simp only [coe_filter, mem_product] at hp
    simp only [coe_filter, SimpleGraph.mem_edgeFinset]
    refine ⟨hp.2, fun v hv => ?_⟩
    rcases Sym2.mem_iff.1 hv with rfl | rfl
    exacts [hp.1.1, hp.1.2]

private lemma t2_two_pot {W : Type*} [Fintype W] (G : SimpleGraph W) (R : Finset W) :
    2 * pot G R = 10 * (R.card : ℤ) - 3 * (t2_cross G R R : ℤ) := by
  rw [pot, ← t2_two_eIn]; push_cast; linarith

private lemma t2_cross_union {α : Type*} [DecidableEq α] (G : SimpleGraph α) (S R : Finset α)
    (h : Disjoint S R) :
    t2_cross G (S ∪ R) (S ∪ R) = t2_cross G S S + t2_cross G R R + 2 * t2_cross G S R := by
  have hc : t2_cross G R S = t2_cross G S R := by
    unfold t2_cross; rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      simp only [G.adj_comm]
  unfold t2_cross at *
  simp only [sum_union h]
  rw [sum_add_distrib, sum_add_distrib, hc]; omega

private lemma t2_cross_map {α β : Type*} (H : SimpleGraph α) (G : SimpleGraph β) (f g : α ↪ β)
    (hf : ∀ a b, H.Adj a b ↔ G.Adj (f a) (g b)) (S R : Finset α) :
    t2_cross H S R = t2_cross G (S.map f) (R.map g) := by
  unfold t2_cross
  simp only [sum_map, hf]

private lemma t2_cross_top {α : Type*} (S : Finset α) :
    t2_cross (⊤ : SimpleGraph α) S S = S.card * (S.card - 1) := by
  unfold t2_cross
  refine sum_const_nat fun a ha => ?_
  simp only [SimpleGraph.top_adj, ← card_filter]
  rw [filter_ne, card_erase_of_mem ha]

private lemma t2_cross_le_top {α : Type*} (G : SimpleGraph α) (S : Finset α) :
    t2_cross G S S ≤ S.card * (S.card - 1) := by
  rw [← t2_cross_top]
  exact sum_le_sum fun a _ => sum_le_sum fun b _ => by
    by_cases h : G.Adj a b
    · simp [h, G.ne_of_adj h]
    · simp [h]

private lemma t2_pot_small {W : Type*} [Fintype W] (G : SimpleGraph W) (R : Finset W) :
    (R.card = 2 → 7 ≤ pot G R) ∧ (R.card = 3 → 6 ≤ pot G R) := by
  have h := t2_two_pot G R
  have h' := t2_cross_le_top G R
  constructor
  · intro h2; rw [h2] at h h'; norm_num at h'; omega
  · intro h3; rw [h3] at h h'; norm_num at h'; omega

private def t2_Y (G : SimpleGraph V) (R : Finset V) (phi : V → Fin 3) :
    SimpleGraph ({v // v ∉ R} ⊕ Fin 3) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inr i, .inr j => i ≠ j
    | .inl a, .inr i => ∃ w ∈ R, G.Adj a w ∧ phi w = i
    | .inr i, .inl a => ∃ w ∈ R, G.Adj a w ∧ phi w = i
  symm := ⟨fun x y h => by
    cases x <;> cases y <;> simp_all [G.adj_comm, eq_comm]⟩
  loopless := ⟨fun x h => by
    cases x <;> simp_all⟩

omit [Fintype V] in

private lemma t2_Y_not_colorable (hc : ¬ G.Colorable 3) (R : Finset V) (phi : V → Fin 3)
    (hphi : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → phi u ≠ phi v) : ¬ (t2_Y G R phi).Colorable 3 := by
  rintro ⟨c⟩
  have hσ : Function.Injective fun i => c (.inr i) := by
    intro i j h
    by_contra hij
    exact c.valid (show (t2_Y G R phi).Adj (.inr i) (.inr j) from hij) h
  apply hc
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if h : v ∈ R then c (.inr (phi v)) else c (.inl ⟨v, h⟩)) ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, ↓reduceDIte]
  · exact fun h => hphi u hu v hv huv (hσ h)
  · exact fun h => c.valid (show (t2_Y G R phi).Adj (.inr (phi u)) (.inl ⟨v, hv⟩) from
      ⟨u, hu, huv.symm, rfl⟩) h
  · exact fun h => c.valid (show (t2_Y G R phi).Adj (.inl ⟨u, hu⟩) (.inr (phi v)) from
      ⟨v, hv, huv, rfl⟩) h
  · exact c.valid (show (t2_Y G R phi).Adj (.inl ⟨u, hu⟩) (.inl ⟨v, hv⟩) from huv)

private lemma t2_core (hG : MinCounter G) (R : Finset V) (hR : R ≠ univ) (h4 : 4 ≤ R.card)
    (phi : V → Fin 3) (hphi : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → phi u ≠ phi v) :
    ∃ (A : Finset V) (B : Finset (Fin 3)), Disjoint A R ∧ B.Nonempty ∧
      pot G (A ∪ R) + 3 * ((∑ a ∈ A, ∑ w ∈ R,
        if G.Adj a w ∧ phi w ∉ B then 1 else 0 : ℕ) : ℤ) + 5 ≤ 2 + pot G R ∧
      (2 ≤ B.card → pot G (A ∪ R) + 6 ≤ 2 + pot G R) := by
  obtain ⟨z0, hz0⟩ : ∃ z, z ∉ R := by
    by_contra h; push Not at h; exact hR (eq_univ_of_forall h)
  obtain ⟨r0, hr0⟩ : R.Nonempty := card_pos.1 (by omega)
  set Y := t2_Y G R phi with hY
  have hcard : Fintype.card ({v // v ∉ R} ⊕ Fin 3) < Fintype.card V := by
    have := card_le_univ R
    simp only [Fintype.card_sum, Fintype.card_fin]
    rw [Fintype.card_subtype_compl, Fintype.card_coe]
    omega
  obtain ⟨S, hSne, hSpot, hScol⟩ :=
    hG.small _ Y hcard (t2_Y_not_colorable hG.crit.not_colorable R phi hphi)
  set A0 : Finset {v // v ∉ R} := S.preimage Sum.inl Sum.inl_injective.injOn
  set B : Finset (Fin 3) := S.preimage Sum.inr Sum.inr_injective.injOn
  let eL : {v // v ∉ R} ↪ ({v // v ∉ R} ⊕ Fin 3) := ⟨Sum.inl, Sum.inl_injective⟩
  let eR : Fin 3 ↪ ({v // v ∉ R} ⊕ Fin 3) := ⟨Sum.inr, Sum.inr_injective⟩
  let eV : {v // v ∉ R} ↪ V := Function.Embedding.subtype _
  have hS : S = A0.map eL ∪ B.map eR := by
    ext x; cases x <;> simp [A0, B, eL, eR]
  have hdisjS : Disjoint (A0.map eL) (B.map eR) := by
    rw [disjoint_left]
    intro x hx hx'
    simp only [mem_map] at hx hx'
    obtain ⟨a, _, rfl⟩ := hx
    obtain ⟨i, _, h⟩ := hx'
    cases h
  set A := A0.map eV with hA
  have hdisj : Disjoint A R := by
    rw [disjoint_left]
    intro x hx
    simp only [hA, mem_map] at hx
    obtain ⟨a, _, rfl⟩ := hx
    exact a.2
  have hBne : B.Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hB
    apply hScol
    obtain ⟨c⟩ := hG.crit.vertex r0
    let f : ({v // v ∉ R} ⊕ Fin 3) → V := Sum.elim Subtype.val (fun _ => z0)
    have hf : ∀ x, f x ≠ r0 := by
      intro x
      cases x with
      | inl a => exact show a.1 ≠ r0 from fun h => a.2 (h ▸ hr0)
      | inr i => exact show z0 ≠ r0 from fun h => hz0 (h ▸ hr0)
    refine ⟨SimpleGraph.Coloring.mk (fun x => c ⟨f x.1, hf x.1⟩) ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    rw [mem_coe, hS, hB, map_empty, union_empty, mem_map] at hx hy
    obtain ⟨a, -, rfl⟩ := hx
    obtain ⟨b, -, rfl⟩ := hy
    exact c.valid (show G.Adj a b from hxy)
  set cY := t2_cross Y (A0.map eL) (B.map eR)
  set cin := ∑ a ∈ A, ∑ w ∈ R, if G.Adj a w ∧ phi w ∈ B then 1 else 0
  set cout := ∑ a ∈ A, ∑ w ∈ R, if G.Adj a w ∧ phi w ∉ B then 1 else 0
  have h1 : S.card = A0.card + B.card := by
    rw [hS, card_union_of_disjoint hdisjS, card_map, card_map]
  have h2 : t2_cross Y S S = t2_cross Y (A0.map eL) (A0.map eL) +
      t2_cross Y (B.map eR) (B.map eR) + 2 * cY := by
    rw [hS]; exact t2_cross_union _ _ _ hdisjS
  have h3 : t2_cross Y (A0.map eL) (A0.map eL) = t2_cross G A A := by
    rw [← t2_cross_map (G.comap eV) Y eL eL (fun a b => Iff.rfl),
      t2_cross_map (G.comap eV) G eV eV (fun a b => Iff.rfl)]
  have h4' : t2_cross Y (B.map eR) (B.map eR) = B.card * (B.card - 1) := by
    rw [← t2_cross_map ⊤ Y eR eR (fun a b => Iff.rfl), t2_cross_top]
  have h5 : cY ≤ cin := by
    simp only [cY, cin, t2_cross, hA, sum_map]
    refine sum_le_sum fun a _ => ?_
    calc (∑ i ∈ B, if Y.Adj (eL a) (eR i) then 1 else 0)
        ≤ ∑ i ∈ B, ∑ w ∈ R, if G.Adj (eV a) w ∧ phi w = i then 1 else 0 := by
          refine sum_le_sum fun i _ => ?_
          split_ifs with h
          · obtain ⟨w, hw, hadj, rfl⟩ := h
            refine le_trans ?_ (single_le_sum (f := fun x => if G.Adj (eV a) x ∧ phi x = phi w
              then 1 else 0) (fun _ _ => Nat.zero_le _) hw)
            rw [if_pos (show G.Adj (eV a) w ∧ phi w = phi w from ⟨hadj, rfl⟩)]
          · exact Nat.zero_le _
      _ = ∑ w ∈ R, ∑ i ∈ B, if G.Adj (eV a) w ∧ phi w = i then 1 else 0 := sum_comm
      _ = _ := sum_congr rfl fun w _ => by
          by_cases hadj : G.Adj (eV a) w <;> simp [hadj, sum_ite_eq]
  have hsplit : t2_cross G A R = cin + cout := by
    simp only [cin, cout, t2_cross]
    rw [← sum_add_distrib]
    refine sum_congr rfl fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun w _ => ?_
    by_cases ha : G.Adj a w <;> by_cases hb : phi w ∈ B <;> simp [ha, hb]
  have hT := t2_two_pot G (A ∪ R)
  rw [card_union_of_disjoint hdisj, t2_cross_union _ _ _ hdisj, hsplit] at hT
  have hRp := t2_two_pot G R
  have hYp := t2_two_pot Y S
  rw [h1, h2, h3, h4'] at hYp
  have hAc : A.card = A0.card := card_map _
  have hBle : B.card ≤ 3 := (card_le_univ B).trans (by simp)
  have hB1 : 1 ≤ B.card := card_pos.2 hBne
  have hTZ : 2 * pot G (A ∪ R) =
      10 * (A.card : ℤ) + 10 * (R.card : ℤ) - 3 * (t2_cross G A A : ℤ)
        - 3 * (t2_cross G R R : ℤ) - 6 * (cin : ℤ) - 6 * (cout : ℤ) := by
    have h := hT
    push_cast at h
    linarith
  have hRpZ : 2 * pot G R = 10 * (R.card : ℤ) - 3 * (t2_cross G R R : ℤ) := by
    exact hRp
  have hsub : 2 * pot G (A ∪ R) - 2 * pot G R =
      10 * (A.card : ℤ) - 3 * (t2_cross G A A : ℤ) -
        6 * (cin : ℤ) - 6 * (cout : ℤ) := by
    linarith
  have h5Z : (cY : ℤ) ≤ (cin : ℤ) := by exact_mod_cast h5
  have hcout0 : (0 : ℤ) ≤ (cout : ℤ) := by exact_mod_cast Nat.zero_le cout
  have hleY : 2 * pot Y S ≤ 4 := by omega
  have key : ∀ k : ℕ, B.card = k → 1 ≤ k → k ≤ 3 →
      (pot G (A ∪ R) + 3 * (cout : ℤ) + 5 ≤ 2 + pot G R) ∧
      (2 ≤ k → pot G (A ∪ R) + 6 ≤ 2 + pot G R) := by
    intro k hk hk1 hk3
    rw [hk, ← hAc] at hYp
    push_cast at hYp
    rcases (by omega : k = 1 ∨ k = 2 ∨ k = 3) with rfl | rfl | rfl
    · norm_num at hYp
      constructor
      · linarith
      · intro hk2; omega
    · norm_num at hYp
      constructor
      · linarith
      · intro _
        linarith
    · norm_num at hYp
      constructor
      · linarith
      · intro _
        linarith
  refine ⟨A, B, hdisj, hBne, ?_, ?_⟩
  · exact (key B.card rfl hB1 hBle).1
  · exact (key B.card rfl hB1 hBle).2

theorem MinCounter.claim9 (hG : MinCounter G) (R : Finset V) (hR : R ≠ univ)
    (h2 : 2 ≤ R.card) : 6 ≤ pot G R := by
  by_contra hlt
  push Not at hlt
  set P := (univ : Finset (Finset V)).filter fun S => S ≠ univ ∧ 2 ≤ S.card with hP
  have hRP : R ∈ P := mem_filter.2 ⟨mem_univ _, hR, h2⟩
  obtain ⟨R0, hR0P, hmin⟩ := exists_min_image P (pot G) ⟨R, hRP⟩
  obtain ⟨-, hR0, h20⟩ := mem_filter.1 hR0P
  have hle : pot G R0 ≤ 5 := (hmin R hRP).trans (by omega)
  have h40 : 4 ≤ R0.card := by
    have hs := t2_pot_small G R0
    by_contra h
    push Not at h
    rcases (by omega : R0.card = 2 ∨ R0.card = 3) with h' | h'
    · have := hs.1 h'; omega
    · have := hs.2 h'; omega
  obtain ⟨v0, hv0⟩ : ∃ v, v ∉ R0 := by
    by_contra h; push Not at h; exact hR0 (eq_univ_of_forall h)
  obtain ⟨c⟩ := hG.crit.vertex v0
  let phi : V → Fin 3 := fun v => if h : v ≠ v0 then c ⟨v, h⟩ else 0
  have hphi : ∀ u ∈ R0, ∀ v ∈ R0, G.Adj u v → phi u ≠ phi v := by
    intro u hu v hv huv
    have hu' : u ≠ v0 := fun h => hv0 (h ▸ hu)
    have hv' : v ≠ v0 := fun h => hv0 (h ▸ hv)
    simp only [phi, hu', hv', ne_eq, not_false_eq_true, ↓reduceDIte]
    exact c.valid (show G.Adj u v from huv)
  obtain ⟨A, B, -, -, hpot, -⟩ := t2_core hG R0 hR0 h40 phi hphi
  by_cases hT : A ∪ R0 = univ
  · have := hG.big
    rw [hT] at hpot
    omega
  · have := hmin (A ∪ R0)
      (mem_filter.2 ⟨mem_univ _, hT, le_trans h20 (card_le_card subset_union_right)⟩)
    omega

private lemma t2_colorable_of_cut (hc : IsCritical4 G) (R : Finset V) (hR : R ≠ univ)
    (u1 r : V) (hu1 : u1 ∈ R) (hr : r ∈ R) (hru : r ≠ u1)
    (hcut : ∀ u ∈ R, ∀ z ∉ R, G.Adj u z → u = u1) : G.Colorable 3 := by
  obtain ⟨v0, hv0⟩ : ∃ v, v ∉ R := by
    by_contra h; push Not at h; exact hR (eq_univ_of_forall h)
  obtain ⟨c1⟩ := hc.vertex v0
  obtain ⟨c2⟩ := hc.vertex r
  let phi : V → Fin 3 := fun v => if h : v ≠ v0 then c1 ⟨v, h⟩ else 0
  let psi : V → Fin 3 := fun v => if h : v ≠ r then c2 ⟨v, h⟩ else 0
  have key1 : ∀ u ∈ R, ∀ v ∈ R, G.Adj u v → phi u ≠ phi v := by
    intro u hu v hv huv
    have hu' : u ≠ v0 := fun h => hv0 (h ▸ hu)
    have hv' : v ≠ v0 := fun h => hv0 (h ▸ hv)
    simp only [phi, hu', hv', ne_eq, not_false_eq_true, ↓reduceDIte]
    exact c1.valid (show G.Adj u v from huv)
  have key2 : ∀ u v, u ≠ r → v ≠ r → G.Adj u v → psi u ≠ psi v := by
    intro u v hu' hv' huv
    simp only [psi, hu', hv', ne_eq, not_false_eq_true, ↓reduceDIte]
    exact c2.valid (show G.Adj u v from huv)
  let σ := Equiv.swap (psi u1) (phi u1)
  have hσ : σ (psi u1) = phi u1 := Equiv.swap_apply_left _ _
  have hu1r : u1 ≠ r := Ne.symm hru
  refine ⟨SimpleGraph.Coloring.mk (fun v => if v ∈ R then phi v else σ (psi v)) ?_⟩
  intro u v huv
  by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, ↓reduceIte]
  · exact key1 u hu v hv huv
  · obtain rfl := hcut u hu v hv huv
    rw [← hσ]
    exact fun h => key2 u v hu1r (fun h' => hv (h' ▸ hr)) huv (σ.injective h)
  · obtain rfl := hcut v hv u hu huv.symm
    rw [← hσ]
    exact fun h => key2 u v (fun h' => hu (h' ▸ hr)) hu1r huv (σ.injective h)
  · exact fun h => key2 u v (fun h' => hu (h' ▸ hr)) (fun h' => hv (h' ▸ hr)) huv
      (σ.injective h)

private lemma t2_boundary (hc : IsCritical4 G) (R : Finset V) (hR : R ≠ univ)
    (h2 : 2 ≤ R.card) :
    ∃ u1 ∈ R, ∃ u2 ∈ R, u1 ≠ u2 ∧ (∃ z ∉ R, G.Adj u1 z) ∧ (∃ z ∉ R, G.Adj u2 z) := by
  by_cases hb : ∃ u ∈ R, ∃ z ∉ R, G.Adj u z
  · obtain ⟨u1, hu1, z1, hz1, h1⟩ := hb
    obtain ⟨r, hr, hru⟩ := exists_mem_ne (by omega : 1 < R.card) u1
    by_contra hno
    apply hc.not_colorable
    refine t2_colorable_of_cut hc R hR u1 r hu1 hr hru ?_
    intro u hu z hz huz
    by_contra hne
    exact hno ⟨u, hu, u1, hu1, hne, ⟨z, hz, huz⟩, ⟨z1, hz1, h1⟩⟩
  · exfalso
    obtain ⟨u1, hu1⟩ : R.Nonempty := card_pos.1 (by omega)
    obtain ⟨r, hr, hru⟩ := exists_mem_ne (by omega : 1 < R.card) u1
    apply hc.not_colorable
    refine t2_colorable_of_cut hc R hR u1 r hu1 hr hru ?_
    intro u hu z hz huz
    exact absurd ⟨u, hu, z, hz, huz⟩ hb

private lemma t2_color_plus_edge (hG : MinCounter G) (R : Finset V) (hR : R ≠ univ)
    (u1 u2 : V) (hu1 : u1 ∈ R) (hu2 : u2 ∈ R) (hne : u1 ≠ u2) :
    ∃ phi : V → Fin 3, (∀ u ∈ R, ∀ v ∈ R, G.Adj u v → phi u ≠ phi v) ∧ phi u1 ≠ phi u2 := by
  let a1 : R := ⟨u1, hu1⟩
  let a2 : R := ⟨u2, hu2⟩
  let eV : R ↪ V := Function.Embedding.subtype _
  let H : SimpleGraph R := SimpleGraph.fromRel fun a b => G.Adj a b ∨ (a = a1 ∧ b = a2)
  have hHadj : ∀ a b, H.Adj a b ↔
      a ≠ b ∧ ((G.Adj a b ∨ (a = a1 ∧ b = a2)) ∨ (G.Adj b a ∨ (b = a1 ∧ a = a2))) :=
    fun a b => SimpleGraph.fromRel_adj _ _ _
  have hcardR : Fintype.card R < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card (ssubset_univ_iff.2 hR)
  have hcol : H.Colorable 3 := by
    refine hG.small.smallColorable R H hcardR fun U hU => ?_
    have hp := t2_two_pot H U
    rcases (by have := card_pos.2 hU; omega : U.card = 1 ∨ 2 ≤ U.card) with h1 | h2'
    · obtain ⟨a, rfl⟩ := card_eq_one.1 h1
      have : t2_cross H {a} {a} = 0 := by simp [t2_cross]
      rw [this, h1] at hp
      omega
    · have hU' : U.map eV ≠ univ := by
        intro h
        apply hR
        refine eq_univ_of_forall fun v => ?_
        have : v ∈ U.map eV := h ▸ mem_univ v
        obtain ⟨b, -, rfl⟩ := mem_map.1 this
        exact b.2
      have h9 := hG.claim9 (U.map eV) hU' (by rw [card_map]; exact h2')
      have hpG := t2_two_pot G (U.map eV)
      rw [card_map, ← t2_cross_map (G.comap eV) G eV eV (fun _ _ => Iff.rfl)] at hpG
      have hpair : ∀ x y : R, (∑ a ∈ U, ∑ b ∈ U, if a = x ∧ b = y then 1 else 0) ≤ 1 := by
        intro x y
        calc (∑ a ∈ U, ∑ b ∈ U, if a = x ∧ b = y then 1 else 0)
            ≤ ∑ a ∈ U, if a = x then 1 else 0 := sum_le_sum fun a _ => by
              by_cases ha : a = x
              · simp only [ha, true_and, ↓reduceIte]
                rw [sum_ite_eq']
                split_ifs <;> omega
              · simp [ha]
          _ ≤ 1 := by
              rw [sum_ite_eq']
              split_ifs <;> omega
      have hle : t2_cross H U U ≤ t2_cross (G.comap eV) U U +
          (∑ a ∈ U, ∑ b ∈ U, if a = a1 ∧ b = a2 then 1 else 0) +
          (∑ a ∈ U, ∑ b ∈ U, if a = a2 ∧ b = a1 then 1 else 0) := by
        simp only [t2_cross, ← sum_add_distrib]
        refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
        by_cases hab : H.Adj a b
        · rw [if_pos hab]
          rw [hHadj] at hab
          rcases hab with ⟨-, (h | h) | (h | h)⟩
          · rw [if_pos (show (G.comap eV).Adj a b from h)]; omega
          · rw [if_pos h]; omega
          · rw [if_pos (show (G.comap eV).Adj a b from h.symm)]; omega
          · rw [if_pos (show a = a2 ∧ b = a1 from ⟨h.2, h.1⟩)]; omega
        · rw [if_neg hab]; omega
      have := hpair a1 a2
      have := hpair a2 a1
      omega
  obtain ⟨c⟩ := hcol
  refine ⟨fun v => if h : v ∈ R then c ⟨v, h⟩ else 0, ?_, ?_⟩
  · intro u hu v hv huv
    simp only [hu, hv, ↓reduceDIte]
    exact c.valid ((hHadj _ _).2
      ⟨fun h => G.ne_of_adj huv (congrArg Subtype.val h), Or.inl (Or.inl huv)⟩)
  · simp only [hu1, hu2, ↓reduceDIte]
    exact c.valid ((hHadj a1 a2).2
      ⟨fun h => hne (congrArg Subtype.val h), Or.inl (Or.inr ⟨rfl, rfl⟩)⟩)

theorem MinCounter.claim10 (hG : MinCounter G) (R : Finset V) (hR : R ≠ univ)
    (h2 : 2 ≤ R.card) (h6 : pot G R ≤ 6) : R.card = 3 ∧ eIn G R = 3 := by
  have h9 := hG.claim9 R hR h2
  have h6' : pot G R = 6 := by omega
  have hs := t2_pot_small G R
  rcases (by omega : R.card = 2 ∨ R.card = 3 ∨ 4 ≤ R.card) with h | h | h
  · have := hs.1 h; omega
  · refine ⟨h, ?_⟩
    unfold pot at h6'
    rw [h] at h6'
    omega
  · exfalso
    obtain ⟨u1, hu1, u2, hu2, hne, ⟨z1, hz1, hadj1⟩, ⟨z2, hz2, hadj2⟩⟩ :=
      t2_boundary hG.crit R hR h2
    obtain ⟨phi, hphi, hphi12⟩ := t2_color_plus_edge hG R hR u1 u2 hu1 hu2 hne
    obtain ⟨A, B, -, hBne, hpot1, hpot2⟩ := t2_core hG R hR h phi hphi
    have hbig := hG.big
    rcases (by have := card_pos.2 hBne; omega : B.card = 1 ∨ 2 ≤ B.card) with hB | hB
    · obtain ⟨i, rfl⟩ := card_eq_one.1 hB
      by_cases hT : A ∪ R = univ
      · obtain ⟨u, hu, z, hz, hzu, hui⟩ : ∃ u ∈ R, ∃ z ∉ R, G.Adj u z ∧ phi u ≠ i := by
          by_cases h1 : phi u1 = i
          · exact ⟨u2, hu2, z2, hz2, hadj2, fun h => hphi12 (h1.trans h.symm)⟩
          · exact ⟨u1, hu1, z1, hz1, hadj1, h1⟩
        have hzA : z ∈ A := by
          have : z ∈ A ∪ R := hT ▸ mem_univ z
          rcases mem_union.1 this with h' | h'
          exacts [h', absurd h' hz]
        have hext : 1 ≤ ∑ a ∈ A, ∑ w ∈ R,
            if G.Adj a w ∧ phi w ∉ ({i} : Finset (Fin 3)) then 1 else 0 := by
          refine le_trans ?_ (single_le_sum (f := fun a => ∑ w ∈ R,
            if G.Adj a w ∧ phi w ∉ ({i} : Finset (Fin 3)) then 1 else 0)
            (fun _ _ => Nat.zero_le _) hzA)
          refine le_trans ?_ (single_le_sum (f := fun w =>
            if G.Adj z w ∧ phi w ∉ ({i} : Finset (Fin 3)) then 1 else 0)
            (fun _ _ => Nat.zero_le _) hu)
          rw [if_pos ⟨hzu.symm, by simpa using hui⟩]
        rw [hT] at hpot1
        omega
      · have := hG.claim9 (A ∪ R) hT (le_trans h2 (card_le_card subset_union_right))
        omega
    · have := hpot2 hB
      by_cases hT : A ∪ R = univ
      · rw [hT] at this
        omega
      · have := hG.claim9 (A ∪ R) hT (le_trans h2 (card_le_card subset_union_right))
        omega

theorem MinCounter.claim11 (hG : MinCounter G) (R : Finset V) (h4 : R.card = 4) :
    eIn G R ≤ 4 := by
  by_contra hlt
  push Not at hlt
  by_cases hR : R = univ
  · subst hR
    have hcard : Fintype.card V = 4 := by rw [← card_univ]; exact h4
    have hE : eIn G univ = #G.edgeFinset := by
      unfold eIn; congr 1; exact filter_true_of_mem fun e _ v _ => mem_univ v
    have hbig := hG.big
    rw [pot, hE, h4] at hbig
    rw [hE] at hlt
    have key : ∀ (H : SimpleGraph V) [Fintype H.edgeSet], H = ⊤ → #H.edgeFinset = 6 := by
      intro H _ hH
      subst hH
      have := SimpleGraph.card_edgeFinset_top_eq_card_choose_two (V := V)
      rw [hcard] at this
      convert this using 2
      · exact Finset.ext fun e => by simp only [SimpleGraph.mem_edgeFinset]
      · decide
    have hne : G ≠ ⊤ := fun h => by
      have := key G h
      omega
    obtain ⟨x, y, hxy, hnadj⟩ : ∃ x y, x ≠ y ∧ ¬ G.Adj x y := by
      by_contra h
      push Not at h
      apply hne
      ext a b
      simp only [SimpleGraph.top_adj]
      exact ⟨G.ne_of_adj, h a b⟩
    apply hG.crit.not_colorable
    set T := (univ.erase x).erase y with hTdef
    have hT : Fintype.card T = 2 := by
      rw [Fintype.card_coe, hTdef, card_erase_of_mem (by simp [hxy.symm]),
        card_erase_of_mem (mem_univ _), card_univ, hcard]
    let e := Fintype.equivFinOfCardEq hT
    refine ⟨SimpleGraph.Coloring.mk
      (fun v => if h : v ∈ T then (e ⟨v, h⟩).succ else (0 : Fin 3)) ?_⟩
    intro v w hvw
    by_cases hv : v ∈ T <;> by_cases hw : w ∈ T
    · simp only [hv, hw, ↓reduceDIte]
      intro h
      have h' := e.injective (Fin.succ_injective _ h)
      simp only [Subtype.mk.injEq] at h'
      exact G.ne_of_adj hvw h'
    · simp only [hv, hw, ↓reduceDIte]
      exact Fin.succ_ne_zero _
    · simp only [hv, hw, ↓reduceDIte]
      exact (Fin.succ_ne_zero _).symm
    · exfalso
      simp only [hTdef, mem_erase, mem_univ, and_true, not_and, not_not] at hv hw
      have hvw' := G.ne_of_adj hvw
      by_cases hvy : v = y <;> by_cases hwy : w = y
      · exact hvw' (hvy.trans hwy.symm)
      · have := hw hwy
        subst hvy; subst this; exact hnadj hvw.symm
      · have := hv hvy
        subst hwy; subst this; exact hnadj hvw
      · exact hvw' ((hv hvy).trans (hw hwy).symm)
  · have := hG.claim10 R hR (by omega) (by unfold pot; rw [h4]; push_cast; omega)
    omega

private lemma t3_nbr2 {x y : V} (hx : G.degree x = 3) (hxy : G.Adj x y) :
    ∃ a b, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ G.Adj x a ∧ G.Adj x b ∧
      ∀ w, G.Adj x w → w = y ∨ w = a ∨ w = b := by
  have hy : y ∈ G.neighborFinset x := (G.mem_neighborFinset x y).2 hxy
  have hc : ((G.neighborFinset x).erase y).card = 2 := by
    rw [card_erase_of_mem hy, G.card_neighborFinset_eq_degree, hx]
  obtain ⟨a, b, hab, he⟩ := card_eq_two.1 hc
  have ha : a ∈ (G.neighborFinset x).erase y := he ▸ mem_insert_self a {b}
  have hb : b ∈ (G.neighborFinset x).erase y := he ▸ mem_insert_of_mem (mem_singleton_self b)
  rw [mem_erase, G.mem_neighborFinset] at ha hb
  refine ⟨a, b, hab, ha.1, hb.1, ha.2, hb.2, fun w hw => ?_⟩
  by_cases hwy : w = y
  · exact Or.inl hwy
  · have : w ∈ (G.neighborFinset x).erase y :=
      mem_erase.2 ⟨hwy, (G.mem_neighborFinset x w).2 hw⟩
    rw [he, mem_insert, mem_singleton] at this
    exact Or.inr this

private lemma t3_nbr3 {x y z : V} (hx : G.degree x = 3) (hxy : G.Adj x y) (hxz : G.Adj x z)
    (hyz : y ≠ z) :
    ∃ a, a ≠ y ∧ a ≠ z ∧ G.Adj x a ∧ ∀ w, G.Adj x w → w = y ∨ w = z ∨ w = a := by
  obtain ⟨a, b, hab, hay, hby, ha, hb, h⟩ := t3_nbr2 hx hxy
  rcases h z hxz with h1 | h1 | h1
  · exact absurd h1.symm hyz
  · subst h1
    exact ⟨b, hby, hab.symm, hb, fun w hw => by rcases h w hw with h2 | h2 | h2 <;> tauto⟩
  · subst h1
    exact ⟨a, hay, hab, ha, fun w hw => by rcases h w hw with h2 | h2 | h2 <;> tauto⟩

omit [Fintype V] in

private lemma t3_glue {x y : V} (phi : V → Fin 3) (cx cy : Fin 3) (hcxy : cx ≠ cy)
    (hphi : ∀ s t, s ≠ x → s ≠ y → t ≠ x → t ≠ y → G.Adj s t → phi s ≠ phi t)
    (hx : ∀ t, G.Adj x t → t ≠ y → cx ≠ phi t)
    (hy : ∀ t, G.Adj y t → t ≠ x → cy ≠ phi t) : G.Colorable 3 := by
  refine ⟨SimpleGraph.Coloring.mk (fun w => if w = x then cx else if w = y then cy else phi w) ?_⟩
  intro s t hst
  have hts : t ≠ s := (G.ne_of_adj hst).symm
  by_cases hsx : s = x
  · rw [if_pos hsx, if_neg (hsx ▸ hts)]
    by_cases hty : t = y
    · rw [if_pos hty]; exact hcxy
    · rw [if_neg hty]; exact hx t (hsx ▸ hst) hty
  by_cases hsy : s = y
  · rw [if_neg hsx, if_pos hsy]
    by_cases htx : t = x
    · rw [if_pos htx]; exact hcxy.symm
    · rw [if_neg htx, if_neg (hsy ▸ hts)]; exact hy t (hsy ▸ hst) htx
  rw [if_neg hsx, if_neg hsy]
  by_cases htx : t = x
  · rw [if_pos htx]; exact (hx s (htx ▸ hst.symm) hsy).symm
  by_cases hty : t = y
  · rw [if_neg htx, if_pos hty]; exact (hy s (hty ▸ hst.symm) hsx).symm
  rw [if_neg htx, if_neg hty]
  exact hphi s t hsx hsy htx hty hst

theorem MinCounter.claim12 (hG : MinCounter G) {x y z : V} (hxy : G.Adj x y) (hyz : G.Adj y z)
    (hxz : G.Adj x z) (hx : G.degree x = 3) (hy : G.degree y = 3) : False := by
  have hxy' := G.ne_of_adj hxy
  have hxz' := G.ne_of_adj hxz
  have hyz' := G.ne_of_adj hyz
  obtain ⟨a, hay, haz, hxa, hNx⟩ := t3_nbr3 hx hxy hxz hyz'
  obtain ⟨b, hbx, hbz, hyb, hNy⟩ := t3_nbr3 hy hxy.symm hyz hxz'
  have hax : a ≠ x := (G.ne_of_adj hxa).symm
  have hby : b ≠ y := (G.ne_of_adj hyb).symm
  have hab : a ≠ b := by
    intro hab_eq
    rw [← hab_eq] at hyb
    have h4 : ({x, y, z, a} : Finset V).card = 4 := by
      rw [card_insert_of_notMem (by simp [hxy', hxz', hax.symm]),
        card_insert_of_notMem (by simp [hyz', hay.symm]), card_pair haz.symm]
    have h11 := hG.claim11 _ h4
    have h2 := t2_two_eIn G ({x, y, z, a} : Finset V)
    have hc : 10 ≤ t2_cross G ({x, y, z, a} : Finset V) {x, y, z, a} := by
      unfold t2_cross
      have hsum := t2_sum_four x y z a hxy' hxz' (Ne.symm hax) hyz' (Ne.symm hay)
        (Ne.symm haz)
        (fun u => ∑ b ∈ ({x, y, z, a} : Finset V), if G.Adj u b then 1 else 0)
      rw [hsum]
      simp only [t2_sum_four x y z a hxy' hxz' (Ne.symm hax) hyz' (Ne.symm hay) (Ne.symm haz),
        hxy, hyz, hxz, hxa, hyb, hxy.symm, hyz.symm, hxz.symm, hxa.symm, hyb.symm,
        if_true, if_false, G.irrefl]
      split_ifs <;> omega
    omega
  have hmem : ∀ w, w ∈ (univ.erase x).erase y ↔ w ≠ x ∧ w ≠ y := by
    intro w; simp only [mem_erase, mem_univ, and_true]; tauto
  have hRu : (univ.erase x).erase y ≠ univ := fun h =>
    ((hmem x).1 (by rw [h]; exact mem_univ x)).1 rfl
  obtain ⟨phi, hphi, hphiab⟩ := t2_color_plus_edge hG _ hRu a b ((hmem a).2 ⟨hax, hay⟩)
    ((hmem b).2 ⟨hbx, hby⟩) hab
  have key : ∀ p q r : Fin 3, p ≠ q → ∃ cx cy : Fin 3,
      cx ≠ p ∧ cx ≠ r ∧ cy ≠ q ∧ cy ≠ r ∧ cx ≠ cy := by decide
  obtain ⟨cx, cy, h1, h2, h3, h4, h5⟩ := key _ _ (phi z) hphiab
  apply hG.crit.not_colorable
  refine t3_glue phi cx cy h5
    (fun s t hsx hsy htx hty hst => hphi s ((hmem s).2 ⟨hsx, hsy⟩) t ((hmem t).2 ⟨htx, hty⟩) hst)
    ?_ ?_
  · intro t ht hty
    rcases hNx t ht with rfl | rfl | rfl
    · exact absurd rfl hty
    · exact h2
    · exact h1
  · intro t ht htx
    rcases hNy t ht with rfl | rfl | rfl
    · exact absurd rfl htx
    · exact h4
    · exact h3

private def t3_R (x y v : V) : Finset V := ((univ.erase x).erase y).erase v

private def t3_G' (H : SimpleGraph V) (x y v u : V) : SimpleGraph (t3_R x y v) :=
  SimpleGraph.fromRel fun a b => H.Adj a b ∨ ((a : V) = u ∧ H.Adj v b)

private lemma t3_mem {x y v w : V} : w ∈ t3_R x y v ↔ w ≠ x ∧ w ≠ y ∧ w ≠ v := by
  simp only [t3_R, mem_erase, mem_univ, and_true]; tauto

private lemma t3_extend {x y u v p q : V} (hxu : G.Adj x u) (huv : u ≠ v) (huy : u ≠ y)
    (hnuv : ¬ G.Adj u v) (hNx : ∀ w, G.Adj x w → w = y ∨ w = u ∨ w = v)
    (hNy : ∀ w, G.Adj y w → w = x ∨ w = p ∨ w = q)
    (hcol : (t3_G' G x y v u).Colorable 3) : G.Colorable 3 := by
  obtain ⟨c⟩ := hcol
  have hux : u ≠ x := (G.ne_of_adj hxu).symm
  have huR : u ∈ t3_R x y v := t3_mem.2 ⟨hux, huy, huv⟩
  have hvR : v ∉ t3_R x y v := fun h => (t3_mem.1 h).2.2 rfl
  let psi : V → Fin 3 := fun w => if h : w ∈ t3_R x y v then c ⟨w, h⟩ else c ⟨u, huR⟩
  have hpsiv : psi v = psi u := by simp only [psi, dif_neg hvR, dif_pos huR]
  have key : ∀ s t, s ≠ x → s ≠ y → t ≠ x → t ≠ y → s ≠ v → G.Adj s t → psi s ≠ psi t := by
    intro s t hsx hsy htx hty hsv hst
    have hsR : s ∈ t3_R x y v := t3_mem.2 ⟨hsx, hsy, hsv⟩
    by_cases htv : t = v
    · have hsu : s ≠ u := fun h => hnuv (h ▸ htv ▸ hst)
      have ht : psi t = c ⟨u, huR⟩ := by rw [htv, hpsiv]; simp only [psi, dif_pos huR]
      rw [ht]
      simp only [psi, dif_pos hsR]
      apply c.valid
      rw [t3_G', SimpleGraph.fromRel_adj]
      exact ⟨fun h => hsu (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, htv ▸ hst.symm⟩)⟩
    · have htR : t ∈ t3_R x y v := t3_mem.2 ⟨htx, hty, htv⟩
      simp only [psi, dif_pos hsR, dif_pos htR]
      apply c.valid
      rw [t3_G', SimpleGraph.fromRel_adj]
      exact ⟨fun h => G.ne_of_adj hst (congrArg Subtype.val h), Or.inl (Or.inl hst)⟩
  have hpsi : ∀ s t, s ≠ x → s ≠ y → t ≠ x → t ≠ y → G.Adj s t → psi s ≠ psi t := by
    intro s t hsx hsy htx hty hst
    by_cases hsv : s = v
    · have htv : t ≠ v := fun h => G.ne_of_adj hst (hsv.trans h.symm)
      exact (key t s htx hty hsx hsy htv hst.symm).symm
    · exact key s t hsx hsy htx hty hsv hst
  have hch : ∀ a b d : Fin 3, ∃ cy cx : Fin 3, cy ≠ a ∧ cy ≠ b ∧ cx ≠ cy ∧ cx ≠ d := by decide
  obtain ⟨cy, cx, h1, h2, h3, h4⟩ := hch (psi p) (psi q) (psi u)
  refine t3_glue psi cx cy h3 hpsi ?_ ?_
  · intro t ht hty
    rcases hNx t ht with rfl | rfl | rfl
    · exact absurd rfl hty
    · exact h4
    · rw [hpsiv]; exact h4
  · intro t ht htx
    rcases hNy t ht with rfl | rfl | rfl
    · exact absurd rfl htx
    · exact h1
    · exact h2

private lemma t3_pot {x y u v : V} (hxu : G.Adj x u) (hxv : G.Adj x v) (hvx : v ≠ x)
    (hvy : v ≠ y) (hxy : x ≠ y)
    (huR : u ∈ t3_R x y v) (S : Finset (t3_R x y v)) (hu0 : (⟨u, huR⟩ : t3_R x y v) ∈ S) :
    ∃ T : Finset V, y ∉ T ∧ T.card = S.card + 2 ∧ pot G T ≤ pot (t3_G' G x y v u) S + 4 := by
  set S' := S.map (Function.Embedding.subtype (· ∈ t3_R x y v)) with hS'
  have hdisj : Disjoint S' {v, x} := by
    rw [disjoint_iff_ne]
    rintro a ha b hb rfl
    obtain ⟨c, -, rfl⟩ := mem_map.1 ha
    have := t3_mem.1 c.2
    rw [mem_insert, mem_singleton] at hb
    rcases hb with h | h
    exacts [this.2.2 h, this.1 h]
  have hcard : (S' ∪ {v, x}).card = S.card + 2 := by
    rw [card_union_of_disjoint hdisj, card_map, card_pair hvx]
  refine ⟨S' ∪ {v, x}, ?_, hcard, ?_⟩
  · rw [mem_union, mem_insert, mem_singleton]
    rintro (h | h | h)
    · obtain ⟨c, -, hc⟩ := mem_map.1 h
      exact (t3_mem.1 c.2).2.1 hc
    · exact hvy h.symm
    · exact hxy h.symm
  have hpT := t2_two_pot G (S' ∪ {v, x})
  have hpS := t2_two_pot (t3_G' G x y v u) S
  have hU := t2_cross_union G S' {v, x} hdisj
  have hC := t2_cross_map (G.comap (Function.Embedding.subtype (· ∈ t3_R x y v))) G
    (Function.Embedding.subtype _) (Function.Embedding.subtype _) (fun _ _ => Iff.rfl) S S
  rw [← hS'] at hC
  set N := ∑ a ∈ S, if G.Adj (a : V) v then 1 else 0 with hN
  have h1 : 2 ≤ t2_cross G {v, x} {v, x} := by
    simp [t2_cross, sum_pair hvx, hxv, hxv.symm]
  have h2 : N + 1 ≤ t2_cross G S' {v, x} := by
    have : t2_cross G S' {v, x} = N + ∑ a ∈ S, if G.Adj (a : V) x then 1 else 0 := by
      simp only [t2_cross, sum_pair hvx, hS', sum_map, sum_add_distrib, hN]
      rfl
    rw [this]
    have : 1 ≤ ∑ a ∈ S, if G.Adj (a : V) x then 1 else 0 := by
      refine le_trans ?_ (single_le_sum (f := fun a : t3_R x y v =>
        if G.Adj (a : V) x then 1 else 0) (fun _ _ => Nat.zero_le _) hu0)
      simp [hxu.symm]
    omega
  have hA : t2_cross (t3_G' G x y v u) S S ≤
      t2_cross (G.comap (Function.Embedding.subtype (· ∈ t3_R x y v))) S S +
      (∑ a ∈ S, ∑ b ∈ S, if (a : V) = u ∧ G.Adj v b then 1 else 0) +
      (∑ a ∈ S, ∑ b ∈ S, if (b : V) = u ∧ G.Adj a v then 1 else 0) := by
    simp only [t2_cross, ← sum_add_distrib]
    refine sum_le_sum fun a _ => sum_le_sum fun b _ => ?_
    by_cases hab : (t3_G' G x y v u).Adj a b
    · rw [if_pos hab]
      rw [t3_G', SimpleGraph.fromRel_adj] at hab
      rcases hab with ⟨-, (h | h) | (h | h)⟩
      · rw [if_pos (show (G.comap (Function.Embedding.subtype (· ∈ t3_R x y v))).Adj a b
          from h)]; omega
      · rw [if_pos h]; omega
      · rw [if_pos (show (G.comap (Function.Embedding.subtype (· ∈ t3_R x y v))).Adj a b
          from h.symm)]; omega
      · rw [if_pos (show (b : V) = u ∧ G.Adj a v from ⟨h.1, h.2.symm⟩)]; omega
    · rw [if_neg hab]; omega
  have hne : ∀ a : t3_R x y v, a ≠ ⟨u, huR⟩ → (a : V) ≠ u := fun a ha h => ha (Subtype.ext h)
  have hB1 : (∑ a ∈ S, ∑ b ∈ S, if (a : V) = u ∧ G.Adj v b then 1 else 0) = N := by
    rw [sum_eq_single_of_mem _ hu0]
    · simp only [true_and, hN, G.adj_comm]
    · intro a _ ha
      exact sum_eq_zero fun b _ => if_neg fun h => hne a ha h.1
  have hB2 : (∑ a ∈ S, ∑ b ∈ S, if (b : V) = u ∧ G.Adj a v then 1 else 0) = N := by
    rw [sum_comm, sum_eq_single_of_mem _ hu0]
    · simp only [true_and, hN]
    · intro b _ hb
      exact sum_eq_zero fun a _ => if_neg fun h => hne b hb h.1
  rw [hcard] at hpT
  push_cast at hpT hpS
  omega

theorem MinCounter.claim13 (hG : MinCounter G) {x y : V} (hxy : G.Adj x y)
    (hx : G.degree x = 3) (hy : G.degree y = 3) :
    ∃ a b, G.Adj x a ∧ G.Adj x b ∧ G.Adj a b := by
  by_contra hno
  push Not at hno
  obtain ⟨u, v, huv, huy, hvy, hxu, hxv, hNx⟩ := t3_nbr2 hx hxy
  obtain ⟨p, q, -, -, -, -, -, hNy⟩ := t3_nbr2 hy hxy.symm
  have hnuv : ¬ G.Adj u v := hno u v hxu hxv
  have hux : u ≠ x := (G.ne_of_adj hxu).symm
  have hvx : v ≠ x := (G.ne_of_adj hxv).symm
  have huR : u ∈ t3_R x y v := t3_mem.2 ⟨hux, huy, huv⟩
  by_cases hcol : (t3_G' G x y v u).Colorable 3
  · exact hG.crit.not_colorable (t3_extend hxu huv huy hnuv hNx hNy hcol)
  have hcard : Fintype.card (t3_R x y v) < Fintype.card V := by
    rw [Fintype.card_coe, ← card_univ]
    exact card_lt_card (ssubset_univ_iff.2 fun h => (t3_mem.1 (by rw [h]; exact mem_univ x)).1 rfl)
  obtain ⟨S, hSne, hSpot, hSnc⟩ := hG.small _ _ hcard hcol
  by_cases hu0 : (⟨u, huR⟩ : t3_R x y v) ∈ S
  · obtain ⟨T, hyT, hcT, hp⟩ := t3_pot hxu hxv hvx hvy (G.ne_of_adj hxy) huR S hu0
    have hS2 : 2 ≤ S.card := by
      by_contra h
      obtain ⟨a, rfl⟩ := card_eq_one.1 (show S.card = 1 by have := card_pos.2 hSne; omega)
      have h2 := t2_two_pot (t3_G' G x y v u) {a}
      have : t2_cross (t3_G' G x y v u) {a} {a} = 0 := by simp [t2_cross]
      rw [this, card_singleton] at h2
      omega
    have hT : T ≠ univ := fun h => hyT (by rw [h]; exact mem_univ y)
    have := hG.claim10 _ hT (by omega) (by omega)
    omega
  · apply hSnc
    obtain ⟨c⟩ := hG.crit.vertex x
    refine ⟨SimpleGraph.Coloring.mk (fun s => c ⟨s.1.1, (t3_mem.1 s.1.2).1⟩) ?_⟩
    intro s t hst
    apply c.valid
    show G.Adj s.1.1 t.1.1
    have hst' : (t3_G' G x y v u).Adj s.1 t.1 := hst
    rw [t3_G', SimpleGraph.fromRel_adj] at hst'
    have hsu : (s.1 : V) ≠ u := fun h => hu0 (by
      have : s.1 = ⟨u, huR⟩ := Subtype.ext h
      rw [← this]; exact s.2)
    have htu : (t.1 : V) ≠ u := fun h => hu0 (by
      have : t.1 = ⟨u, huR⟩ := Subtype.ext h
      rw [← this]; exact t.2)
    rcases hst' with ⟨-, (h | h) | (h | h)⟩
    · exact h
    · exact absurd h.1 hsu
    · exact h.symm
    · exact absurd h.1 htu

theorem MinCounter.deg3_nbrs (hG : MinCounter G) (x : V) (hx : G.degree x = 3) :
    ((G.neighborFinset x).filter fun y => G.degree y = 3).card ≤ 1 := by
  by_contra hlt
  push Not at hlt
  obtain ⟨y1, hy1, y2, hy2, hne⟩ := one_lt_card.1 hlt
  rw [mem_filter, SimpleGraph.mem_neighborFinset] at hy1 hy2
  obtain ⟨a, b, hxa, hxb, hab⟩ := hG.claim13 hy1.1 hx hy1.2
  have ha : G.degree a ≠ 3 := fun ha => hG.claim12 hxa hab hxb hx ha
  have hb : G.degree b ≠ 3 := fun hb => hG.claim12 hxb hab.symm hxa hx hb
  have hsub : ({a, b, y1, y2} : Finset V) ⊆ G.neighborFinset x := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rw [SimpleGraph.mem_neighborFinset]
    rcases hw with rfl | rfl | rfl | rfl
    exacts [hxa, hxb, hy1.1, hy2.1]
  have h4 : ({a, b, y1, y2} : Finset V).card = 4 := by
    have hab' : a ≠ b := G.ne_of_adj hab
    have h1 : a ≠ y1 := fun h => ha (h ▸ hy1.2)
    have h2 : a ≠ y2 := fun h => ha (h ▸ hy2.2)
    have h3 : b ≠ y1 := fun h => hb (h ▸ hy1.2)
    have h4 : b ≠ y2 := fun h => hb (h ▸ hy2.2)
    rw [card_insert_of_notMem (by simp [hab', h1, h2]),
      card_insert_of_notMem (by simp [h3, h4]), card_pair hne]
  have := card_le_card hsub
  rw [h4, SimpleGraph.card_neighborFinset_eq_degree, hx] at this
  omega

end Claims

private lemma t1_sum_degrees {V : Type} [Fintype V] (G : SimpleGraph V) :
    ∑ v, G.degree v = 2 * #G.edgeFinset := by
  set D := (univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2
  have h1 : #D = ∑ v, G.degree v := by
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (by simp)]
    refine sum_congr rfl fun v _ => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    have : ({a ∈ D | a.1 = v}) = (G.neighborFinset v).map
        ⟨fun w => (v, w), fun a b h => by simpa using h⟩ := by
      ext ⟨a, b⟩
      simp only [D, mem_filter, mem_univ, true_and, mem_map, SimpleGraph.mem_neighborFinset]
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨b, h, rfl⟩
      · rintro ⟨c, h, h'⟩
        change (v, c) = (a, b) at h'
        simp only [Prod.mk.injEq] at h'
        obtain ⟨rfl, rfl⟩ := h'
        exact ⟨h, rfl⟩
    rw [this, card_map]
  have h2 : #D = ∑ e ∈ G.edgeFinset, 2 := by
    rw [card_eq_sum_card_fiberwise (f := fun p => s(p.1, p.2)) (t := G.edgeFinset)]
    · refine sum_congr rfl fun e he => ?_
      induction e using Sym2.ind with
      | _ a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at he
      have : ({x ∈ D | s(x.1, x.2) = s(a, b)}) = {(a, b), (b, a)} := by
        ext ⟨x, y⟩
        simp only [D, mem_filter, mem_univ, true_and, Sym2.eq_iff, mem_insert, mem_singleton,
          Prod.mk.injEq]
        constructor
        · rintro ⟨-, h⟩; exact h
        · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
          · exact ⟨he, Or.inl ⟨rfl, rfl⟩⟩
          · exact ⟨he.symm, Or.inr ⟨rfl, rfl⟩⟩
      rw [this, card_pair]
      intro h
      simp only [Prod.mk.injEq] at h
      exact G.ne_of_adj he h.1
    · intro p hp
      simp only [D, coe_filter, mem_univ, true_and] at hp
      simpa using hp
  rw [← h1, h2, sum_const_nat (fun _ _ => rfl), mul_comm]

theorem discharging {V : Type} [Fintype V] (G : SimpleGraph V) (h3 : ∀ v, 3 ≤ G.degree v)
    (h5 : ∀ x, G.degree x = 3 → ((G.neighborFinset x).filter fun y => G.degree y = 3).card ≤ 1) :
    5 * Fintype.card V ≤ 3 * G.edgeFinset.card := by
  set g : V → V → ℕ := fun v w =>
    if G.Adj v w ∧ 4 ≤ G.degree v ∧ G.degree w = 3 then 1 else 0 with hg
  have hA : ∀ v, ∑ w, g v w ≤ if 4 ≤ G.degree v then G.degree v else 0 := by
    intro v
    rw [hg]
    simp only
    rw [← card_filter]
    split_ifs with h4
    · rw [← SimpleGraph.card_neighborFinset_eq_degree]
      apply card_le_card
      intro w hw
      simp only [mem_filter] at hw
      exact (SimpleGraph.mem_neighborFinset _ _ _).2 hw.2.1
    · simp [h4]
  have hB : ∀ w, (if G.degree w = 3 then 2 else 0) ≤ ∑ v, g v w := by
    intro w
    split_ifs with hw
    · rw [hg]
      simp only
      rw [← card_filter]
      have hsplit := card_filter_add_card_filter_not
        (s := G.neighborFinset w) (fun y => G.degree y = 3)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hw] at hsplit
      have h1 := h5 w hw
      have hsub : ((G.neighborFinset w).filter fun y => ¬ G.degree y = 3) ⊆
          univ.filter fun v => G.Adj v w ∧ 4 ≤ G.degree v ∧ G.degree w = 3 := by
        intro y hy
        simp only [mem_filter, SimpleGraph.mem_neighborFinset] at hy
        simp only [mem_filter, mem_univ, true_and]
        have := h3 y
        exact ⟨hy.1.symm, by omega, hw⟩
      have := card_le_card hsub
      omega
    · exact Nat.zero_le _
  have hv : ∀ v, 20 + ∑ w, g v w ≤ 6 * G.degree v + ∑ u, g u v := by
    intro v
    have a := hA v
    have b := hB v
    have c := h3 v
    split_ifs at a b <;> omega
  have hsum := sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => hv v
  have hmul := sum_nsmul univ 6 fun v => G.degree v
  simp only [smul_eq_mul] at hmul
  rw [sum_add_distrib, sum_add_distrib, sum_comm (f := fun u v => g u v), hmul,
    t1_sum_degrees] at hsum
  simp only [sum_const, card_univ, smul_eq_mul] at hsum
  omega

theorem pot_univ_le_two : ∀ (N : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V = N → IsCritical4 G → pot G univ ≤ 2 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro V _ G hN hG
  by_contra hbig
  push Not at hbig
  have hsmall : SmallCritical N :=
    smallCritical_of_minimal N fun W _ H hW hH => ih _ hW W H rfl hH
  have hmin : MinCounter G := ⟨hG, hbig, hN ▸ hsmall⟩
  have h5 := discharging G hG.three_le_degree hmin.deg3_nbrs
  have hE : eIn G univ = G.edgeFinset.card := by
    unfold eIn; congr 1; exact filter_true_of_mem fun e _ v _ => mem_univ v
  have : pot G univ = 5 * (Fintype.card V : ℤ) - 3 * (G.edgeFinset.card : ℤ) := by
    rw [pot, hE, card_univ]
  omega

theorem five_mul_card_le {V : Type} [Fintype V] (G : SimpleGraph V) (hG : IsCritical4 G) :
    5 * Fintype.card V ≤ 3 * G.edgeFinset.card + 2 := by
  have h := pot_univ_le_two _ V G rfl hG
  have hE : eIn G univ = G.edgeFinset.card := by
    unfold eIn; congr 1; exact filter_true_of_mem fun e _ v _ => mem_univ v
  rw [pot, hE, card_univ] at h
  omega

end Grotzsch
end

-- Adapted from Grotzsch/Planar.lean
noncomputable section
open Classical Finset Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability

namespace Grotzsch

variable {V : Type} [Fintype V] {G : SimpleGraph V}

omit [Fintype V] in
theorem isPlanar_of_injective_hom' {W : Type} [Fintype W] {Y : SimpleGraph W} {X : SimpleGraph V}
    (f : V → W) (hf : Function.Injective f) (hadj : ∀ a b, X.Adj a b → Y.Adj (f a) (f b))
    (hY : IsPlanar Y) : IsPlanar X :=
  isPlanar_of_minorModel hY
    { branch := fun v => {f v}
      branch_nonempty := fun v => Finset.singleton_nonempty _
      branch_connected := fun v => by
        rw [← connSet_iff_induce_connected]; simpa using connSet_singleton Y (f v)
      branch_disjoint := fun v w hvw => by
        simpa using fun h => hvw (hf h)
      branch_adjacent := fun a b hab => ⟨f a, by simp, f b, by simp, hadj a b hab⟩ }

omit [Fintype V] in
theorem card_edgeFinset_eq_natCard (G : SimpleGraph V) [Fintype G.edgeSet] :
    G.edgeFinset.card = Nat.card G.edgeSet := by
  rw [SimpleGraph.edgeFinset, Set.toFinset_card, Nat.card_eq_fintype_card]

theorem three_mul_card_edgeSet_add_ten_le (M : PlaneMap G) [Nonempty G.Dart]
    (hiso : ∀ v, ∃ u, G.Adj v u)
    (h5 : ∀ d : G.Dart, 5 ≤ Nat.card {e // SameCycle M.facePerm d e}) :
    3 * Nat.card G.edgeSet + 10 ≤ 5 * Fintype.card V := by
  have h0 := M.eulerDefect_eq_zero
  have hα := card_dart_eq_two_mul G
  have hE := card_edgeSet_eq_cycleCount (G := G)
  have hφ : 5 * cycleCount (M.rot * dartSymm _) ≤ Nat.card G.Dart :=
    mul_numClasses_le _ 5 fun d => h5 d
  have hK := one_le_numComponents M.rot (dartSymm G)
  have hn := cycleCount_eq_card_nonisolated M.isRotationSystem
  have hn' : Nat.card {v // ∃ u, G.Adj v u} = Fintype.card V := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv hiso), Nat.card_eq_fintype_card]
  unfold eulerDefect at h0
  omega

theorem exists_four_face (M : PlaneMap G) (h3 : G.CliqueFree 3) (hmin : ∀ v, 2 ≤ G.degree v)
    (d : G.Dart) (hd : Nat.card {e // SameCycle M.facePerm d e} ≤ 4) :
    ∃ x y z u : V, G.Adj x y ∧ G.Adj y z ∧ G.Adj z u ∧ G.Adj u x ∧ x ≠ z ∧ y ≠ u ∧
      (∀ e e' : FaceApex.F M d, e.1.fst = e'.1.fst → e = e') ∧
      x ∈ FaceApex.faceVerts M d ∧ y ∈ FaceApex.faceVerts M d ∧
      z ∈ FaceApex.faceVerts M d ∧ u ∈ FaceApex.faceVerts M d := by
  have hσ := M.isRotationSystem
  have hdeg : ∀ v, 2 ≤ Nat.card {u // G.Adj v u} := fun v => by
    rw [show Nat.card {u // G.Adj v u} = Nat.card (G.neighborSet v) from rfl,
      Nat.card_eq_fintype_card, G.card_neighborSet_eq_degree]
    exact hmin v
  have fst_eq : ∀ e, (M.facePerm e).fst = e.snd := fun e => facePerm_fst hσ e
  have ne1 : ∀ e, M.facePerm e ≠ e := fun e => face_ne_self hσ e
  have ne2 : ∀ e, M.facePerm (M.facePerm e) ≠ e := fun e => face_face_ne_self hσ hdeg e
  have ne3 : ∀ e, M.facePerm (M.facePerm (M.facePerm e)) ≠ e :=
    fun e => face_three_ne_self_of_cliqueFree hσ h3 e
  -- the face permutation never sends a dart to its reverse
  have nosymm : ∀ e : G.Dart, M.facePerm e ≠ e.symm := by
    intro e he
    rw [PlaneMap.facePerm_apply] at he
    have h1 := card_neighbor_le_card_sameCycle hσ e.symm
    have h2 : Nat.card {e' // SameCycle M.rot e.symm e'} ≤ 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_le_one_iff_subsingleton]
      refine ⟨fun a b => Subtype.ext ?_⟩
      exact (a.2.eq_of_left he).symm.trans (b.2.eq_of_left he)
    have := hdeg e.symm.fst
    omega
  obtain ⟨d1, hd1⟩ : ∃ d1, d1 = M.facePerm d := ⟨_, rfl⟩
  obtain ⟨d2, hd2⟩ : ∃ d2, d2 = M.facePerm d1 := ⟨_, rfl⟩
  obtain ⟨d3, hd3⟩ : ∃ d3, d3 = M.facePerm d2 := ⟨_, rfl⟩
  have m0 : SameCycle M.facePerm d d := SameCycle.refl _ _
  have m1 : SameCycle M.facePerm d d1 := hd1 ▸ sameCycle_apply_right.mpr m0
  have m2 : SameCycle M.facePerm d d2 := hd2 ▸ sameCycle_apply_right.mpr m1
  have m3 : SameCycle M.facePerm d d3 := hd3 ▸ sameCycle_apply_right.mpr m2
  have a1 : d1 ≠ d := hd1 ▸ ne1 d
  have a2 : d2 ≠ d := by rw [hd2, hd1]; exact ne2 d
  have a3 : d3 ≠ d := by rw [hd3, hd2, hd1]; exact ne3 d
  have a4 : d2 ≠ d1 := hd2 ▸ ne1 d1
  have a5 : d3 ≠ d1 := by rw [hd3, hd2]; exact ne2 d1
  have a6 : d3 ≠ d2 := hd3 ▸ ne1 d2
  -- the four darts form the whole face
  set O := Finset.univ.filter fun e => SameCycle M.facePerm d e
  have hO : O.card ≤ 4 := by
    have := hd
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at this
  have hS : ({d, d1, d2, d3} : Finset G.Dart).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [a1.symm, a2.symm, a3.symm]),
      Finset.card_insert_of_notMem (by simp [a4.symm, a5.symm]),
      Finset.card_insert_of_notMem (by simp [a6.symm]), Finset.card_singleton]
  have hSO : ({d, d1, d2, d3} : Finset G.Dart) ⊆ O := by
    intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> simp [O, *]
  have hEq := Finset.eq_of_subset_of_card_le hSO (by omega)
  have cover : ∀ e, SameCycle M.facePerm d e → e = d ∨ e = d1 ∨ e = d2 ∨ e = d3 := by
    intro e he
    have : e ∈ O := by simp [O, he]
    rw [← hEq] at this
    simpa using this
  have h4 : M.facePerm d3 = d := by
    rcases cover _ (sameCycle_apply_right.mpr m3) with h | h | h | h
    · exact h
    · exact absurd (M.facePerm.injective (h.trans hd1)) a3
    · exact absurd (M.facePerm.injective (h.trans hd2)) a5
    · exact absurd h (ne1 d3)
  -- the vertices of the face
  have e1 : d1.fst = d.snd := hd1 ▸ fst_eq d
  have e2 : d2.fst = d1.snd := hd2 ▸ fst_eq d1
  have e3 : d3.fst = d2.snd := hd3 ▸ fst_eq d2
  have e4 : d.fst = d3.snd := by rw [← h4]; exact fst_eq d3
  have hxy : G.Adj d.fst d1.fst := e1 ▸ d.adj
  have hyz : G.Adj d1.fst d2.fst := e2 ▸ d1.adj
  have hzu : G.Adj d2.fst d3.fst := e3 ▸ d2.adj
  have hux : G.Adj d3.fst d.fst := e4 ▸ d3.adj
  have hxz : d.fst ≠ d2.fst := by
    intro h
    apply nosymm d
    rw [← hd1, SimpleGraph.Dart.ext_iff, Prod.ext_iff]
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
    exact ⟨e1, by rw [← e2, ← h]⟩
  have hyu : d1.fst ≠ d3.fst := by
    intro h
    apply nosymm d1
    rw [← hd2, SimpleGraph.Dart.ext_iff, Prod.ext_iff]
    simp only [SimpleGraph.Dart.symm_toProd, Prod.fst_swap, Prod.snd_swap]
    exact ⟨e2, by rw [← e3, ← h]⟩
  have b1 := hxy.ne; have b2 := hyz.ne; have b3 := hzu.ne; have b4 := hux.ne
  refine ⟨d.fst, d1.fst, d2.fst, d3.fst, hxy, hyz, hzu, hux, hxz, hyu, ?_,
    ⟨⟨d, m0⟩, rfl⟩, ⟨⟨d1, m1⟩, rfl⟩, ⟨⟨d2, m2⟩, rfl⟩, ⟨⟨d3, m3⟩, rfl⟩⟩
  rintro ⟨e, he⟩ ⟨e', he'⟩ hfst
  apply Subtype.ext
  simp only at hfst ⊢
  rcases cover e he with rfl | rfl | rfl | rfl <;> rcases cover e' he' with rfl | rfl | rfl | rfl <;>
    first
    | rfl
    | exact absurd hfst b1 | exact absurd hfst.symm b1
    | exact absurd hfst b2 | exact absurd hfst.symm b2
    | exact absurd hfst b3 | exact absurd hfst.symm b3
    | exact absurd hfst b4 | exact absurd hfst.symm b4
    | exact absurd hfst hxz | exact absurd hfst.symm hxz
    | exact absurd hfst hyu | exact absurd hfst.symm hyu

def glue (G : SimpleGraph V) (x z : V) : SimpleGraph {v // v ≠ z} where
  Adj a b := a ≠ b ∧ (G.Adj a b ∨ (a.1 = x ∧ G.Adj z b) ∨ (b.1 = x ∧ G.Adj z a))
  symm := ⟨fun a b h => ⟨h.1.symm, by
    rcases h.2 with h' | h' | h'
    · exact Or.inl h'.symm
    · exact Or.inr (Or.inr h')
    · exact Or.inr (Or.inl h')⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

theorem isPlanar_glue (M : PlaneMap G) (o : G.Dart)
    (hinj : ∀ e e' : FaceApex.F M o, e.1.fst = e'.1.fst → e = e') {x z : V} (_hxz : x ≠ z)
    (hx : x ∈ FaceApex.faceVerts M o) (hz : z ∈ FaceApex.faceVerts M o) :
    IsPlanar (glue G x z) := by
  have hP := isPlanar_apexExtend_face M o hinj
  -- branch sets in the graph with an apex inside the face
  let br : {v // v ≠ z} → Finset (Option V) := fun w =>
    if w.1 = x then {some x, some z, none} else {some w.1}
  have hmem : ∀ w : {v // v ≠ z}, some w.1 ∈ br w := fun w => by
    by_cases hw : w.1 = x
    · simp [br, hw]
    · simp [br, hw]
  refine isPlanar_of_minorModel hP
    { branch := br
      branch_nonempty := fun w => ⟨_, hmem w⟩
      branch_connected := fun w => ?_
      branch_disjoint := fun w w' hww' => ?_
      branch_adjacent := fun a b hab => ?_ }
  · rw [← connSet_iff_induce_connected]
    by_cases hw : w.1 = x
    · have h1 : ConnSet (apexExtend G (FaceApex.faceVerts M o)) ({some z, none} : Set (Option V)) :=
        (connSet_singleton _ none).insert_adj (Set.mem_singleton _) hz
      have h2 := h1.insert_adj (a := some x) (Set.mem_insert_of_mem _ (Set.mem_singleton _)) hx
      simpa [br, hw] using h2
    · simpa [br, hw] using connSet_singleton (apexExtend G (FaceApex.faceVerts M o)) (some w.1)
  · rw [Finset.disjoint_left]
    intro p hp hp'
    have hne : w.1 ≠ w'.1 := fun h => hww' (Subtype.ext h)
    by_cases hw : w.1 = x <;> by_cases hw' : w'.1 = x
    · exact hne (hw.trans hw'.symm)
    · simp only [br, hw, hw', ite_true, ite_false, Finset.mem_insert, Finset.mem_singleton] at hp hp'
      subst hp'
      rcases hp with h | h | h
      · exact hw' (Option.some_injective _ h)
      · exact w'.2 (Option.some_injective _ h)
      · exact Option.some_ne_none _ h
    · simp only [br, hw, hw', ite_true, ite_false, Finset.mem_insert, Finset.mem_singleton] at hp hp'
      subst hp
      rcases hp' with h | h | h
      · exact hw (Option.some_injective _ h)
      · exact w.2 (Option.some_injective _ h)
      · exact Option.some_ne_none _ h
    · simp only [br, hw, hw', ite_false, Finset.mem_singleton] at hp hp'
      exact hne (Option.some_injective _ (hp.symm.trans hp'))
  · rcases hab.2 with h | ⟨ha, h⟩ | ⟨hb, h⟩
    · exact ⟨_, hmem a, _, hmem b, h⟩
    · refine ⟨some z, by simp [br, ha], _, hmem b, h⟩
    · refine ⟨_, hmem a, some z, by simp [br, hb], h.symm⟩

omit [Fintype V] in
theorem colorable_of_glue {x z : V} (hxz : x ≠ z) (hadj : ¬ G.Adj x z)
    (h : (glue G x z).Colorable 3) : G.Colorable 3 := by
  obtain ⟨C⟩ := h
  have hzx : ∀ b, G.Adj z b → b ≠ x := fun b hb hbx => hadj (hbx ▸ hb).symm
  refine ⟨SimpleGraph.Coloring.mk
    (fun v => if hv : v = z then C ⟨x, hxz⟩ else C ⟨v, hv⟩) fun {a b} hab => ?_⟩
  by_cases ha : a = z <;> by_cases hb : b = z
  · subst ha; subst hb; exact absurd hab (G.loopless.irrefl _)
  · subst ha
    simp only [dif_neg hb]
    refine C.valid ⟨fun h => hzx b hab (congrArg Subtype.val h).symm, Or.inr (Or.inl ⟨rfl, hab⟩)⟩
  · subst hb
    simp only [dif_neg ha]
    refine C.valid ⟨fun h => hzx a hab.symm (congrArg Subtype.val h), Or.inr (Or.inr ⟨rfl, hab.symm⟩)⟩
  · simp only [dif_neg ha, dif_neg hb]
    exact C.valid ⟨fun h => hab.ne (congrArg Subtype.val h), Or.inl hab⟩

omit [Fintype V] in
theorem exists_path_of_not_cliqueFree_glue (h3 : G.CliqueFree 3) {x z : V} (_hxz : x ≠ z)
    (_hadj : ¬ G.Adj x z) (h : ¬ (glue G x z).CliqueFree 3) :
    ∃ b c, G.Adj x b ∧ G.Adj b c ∧ G.Adj c z ∧ b ≠ z ∧ c ≠ x := by
  have tri : ∀ p q r : V, G.Adj p q → G.Adj p r → G.Adj q r → False := fun p q r hpq hpr hqr =>
    h3 {p, q, r} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hpr, hqr⟩)
  simp only [SimpleGraph.CliqueFree, not_forall, not_not] at h
  obtain ⟨t, ht⟩ := h
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp ht
  -- the adjacency of `glue` between two vertices different from `x` is that of `G`
  have plain : ∀ p q : {v // v ≠ z}, p.1 ≠ x → q.1 ≠ x → (glue G x z).Adj p q → G.Adj p q :=
    fun p q hp hq hpq => by
      rcases hpq.2 with h' | h' | h'
      · exact h'
      · exact absurd h'.1 hp
      · exact absurd h'.1 hq
  -- adjacency of `glue` from `x` to a vertex `q ≠ x`
  have fromx : ∀ p q : {v // v ≠ z}, p.1 = x → q.1 ≠ x → (glue G x z).Adj p q →
      G.Adj x q ∨ G.Adj z q := fun p q hp hq hpq => by
    rcases hpq.2 with h' | h' | h'
    · exact Or.inl (hp ▸ h')
    · exact Or.inr h'.2
    · exact absurd h'.1 hq
  -- the main case: `p = x`, `q`, `r` the other two
  have main : ∀ p q r : {v // v ≠ z}, p.1 = x → q.1 ≠ x → r.1 ≠ x →
      (glue G x z).Adj p q → (glue G x z).Adj p r → (glue G x z).Adj q r →
      ∃ b c, G.Adj x b ∧ G.Adj b c ∧ G.Adj c z ∧ b ≠ z ∧ c ≠ x := by
    intro p q r hp hq hr hpq hpr hqr
    have hqr' := plain q r hq hr hqr
    rcases fromx p q hp hq hpq with h1 | h1 <;> rcases fromx p r hp hr hpr with h2 | h2
    · exact (tri x q r h1 h2 hqr').elim
    · exact ⟨q, r, h1, hqr', h2.symm, q.2, hr⟩
    · exact ⟨r, q, h2, hqr'.symm, h1.symm, r.2, hq⟩
    · exact (tri z q r h1 h2 hqr').elim
  by_cases ha : a.1 = x
  · have hb : b.1 ≠ x := fun h => hab.1 (Subtype.ext (ha.trans h.symm))
    have hc : c.1 ≠ x := fun h => hac.1 (Subtype.ext (ha.trans h.symm))
    exact main a b c ha hb hc hab hac hbc
  by_cases hb : b.1 = x
  · have hc : c.1 ≠ x := fun h => hbc.1 (Subtype.ext (hb.trans h.symm))
    exact main b a c hb ha hc hab.symm hbc hac
  by_cases hc : c.1 = x
  · exact main c a b hc ha hb hac.symm hbc.symm hab
  exact (tri a b c (plain a b ha hb hab) (plain a c ha hc hac) (plain b c hb hc hbc)).elim

theorem card_edgeSet_glue_le (x z : V) (hxz : x ≠ z) :
    Nat.card (glue G x z).edgeSet ≤ Nat.card G.edgeSet := by
  let f : V → {v // v ≠ z} := fun v => if h : v = z then ⟨x, hxz⟩ else ⟨v, h⟩
  have hf : ∀ w : {v // v ≠ z}, f w.1 = w := fun w => by simp [f, w.2]
  have hfz : f z = ⟨x, hxz⟩ := by simp [f]
  have hpre : ∀ e : (glue G x z).edgeSet, ∃ e' : G.edgeSet, Sym2.map f e'.1 = e.1 := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ a b =>
    have hab : (glue G x z).Adj a b := he
    rcases hab.2 with h | ⟨ha, h⟩ | ⟨hb, h⟩
    · exact ⟨⟨s(a.1, b.1), h⟩, by simp [hf]⟩
    · refine ⟨⟨s(z, b.1), h⟩, ?_⟩
      show s(f z, f b.1) = s(a, b)
      rw [hfz, hf]
      exact congrArg (fun p => s(p, b)) (Subtype.ext ha.symm)
    · refine ⟨⟨s(a.1, z), h.symm⟩, ?_⟩
      show s(f a.1, f z) = s(a, b)
      rw [hfz, hf]
      exact congrArg (fun p => s(a, p)) (Subtype.ext hb.symm)
  choose g hg using hpre
  exact Nat.card_le_card_of_injective g fun e₁ e₂ h =>
    Subtype.ext ((hg e₁).symm.trans (h ▸ hg e₂))

theorem no_crossing_paths (M : PlaneMap G) (o : G.Dart) (h3 : G.CliqueFree 3)
    (hinj : ∀ e e' : FaceApex.F M o, e.1.fst = e'.1.fst → e = e') {x y z u : V}
    (hxy : G.Adj x y) (hyz : G.Adj y z) (hzu : G.Adj z u) (hux : G.Adj u x)
    (hx : x ∈ FaceApex.faceVerts M o) (hy : y ∈ FaceApex.faceVerts M o)
    (hz : z ∈ FaceApex.faceVerts M o) (hu : u ∈ FaceApex.faceVerts M o)
    {b c b' c' : V} (hxb : G.Adj x b) (hbc : G.Adj b c) (hcz : G.Adj c z)
    (hyb' : G.Adj y b') (hb'c' : G.Adj b' c') (hc'u : G.Adj c' u) : False := by
  have tri : ∀ p q r : V, G.Adj p q → G.Adj p r → G.Adj q r → False := fun p q r hpq hpr hqr =>
    h3 {p, q, r} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hpr, hqr⟩)
  -- the eight vertices are distinct (any coincidence creates a triangle)
  have h1 : x ≠ b' := by rintro rfl; exact tri x c' u hb'c' hux.symm hc'u
  have h2 : b ≠ y := by rintro rfl; exact tri b c z hbc hyz hcz
  have h3' : b ≠ b' := by rintro rfl; exact tri x y b hxy hxb hyb'
  have h4 : x ≠ z := by rintro rfl; exact tri x b c hxb hcz.symm hbc
  have h5 : x ≠ c := by rintro rfl; exact tri x y z hxy hcz hyz
  have h6 : b ≠ z := by rintro rfl; exact tri x y b hxy hxb hyz
  have h7 : x ≠ c' := by rintro rfl; exact tri x y b' hxy hb'c'.symm hyb'
  have h8 : b ≠ u := by rintro rfl; exact tri z b c hzu hcz.symm hbc
  have h9 : b ≠ c' := by rintro rfl; exact tri x b u hxb hux.symm hc'u
  have h10 : y ≠ c := by rintro rfl; exact tri x y b hxy hxb hbc.symm
  have h11 : b' ≠ z := by rintro rfl; exact tri b' c' u hb'c' hzu hc'u
  have h12 : b' ≠ c := by rintro rfl; exact tri y b' z hyb' hyz hcz
  have h13 : y ≠ u := by rintro rfl; exact tri y b' c' hyb' hc'u.symm hb'c'
  have h14 : y ≠ c' := by rintro rfl; exact tri y z u hyz hc'u hzu
  have h15 : b' ≠ u := by rintro rfl; exact tri y z b' hyz hyb' hzu
  have h16 : z ≠ c' := by rintro rfl; exact tri y b' z hyb' hyz hb'c'
  have h17 : c ≠ u := by rintro rfl; exact tri x b c hxb hux.symm hbc
  have h18 : c ≠ c' := by rintro rfl; exact tri z u c hzu hcz.symm hc'u.symm
  have hxy' := hxy.ne
  have hyz' := hyz.ne
  have hzu' := hzu.ne
  have hux' := hux.ne
  -- the apex graph and its `K₅` minor
  set A := apexExtend G (FaceApex.faceVerts M o)
  have hP := isPlanar_apexExtend_face M o hinj
  have conn2 : ∀ p q : V, G.Adj p q →
      (A.induce (↑({some p, some q} : Finset (Option V)) : Set (Option V))).Connected := by
    intro p q hpq
    rw [← connSet_iff_induce_connected]
    have := (connSet_singleton A (some q)).insert_adj (a := some p) (Set.mem_singleton _) hpq
    simpa using this
  let br : Fin 5 → Finset (Option V) :=
    ![{none}, {some x, some b}, {some y, some b'}, {some z, some c}, {some u, some c'}]
  refine cliqueMinorFree_five_of_isPlanar hP ⟨{
    branch := br
    branch_nonempty := fun i => by fin_cases i <;> simp [br]
    branch_connected := fun i => ?_
    branch_disjoint := fun i j hij => ?_
    branch_adjacent := fun i j hij => ?_ }⟩
  · fin_cases i
    · rw [← connSet_iff_induce_connected]; simpa [br] using connSet_singleton A none
    · exact conn2 x b hxb
    · exact conn2 y b' hyb'
    · exact conn2 z c hcz.symm
    · exact conn2 u c' hc'u.symm
  · have d1 : ∀ a b : V, Disjoint ({none} : Finset (Option V)) {some a, some b} := by
      intro a b; rw [Finset.disjoint_left]; simp
    have d2 : ∀ a b c d : V, a ≠ c → a ≠ d → b ≠ c → b ≠ d →
        Disjoint ({some a, some b} : Finset (Option V)) {some c, some d} := by
      intro a b c d h1' h2' h3' h4'
      rw [Finset.disjoint_left]
      intro p hp hq
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
      rcases hp with rfl | rfl <;> rcases hq with h | h
      · exact h1' (Option.some.inj h)
      · exact h2' (Option.some.inj h)
      · exact h3' (Option.some.inj h)
      · exact h4' (Option.some.inj h)
    have hd : ∀ i j : Fin 5, i < j → Disjoint (br i) (br j) := by
      intro i j hij
      fin_cases i <;> fin_cases j <;>
        first
        | exact absurd hij (by decide)
        | (simp [br]; done)
        | (simpa [br] using d2 x b y b' hxy' h1 h2 h3')
        | (simpa [br] using d2 x b z c h4 h5 h6 hbc.ne)
        | (simpa [br] using d2 x b u c' hux'.symm h7 h8 h9)
        | (simpa [br] using d2 y b' z c hyz' h10 h11 h12)
        | (simpa [br] using d2 y b' u c' h13 h14 h15 hb'c'.ne)
        | (simpa [br] using d2 z c u c' hzu' h16 h17 h18)
    rcases lt_or_gt_of_ne hij with h | h
    · exact hd i j h
    · exact (hd j i h).symm
  · have key : ∀ i j : Fin 5, i < j → ∃ p ∈ br i, ∃ q ∈ br j, A.Adj p q := by
      intro i j hlt
      fin_cases i <;> fin_cases j <;> first | (exfalso; revert hlt; decide) | skip
      · exact ⟨none, by simp [br], some x, by simp [br], hx⟩
      · exact ⟨none, by simp [br], some y, by simp [br], hy⟩
      · exact ⟨none, by simp [br], some z, by simp [br], hz⟩
      · exact ⟨none, by simp [br], some u, by simp [br], hu⟩
      · exact ⟨some x, by simp [br], some y, by simp [br], hxy⟩
      · exact ⟨some b, by simp [br], some c, by simp [br], hbc⟩
      · exact ⟨some x, by simp [br], some u, by simp [br], hux.symm⟩
      · exact ⟨some y, by simp [br], some z, by simp [br], hyz⟩
      · exact ⟨some b', by simp [br], some c', by simp [br], hb'c'⟩
      · exact ⟨some z, by simp [br], some u, by simp [br], hzu⟩
    rcases lt_or_gt_of_ne hij with h | h
    · exact key i j h
    · obtain ⟨p, hp, q, hq, hpq⟩ := key j i h
      exact ⟨q, hq, p, hp, hpq.symm⟩

theorem grotzsch_aux : ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V),
    Fintype.card V + Nat.card G.edgeSet = n → IsPlanar G → G.CliqueFree 3 → G.Colorable 3 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro V _ G hn hP h3
  by_contra hcol
  have tri : ∀ p q r : V, G.Adj p q → G.Adj p r → G.Adj q r → False := fun p q r hpq hpr hqr =>
    h3 {p, q, r} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hpr, hqr⟩)
  -- `G` is 4-critical
  have hcrit : IsCritical4 G := by
    refine ⟨hcol, fun v => ?_, fun e he => ?_⟩
    · have hcard : Fintype.card {w | w ≠ v} < Fintype.card V :=
        Fintype.card_subtype_lt (p := fun w => w ≠ v) (x := v) (by simp)
      have hedge : Nat.card (G.induce {w | w ≠ v}).edgeSet ≤ Nat.card G.edgeSet := by
        refine Nat.card_le_card_of_injective
          (fun e => ⟨Sym2.map Subtype.val e.1, ?_⟩) fun e₁ e₂ h => ?_
        · obtain ⟨e, he⟩ := e
          induction e using Sym2.ind with
          | _ a b => simpa using he
        · exact Subtype.ext (Sym2.map.injective Subtype.val_injective (congrArg Subtype.val h))
      exact ih _ (by omega) _ (G.induce {w | w ≠ v}) rfl
        (isPlanar_of_injective_hom' Subtype.val Subtype.val_injective (fun a b h => h) hP)
        (h3.comap (SimpleGraph.Embedding.induce _).isContained)
    · have hlt : Nat.card (G.deleteEdges {e}).edgeSet < Nat.card G.edgeSet := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
        refine Set.ncard_lt_ncard ?_ (Set.toFinite _)
        refine LE.le.ssubset_of_ne
          (SimpleGraph.edgeSet_mono (G.deleteEdges_le _)) fun h => ?_
        have : e ∈ (G.deleteEdges {e}).edgeSet := by rw [h]; exact he
        simp at this
      exact ih _ (by omega) V (G.deleteEdges {e}) rfl (isPlanar_of_injective_hom' id Function.injective_id
          (fun a b h => (G.deleteEdges_le _) h) hP)
        (h3.anti (G.deleteEdges_le _))
  have hore := five_mul_card_le G hcrit
  rw [card_edgeFinset_eq_natCard] at hore
  have hmin := hcrit.three_le_degree
  have hne : Nonempty V := by
    by_contra h
    rw [not_nonempty_iff] at h
    exact hcol (SimpleGraph.Colorable.of_isEmpty 3)
  have hiso : ∀ v, ∃ u, G.Adj v u := by
    intro v
    have := hmin v
    obtain ⟨u, hu⟩ := Finset.card_pos.mp
      (by rw [G.card_neighborFinset_eq_degree]; omega : 0 < (G.neighborFinset v).card)
    exact ⟨u, (G.mem_neighborFinset v u).mp hu⟩
  have hdart : Nonempty G.Dart := by
    obtain ⟨v⟩ := hne
    obtain ⟨u, hu⟩ := hiso v
    exact ⟨⟨(v, u), hu⟩⟩
  obtain ⟨M⟩ := hP
  by_cases hall : ∀ d : G.Dart, 5 ≤ Nat.card {e // SameCycle M.facePerm d e}
  · have := three_mul_card_edgeSet_add_ten_le M hiso hall
    omega
  push Not at hall
  obtain ⟨d, hd⟩ := hall
  obtain ⟨x, y, z, u, hxy, hyz, hzu, hux, hxz, hyu, hinj, hx, hy, hz, hu⟩ :=
    exists_four_face M h3 (fun v => by have := hmin v; omega) d (by omega)
  have hadjxz : ¬ G.Adj x z := fun h => tri x y z hxy h hyz
  have hadjyu : ¬ G.Adj y u := fun h => tri y z u hyz h hzu
  -- identifying two opposite vertices of the face must create a triangle
  have key : ∀ a c, a ≠ c → ¬ G.Adj a c → a ∈ FaceApex.faceVerts M d →
      c ∈ FaceApex.faceVerts M d → ¬ (glue G a c).CliqueFree 3 := by
    intro a c hac hadj ha hc hcf
    have hcard : Fintype.card {v // v ≠ c} < Fintype.card V :=
      Fintype.card_subtype_lt (p := fun w => w ≠ c) (x := c) (by simp)
    have hedge := card_edgeSet_glue_le (G := G) a c hac
    exact hcol (colorable_of_glue hac hadj (ih _ (by omega) _ (glue G a c) rfl
      (isPlanar_glue M d hinj hac ha hc) hcf))
  obtain ⟨b, c, hxb, hbc, hcz, -, -⟩ :=
    exists_path_of_not_cliqueFree_glue h3 hxz hadjxz (key x z hxz hadjxz hx hz)
  obtain ⟨b', c', hyb', hb'c', hc'u, -, -⟩ :=
    exists_path_of_not_cliqueFree_glue h3 hyu hadjyu (key y u hyu hadjyu hy hu)
  exact no_crossing_paths M d h3 hinj hxy hyz hzu hux hx hy hz hu hxb hbc hcz hyb' hb'c' hc'u

theorem grotzsch (G : SimpleGraph V) (hP : IsPlanar G) (h3 : G.CliqueFree 3) : G.Colorable 3 :=
  grotzsch_aux _ V G rfl hP h3

end Grotzsch
end


-- Grid discretization adapted from the local R2.H1.R1.H2 proof.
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

end OddGrid
end
end

section
open Classical SimpleGraph Equiv Equiv.Perm LeanPool.K5MinorFreeChoosability
noncomputable section
namespace SquareMesh

abbrev I (a b : ℤ) := ↥(Finset.Icc a b)
abbrev J (a b : ℤ) := ↥(Finset.Ico a b)
abbrev B (a b : ℤ) := I a b × I a b
abbrev Region (a b : ℤ) := Option (J a b × J a b)

variable {a b : ℤ}

def Near (x y u v : ℤ) : Prop :=
  (u = x + 1 ∧ v = y) ∨ (u = x ∧ v = y + 1) ∨
  (u = x - 1 ∧ v = y) ∨ (u = x ∧ v = y - 1)

def grid (a b : ℤ) : SimpleGraph (B a b) where
  Adj p q := Near p.1.val p.2.val q.1.val q.2.val
  symm := ⟨by intro p q h; unfold Near at *; omega⟩
  loopless := ⟨by intro p h; unfold Near at h; omega⟩

lemma bounds (x : I a b) : a ≤ x.val ∧ x.val ≤ b := Finset.mem_Icc.mp x.property
lemma small (x : J a b) : a ≤ x.val ∧ x.val < b := Finset.mem_Ico.mp x.property

def point (a b x y : ℤ) (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b) : B a b :=
  (⟨x, Finset.mem_Icc.mpr hx⟩, ⟨y, Finset.mem_Icc.mpr hy⟩)

def square (a b i j : ℤ) : Region a b :=
  if h : (a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b) then
    some (⟨i, Finset.mem_Ico.mpr h.1⟩, ⟨j, Finset.mem_Ico.mpr h.2⟩)
  else none

lemma same_square {i j k l : ℤ} (h : square a b i j = square a b k l) :
    (i = k ∧ j = l) ∨ (¬ ((a ≤ i ∧ i < b) ∧ (a ≤ j ∧ j < b)) ∧
      ¬ ((a ≤ k ∧ k < b) ∧ (a ≤ l ∧ l < b))) := by
  unfold square at h
  split at h
  · split at h
    · have g := Option.some.inj h
      exact Or.inl ⟨congrArg (fun p : J a b × J a b => p.1.val) g,
        congrArg (fun p : J a b × J a b => p.2.val) g⟩
    · contradiction
  · split at h
    · contradiction
    · exact Or.inr ⟨by assumption,by assumption⟩

-- Coordinates of the square to the left, with a single exterior region.
def side (a b x y u v : ℤ) : Region a b :=
  square a b ((x + u - (v - y)) / 2) ((y + v + (u - x)) / 2)

lemma depart {x y u v r s : ℤ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (hr : a ≤ r ∧ r ≤ b) (hs : a ≤ s ∧ s ≤ b)
    (h : Near x y u v) (g : Near x y r s)
    (e : side a b x y u v = side a b x y r s) : u = r ∧ v = s := by
  unfold side at e
  have t := same_square e
  clear e
  unfold Near at h g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

lemma arrive {x y u v r s : ℤ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (hr : a ≤ r ∧ r ≤ b) (hs : a ≤ s ∧ s ≤ b)
    (h : Near x y u v) (g : Near x y r s)
    (e : side a b u v x y = side a b r s x y) : u = r ∧ v = s := by
  unfold side at e
  have t := same_square e
  clear e
  unfold Near at h g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> omega

lemma side_eq {x y u v r s : ℤ}
    (hx : x + u - (v - y) = r + x - (y - s))
    (hy : y + v + (u - x) = s + y + (x - r)) :
    side a b x y u v = side a b r s x y := by
  unfold side
  rw [hx, hy]

lemma outer {x y u v : ℤ}
    (h : ¬ ((a ≤ (x + u - (v - y))/2 ∧ (x + u - (v - y))/2 < b) ∧
      (a ≤ (y + v + (u - x))/2 ∧ (y + v + (u - x))/2 < b))) :
    side a b x y u v = none := dif_neg h

lemma follow (hab : a < b) {x y u v : ℤ}
    (hx : a ≤ x ∧ x ≤ b) (hy : a ≤ y ∧ y ≤ b)
    (hu : a ≤ u ∧ u ≤ b) (hv : a ≤ v ∧ v ≤ b)
    (h : Near x y u v) :
    ∃ r s, (a ≤ r ∧ r ≤ b) ∧ (a ≤ s ∧ s ≤ b) ∧ Near x y r s ∧
      side a b x y r s = side a b u v x y := by
  unfold Near at h
  rcases h with (⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩|⟨hu,hv⟩)
  · subst u; subst v
    by_cases h₁ : a < y
    · exact ⟨x, y-1, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : a < x
    · exact ⟨x-1, y, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x, y+1, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩
  · subst u; subst v
    by_cases h₁ : x < b
    · exact ⟨x+1, y, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : a < y
    · exact ⟨x, y-1, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x-1, y, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩
  · subst u; subst v
    by_cases h₁ : y < b
    · exact ⟨x, y+1, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : x < b
    · exact ⟨x+1, y, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x, y-1, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩
  · subst u; subst v
    by_cases h₁ : a < x
    · exact ⟨x-1, y, by omega, by omega, by unfold Near; omega, side_eq (by omega) (by omega)⟩
    by_cases h₂ : y < b
    · exact ⟨x, y+1, by omega, by omega, by unfold Near; omega,
        (outer (by omega)).trans (outer (by omega)).symm⟩
    exact ⟨x+1, y, by omega, by omega, by unfold Near; omega,
      (outer (by omega)).trans (outer (by omega)).symm⟩

lemma corner {x y u v r s : ℤ}
    (h : Near x y u v) (g : Near x y r s) (k : (u = x ↔ r ≠ x)) :
    side a b x y u v = side a b r s x y ∨ side a b x y r s = side a b u v x y := by
  unfold Near at h g
  rcases h with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    rcases g with (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;>
    first | omega | exact Or.inl (side_eq (by omega) (by omega)) |
      exact Or.inr (side_eq (by omega) (by omega))

def label (d : (grid a b).Dart) : Region a b :=
  side a b d.fst.1.val d.fst.2.val d.snd.1.val d.snd.2.val

lemma incoming (d e : (grid a b).Dart) (h : d.fst = e.fst)
    (k : label d.symm = label e.symm) : d = e := by
  obtain ⟨⟨p,q⟩,hp⟩ := d
  obtain ⟨⟨r,s⟩,hr⟩ := e
  change p = r at h
  subst r
  obtain ⟨h₁,h₂⟩ := arrive (bounds p.1) (bounds p.2) (bounds q.1) (bounds q.2)
    (bounds s.1) (bounds s.2) hp hr k
  have : q = s := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  subst s
  rfl

lemma outgoing (d e : (grid a b).Dart) (h : d.fst = e.fst)
    (k : label d = label e) : d = e := by
  obtain ⟨⟨p,q⟩,hp⟩ := d
  obtain ⟨⟨r,s⟩,hr⟩ := e
  change p = r at h
  subst r
  obtain ⟨h₁,h₂⟩ := depart (bounds p.1) (bounds p.2) (bounds q.1) (bounds q.2)
    (bounds s.1) (bounds s.2) hp hr k
  have : q = s := Prod.ext (Subtype.ext h₁) (Subtype.ext h₂)
  subst s
  rfl

lemma arms (hab : a < b) (p : B a b) :
    (∃ q, (grid a b).Adj p q ∧ q.1.val = p.1.val) ∧
    (∃ q, (grid a b).Adj p q ∧ q.1.val ≠ p.1.val) := by
  have hx := bounds p.1
  have hy := bounds p.2
  constructor
  · by_cases h : p.2.val < b
    · exact ⟨point a b _ (p.2.val+1) hx (by omega), Or.inr (Or.inl ⟨rfl,rfl⟩), rfl⟩
    exact ⟨point a b _ (p.2.val-1) hx (by omega), Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩)), rfl⟩
  · by_cases h : p.1.val < b
    · exact ⟨point a b (p.1.val+1) _ (by omega) hy, Or.inl ⟨rfl,rfl⟩, by dsimp [point]; omega⟩
    exact ⟨point a b (p.1.val-1) _ (by omega) hy, Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)),
      by dsimp [point]; omega⟩

lemma rotation (hab : a < b) : ∃ σ : Perm (grid a b).Dart,
    IsRotationSystem (grid a b) σ ∧ ∀ d, label (σ d) = label d.symm := by
  have step (d : (grid a b).Dart) : ∃ e : (grid a b).Dart,
      e.fst = d.fst ∧ label e = label d.symm := by
    obtain ⟨r,s,hr,hs,h,g⟩ := follow hab (bounds d.fst.1) (bounds d.fst.2)
      (bounds d.snd.1) (bounds d.snd.2) d.adj
    exact ⟨⟨(d.fst,point a b r s hr hs),h⟩,rfl,g⟩
  choose f hf hl using step
  have hi : Function.Injective f := by
    intro d e he
    exact incoming d e (by rw [← hf d, ← hf e, he]) (by rw [← hl d, ← hl e, he])
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi)
  have turn (d e : (grid a b).Dart) (h : d.fst = e.fst) (g : label e = label d.symm) :
      SameCycle σ d e := by
    have eq : σ d = e := outgoing (f d) e ((hf d).trans h) ((hl d).trans g.symm)
    exact ⟨1, by simpa using eq⟩
  have perp (p q r : B a b) (hq : (grid a b).Adj p q) (hr : (grid a b).Adj p r)
      (hk : q.1.val = p.1.val ↔ r.1.val ≠ p.1.val) :
      SameCycle σ ⟨(p,q),hq⟩ ⟨(p,r),hr⟩ := by
    rcases corner (a := a) (b := b) (x := p.1.val) (y := p.2.val)
      (u := q.1.val) (v := q.2.val) (r := r.1.val) (s := r.2.val) hq hr hk with g|g
    · exact (turn ⟨(p,r),hr⟩ ⟨(p,q),hq⟩ rfl g).symm
    · exact turn _ _ rfl g
  refine ⟨σ, ⟨hf, ?_⟩, hl⟩
  rintro ⟨⟨p,q⟩,hq⟩ ⟨⟨p',r⟩,hr⟩ he
  change p = p' at he
  subst p'
  obtain ⟨⟨u,hu,gu⟩,⟨v,hv,gv⟩⟩ := arms hab p
  have link (w : B a b) (hw : (grid a b).Adj p w) :
      SameCycle σ ⟨(p,w),hw⟩ ⟨(p,u),hu⟩ := by
    by_cases h : w.1.val = p.1.val
    · exact (perp p w v hw hv (iff_of_true h gv)).trans
        (perp p u v hu hv (iff_of_true gu gv)).symm
    exact perp p w u hw hu (iff_of_false h (not_not.mpr gu))
  exact (link q hq).trans (link r hr).symm

lemma connected (hab : a < b) : (grid a b).Connected := by
  let o := point a b a a ⟨le_rfl,hab.le⟩ ⟨le_rfl,hab.le⟩
  have path : ∀ n : ℕ, ∀ p : B a b, (p.1.val-a + (p.2.val-a)).toNat = n →
      (grid a b).Reachable o p := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p h
      have hx := bounds p.1
      have hy := bounds p.2
      by_cases h₁ : a < p.1.val
      · let q := point a b (p.1.val-1) _ (by omega) hy
        have e : (grid a b).Adj p q := Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))
        exact (ih _ (by dsimp [q,point]; omega) q rfl).trans e.symm.reachable
      by_cases h₂ : a < p.2.val
      · let q := point a b _ (p.2.val-1) hx (by omega)
        have e : (grid a b).Adj p q := Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))
        exact (ih _ (by dsimp [q,point]; omega) q rfl).trans e.symm.reachable
      have eq : p = o := Prod.ext (Subtype.ext (by dsimp [o,point]; omega))
        (Subtype.ext (by dsimp [o,point]; omega))
      rw [eq]
  exact (SimpleGraph.connected_iff_exists_forall_reachable (G := grid a b)).2
    ⟨o, fun p => path _ p rfl⟩

lemma labels_onto (hab : a < b) :
    Function.Surjective (label (a := a) (b := b)) := by
  rintro (_ | ⟨i,j⟩)
  · let p := point a b (a+1) a (by omega) (by omega)
    let q := point a b a a (by omega) (by omega)
    have h : (grid a b).Adj p q := by
      change Near (a+1) a a a
      unfold Near
      omega
    refine ⟨⟨(p,q),h⟩, ?_⟩
    change side a b (a+1) a a a = none
    exact outer (by omega)
  · have hi := small i
    have hj := small j
    let p := point a b i.val j.val (by omega) (by omega)
    let q := point a b (i.val+1) j.val (by omega) (by omega)
    have h : (grid a b).Adj p q := Or.inl ⟨rfl,rfl⟩
    refine ⟨⟨(p,q),h⟩, ?_⟩
    change side a b i.val j.val (i.val+1) j.val = _
    unfold side
    rw [show (i.val + (i.val+1) - (j.val-j.val)) / 2 = i.val by omega,
      show (j.val+j.val+(i.val+1-i.val)) / 2 = j.val by omega]
    unfold square
    rw [dif_pos ⟨hi,hj⟩]

def edgeCode (t : Bool × J a b × I a b) : (grid a b).edgeSet := by
  obtain ⟨d,i,j⟩ := t
  have hi := small i
  have hj := bounds j
  cases d
  · let p := point a b i.val j.val (by omega) hj
    let q := point a b (i.val+1) j.val (by omega) hj
    exact ⟨s(p,q), (mem_edgeSet _).mpr (Or.inl ⟨rfl,rfl⟩)⟩
  · let p := point a b j.val i.val hj (by omega)
    let q := point a b j.val (i.val+1) hj (by omega)
    exact ⟨s(p,q), (mem_edgeSet _).mpr (Or.inr (Or.inl ⟨rfl,rfl⟩))⟩

lemma edges_onto : Function.Surjective (edgeCode (a := a) (b := b)) := by
  rintro ⟨e,he⟩
  induction e using Sym2.ind with
  | h p q =>
    have hp := bounds p.1
    have hp' := bounds p.2
    have hq := bounds q.1
    have hq' := bounds q.2
    have g : Near p.1.val p.2.val q.1.val q.2.val := (mem_edgeSet _).mp he
    rcases g with (⟨h,k⟩|⟨h,k⟩|⟨h,k⟩|⟨h,k⟩)
    · let z : J a b := ⟨p.1.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(false,z,p.2),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      left
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change p.1.val + 1 = q.1.val
          omega
        · change p.2.val = q.2.val
          omega
    · let z : J a b := ⟨p.2.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(true,z,p.1),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      left
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change p.1.val = q.1.val
          omega
        · change p.2.val + 1 = q.2.val
          omega
    · let z : J a b := ⟨q.1.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(false,z,q.2),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      right
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change q.1.val + 1 = p.1.val
          omega
        · change q.2.val = p.2.val
          omega
    · let z : J a b := ⟨q.2.val, Finset.mem_Ico.mpr (by omega)⟩
      refine ⟨(true,z,q.1),Subtype.ext ?_⟩
      apply Sym2.eq_iff.mpr
      right
      constructor
      · rfl
      · apply Prod.ext <;> apply Subtype.ext
        · change q.1.val = p.1.val
          omega
        · change q.2.val + 1 = p.2.val
          omega

lemma planar (hab : a < b) : IsPlanar (grid a b) := by
  obtain ⟨σ,hσ,hs⟩ := rotation hab
  have c := numComponents_le_one_of_connected hσ (connected hab)
  have v : Nat.card (B a b) ≤ cycleCount σ := by
    refine le_cycleCount_of_invariant (fun d : (grid a b).Dart => d.fst) hσ.fst_apply ?_
    intro p
    obtain ⟨q,hq,-⟩ := (arms hab p).1
    exact ⟨⟨(p,q),hq⟩,rfl⟩
  have f : Nat.card (Region a b) ≤ cycleCount (σ * dartSymm (grid a b)) := by
    refine le_cycleCount_of_invariant label (fun d => ?_) (labels_onto hab)
    simpa only [Perm.mul_apply, dartSymm_apply, Dart.symm_symm] using hs d.symm
  have e : Nat.card (grid a b).edgeSet ≤ Nat.card (Bool × J a b × I a b) :=
    Nat.card_le_card_of_surjective edgeCode edges_onto
  rw [card_edgeSet_eq_cycleCount] at e
  let n := (b-a).toNat
  have hI : Nat.card (I a b) = n + 1 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Icc]
    dsimp [n]
    omega
  have hJ : Nat.card (J a b) = n := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Int.card_Ico]
  have hB : Nat.card (B a b) = (n+1)*(n+1) := by rw [Nat.card_prod,hI]
  have hR : Nat.card (Region a b) = n*n+1 := by
    rw [Finite.card_option,Nat.card_prod,hJ]
  have hE : Nat.card (Bool × J a b × I a b) = 2 * (n * (n+1)) := by
    rw [Nat.card_prod,Nat.card_prod,hI,hJ,Nat.card_eq_fintype_card (α := Bool),Fintype.card_bool]
  rw [hB] at v
  rw [hR] at f
  rw [hE] at e
  have ar : (n+1)*(n+1) + (n*n+1) = 2 * (n*(n+1)) + 2 := by ring
  have hd := card_dart_eq_two_mul (grid a b)
  refine ⟨⟨σ,hσ,le_antisymm ?_ (eulerDefect_nonneg _ _)⟩⟩
  unfold eulerDefect
  omega

open OddGrid

def Inside (n : ℕ) (p : Pt) : Prop :=
  (-(n:ℤ) ≤ p.1 ∧ p.1 ≤ (n:ℤ)) ∧ (-(n:ℤ) ≤ p.2 ∧ p.2 ≤ (n:ℤ))

lemma inside_mono {m n : ℕ} (h : m ≤ n) {p : Pt} (g : Inside m p) : Inside n p := by
  unfold Inside at *
  omega

lemma eventually_inside (p : Pt) : ∃ n : ℕ, Inside n p :=
  ⟨p.1.natAbs + p.2.natAbs, by unfold Inside; omega⟩

lemma bounded {S : Pt → Prop} {p q : Pt} (h : Route S p q) :
    ∃ n : ℕ, Route (fun r => S r ∧ Inside n r) p q := by
  induction h with
  | nil h =>
    obtain ⟨n,g⟩ := eventually_inside p
    exact ⟨n,.nil ⟨h,g⟩⟩
  | @snoc q r h e g ih =>
    obtain ⟨n,k⟩ := ih
    obtain ⟨m,t⟩ := eventually_inside r
    exact ⟨max n m,(k.mono (fun _ u => ⟨u.1,inside_mono (le_max_left _ _) u.2⟩)).snoc
      e ⟨g,inside_mono (le_max_right _ _) t⟩⟩

abbrev Box (n : ℕ) := B (-(n:ℤ)) n
abbrev meshGraph (n : ℕ) := grid (-(n:ℤ)) n

def xy {n : ℕ} (p : Box n) : Pt := (p.1.val,p.2.val)
def pack {n : ℕ} (p : Pt) (h : Inside n p) : Box n := point _ _ p.1 p.2 h.1 h.2

lemma step_edge {n : ℕ} {p q : Box n} (h : Step (xy p) (xy q)) :
    (meshGraph n).Adj p q := by
  obtain ⟨⟨⟨x,y⟩,d⟩,h⟩ := h
  change Near p.1.val p.2.val q.1.val q.2.val
  cases d <;> simp [xy,dst,Prod.mk.injEq] at h <;> unfold Near <;> omega

variable {V E : Type}

def patch (n : ℕ) (tag : Pt → V) (v : V) (p : Pt) : Set (Box n) :=
  {z | Route (fun r => tag r = v ∧ Inside n r) p (xy z)}

lemma walk_patch {n : ℕ} {tag : Pt → V} {v : V} {p q : Pt}
    (h : Route (fun r => tag r = v ∧ Inside n r) p q) (hp : Inside n p) :
    ∀ z : Box n, xy z = q →
      RIn (meshGraph n) (patch n tag v p) (pack p hp) z := by
  induction h with
  | nil h =>
    intro z hz
    have e : z = pack p hp := Prod.ext
      (Subtype.ext (congrArg Prod.fst hz)) (Subtype.ext (congrArg Prod.snd hz))
    subst z
    exact Relation.ReflTransGen.refl
  | @snoc q r g e t ih =>
    intro z hz
    let w := pack q g.last.2
    have a : (meshGraph n).Adj w z := step_edge (by rw [hz]; exact e)
    have b : w ∈ patch n tag v p := g
    have c : z ∈ patch n tag v p := by
      change Route (fun x => tag x = v ∧ Inside n x) p (xy z)
      rw [hz]
      exact g.snoc e t
    exact (ih w rfl).tail a b c

lemma connected_patch {n : ℕ} {tag : Pt → V} {v : V} {p : Pt}
    (ht : tag p = v) (hp : Inside n p) :
    ConnSet (meshGraph n) (patch n tag v p) := by
  refine ⟨⟨pack p hp, Route.nil ⟨ht,hp⟩⟩, ?_⟩
  intro z hz w hw
  have reach (x : Box n) (hx : x ∈ patch n tag v p) :
      RIn (meshGraph n) (patch n tag v p) (pack p hp) x :=
    walk_patch (q := xy x) hx hp x rfl
  exact (reach z hz).symm.trans (reach w hw)

lemma patch_tag {n : ℕ} {tag : Pt → V} {v : V} {p : Pt} {z : Box n}
    (hz : z ∈ patch n tag v p) : tag (xy z) = v :=
  (Route.last (show Route (fun r => tag r = v ∧ Inside n r) p (xy z) from hz)).1

def active (G : SimpleGraph V) : Set V := {v | ∃ w, G.Adj v w}

lemma layout_planar [Fintype V] [Fintype E] (G : SimpleGraph V) (a b : E → V)
    (l : Layout a b)
    (cover : ∀ u v, G.Adj u v → ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u)) :
    IsPlanar (G.induce (active G)) := by
  let L (e : E) := if l.dir e then (l.link e).1 else dst (l.link e)
  let R (e : E) := if l.dir e then dst (l.link e) else (l.link e).1
  have bound (e : E) : ∃ n : ℕ,
      Route (fun r => l.tag r = a e ∧ Inside n r) (l.root (a e)) (L e) ∧
      Route (fun r => l.tag r = b e ∧ Inside n r) (l.root (b e)) (R e) := by
    obtain ⟨m,h⟩ := bounded (l.left e)
    obtain ⟨n,g⟩ := bounded (l.right e)
    exact ⟨max m n, h.mono (fun _ u => ⟨u.1,inside_mono (le_max_left _ _) u.2⟩),
      g.mono (fun _ u => ⟨u.1,inside_mono (le_max_right _ _) u.2⟩)⟩
  choose size hs using bound
  let n := Finset.univ.sup size + 1
  have le (e : E) : size e ≤ n :=
    le_trans (Finset.le_sup (f := size) (Finset.mem_univ e)) (Nat.le_succ _)
  have left (e : E) :
      Route (fun r => l.tag r = a e ∧ Inside n r) (l.root (a e)) (L e) :=
    (hs e).1.mono (fun _ u => ⟨u.1,inside_mono (le e) u.2⟩)
  have right (e : E) :
      Route (fun r => l.tag r = b e ∧ Inside n r) (l.root (b e)) (R e) :=
    (hs e).2.mono (fun _ u => ⟨u.1,inside_mono (le e) u.2⟩)
  let P (v : V) := patch n l.tag v (l.root v)
  have good (v : active G) : ConnSet (meshGraph n) (P v.val) := by
    obtain ⟨w,hw⟩ := (show ∃ w, G.Adj v.val w from v.property)
    obtain ⟨e,⟨h,-⟩ | ⟨-,h⟩⟩ := cover v.val w hw
    · rw [← h]
      unfold P
      exact connected_patch (left e).rev.last.1 (left e).rev.last.2
    · rw [← h]
      unfold P
      exact connected_patch (right e).rev.last.1 (right e).rev.last.2
  have joined (e : E) :
      ∃ u ∈ P (a e), ∃ v ∈ P (b e), (meshGraph n).Adj u v := by
    refine ⟨pack (L e) (left e).last.2,left e,pack (R e) (right e).last.2,right e,?_⟩
    apply step_edge
    change Step (L e) (R e)
    refine ⟨l.link e,?_⟩
    cases h : l.dir e <;> simp [L,R,h]
  have pos : 0 < n := Nat.succ_pos _
  apply isPlanar_of_minorModel (planar (show -(n:ℤ) < (n:ℤ) by omega))
  refine { branch := fun v => (P v.val).toFinset
           branch_nonempty := ?_
           branch_connected := ?_
           branch_disjoint := ?_
           branch_adjacent := ?_ }
  · intro v
    obtain ⟨z,hz⟩ := (good v).1
    exact ⟨z,Set.mem_toFinset.mpr hz⟩
  · intro v
    rw [← connSet_iff_induce_connected, Set.coe_toFinset]
    exact good v
  · intro v w h
    apply Finset.disjoint_left.mpr
    intro z hz hw
    have h₁ : z ∈ patch n l.tag v.val (l.root v.val) := Set.mem_toFinset.mp hz
    have h₂ : z ∈ patch n l.tag w.val (l.root w.val) := Set.mem_toFinset.mp hw
    exact h (Subtype.ext ((patch_tag h₁).symm.trans (patch_tag h₂)))
  · intro v w h
    obtain ⟨e,he⟩ := cover v.val w.val h
    obtain ⟨u,hu,z,hz,huz⟩ := joined e
    rcases he with ⟨hv,hw⟩|⟨hw,hv⟩
    · rw [hv] at hu
      rw [hw] at hz
      exact ⟨u,Set.mem_toFinset.mpr hu,z,Set.mem_toFinset.mpr hz,huz⟩
    · rw [hv] at hz
      rw [hw] at hu
      exact ⟨z,Set.mem_toFinset.mpr hz,u,Set.mem_toFinset.mpr hu,huz.symm⟩

lemma triangle_free (G : SimpleGraph V) (hg : ((4 : ℕ) : ℕ∞) ≤ G.egirth) :
    G.CliqueFree 3 := by
  by_contra nh
  have hc : (⊤ : SimpleGraph (Fin 3)) ⊑ G :=
    (not_cliqueFree_iff_top_isContained 3).mp nh
  have h := hg.trans hc.egirth_le
  rw [egirth_top (α := Fin 3) (by simp [ENat.card_eq_coe_fintype_card])] at h
  norm_num at h

lemma color [Fintype V] (G : SimpleGraph V)
    (hp : OMA.S_opg_mapping_planar_graphs_to_odd_cycles.IsPlanar G)
    (hg : ((4 : ℕ) : ℕ∞) ≤ G.egirth) : Nonempty (G →g cycleGraph 3) := by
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
    let _ : Nonempty V := ⟨a (Classical.choice he)⟩
    obtain ⟨l⟩ := makeLayout a b (fun e => (adj e).ne) p f ha hb hp' hf
      (fun e t h₁ h₂ => havoid e t ⟨h₁,h₂⟩)
      (fun e d h t u h₁ h₂ h₃ h₄ => hdis e d h t u ⟨h₁,h₂⟩ ⟨h₃,h₄⟩)
    have cover (u v : V) (h : G.Adj u v) :
        ∃ e, (a e = u ∧ b e = v) ∨ (a e = v ∧ b e = u) := by
      let e : G.edgeSet := ⟨s(u,v),(mem_edgeSet G).mpr h⟩
      exact ⟨e,Sym2.eq_iff.mp (show s(a e,b e) = s(u,v) from hpair e)⟩
    let emb : G.induce (active G) ↪g G := Embedding.induce (active G)
    have ht := triangle_free (G.induce (active G)) (hg.trans emb.isContained.egirth_le)
    obtain ⟨c⟩ := Grotzsch.grotzsch _ (layout_planar G a b l cover) ht
    rw [cycleGraph_three_eq_top]
    refine ⟨⟨fun x => if h : x ∈ active G then c ⟨x,h⟩ else 0, ?_⟩⟩
    intro u v huv
    have hu : u ∈ active G := ⟨v,huv⟩
    have hv : v ∈ active G := ⟨u,huv.symm⟩
    simp only [dif_pos hu,dif_pos hv]
    exact c.map_rel' (show (G.induce (active G)).Adj ⟨u,hu⟩ ⟨v,hv⟩ from huv)
  · exact ⟨⟨fun _ => 0,fun {u v} h => (he ⟨⟨s(u,v),(mem_edgeSet G).mpr h⟩⟩).elim⟩⟩

end SquareMesh
end
end

theorem OMA.solution : OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R1_H1_R1.H2 := by
  intro V _ G _ hp hg _
  exact SquareMesh.color G hp hg
