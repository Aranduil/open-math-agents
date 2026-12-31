/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import OMAReductions.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3
import Mathlib

/-!
# Reduction of the master step `R1.H1.R3.H2` (rainbow linear forest with prescribed vertex)
to the pendant-free core

This reduction proves the case where the prescribed vertex `v` belongs to a two-point color
outright (by strong induction on the total color size, with a pendant-peeling construction
proven inline) and reduces the remaining case — prescribed vertices free of two-point
colors — to the single hypothesis `H1`.
-/

namespace OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R3

open SimpleGraph

/-- The HP (all-but-one Hall) condition on a color family. -/
private def HPc {T B : Type} [Fintype T] [DecidableEq B] (A : T → Finset B) : Prop :=
  ∀ S : Finset B,
    (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card ≤ S.card

/-- The RF conclusion: a rainbow linear forest (pairs valid, injective, acyclic, max
degree ≤ 2) with prescribed vertex `v` non-interior. -/
private def RF {T B : Type} [Fintype T] [DecidableEq B] (A : T → Finset B) (e : T → B × B) (v : B) : Prop :=
  (∀ t, (e t).1 ∈ A t ∧ (e t).2 ∈ A t ∧ (e t).1 ≠ (e t).2) ∧
  Function.Injective (fun t => s((e t).1, (e t).2)) ∧
  (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).IsAcyclic ∧
  (∀ x a b c : B,
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x a →
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x b →
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x c →
    a = b ∨ a = c ∨ b = c) ∧
  (∀ a b : B,
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v a →
    (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v b → a = b)

/-- The two-point-color case: if the prescribed vertex `v` sits in a two-point color of
the HP family, the rainbow linear forest prescribed at `v` exists. -/
def H1 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    HPc A →
    ∀ v : B,
      (∃ t0 : T, (A t0).card = 2 ∧ v ∈ A t0) →
      ∃ e : T → B × B, RF A e v

/-- The pendant-free case: if the prescribed vertex `v` lies in no two-point color of the
HP family, the rainbow linear forest prescribed at `v` exists. -/
def H2 : Prop :=
  ∀ (T B : Type) [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B] (A : T → Finset B),
    HPc A →
    ∀ v : B,
      (∀ t : T, (A t).card = 2 → v ∉ A t) →
      ∃ e : T → B × B, RF A e v

variable {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

section ResidualCounting
variable {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

/-- The counting functional `N(S) = #{colors with at most one point outside S}` (the
left-hand side of the HP condition). -/
private noncomputable def cnt (A : T → Finset B) (S : Finset B) : ℕ :=
  (Finset.univ.filter (fun t : T => ((A t) \ S).card ≤ 1)).card

lemma cnt_le_card (A : T → Finset B) (hHP : HPc A) (S : Finset B) : cnt A S ≤ S.card :=
  hHP S

/-- `(X \ {p}) \ S = X \ (S ∪ {p})` — the pendant-residual counting identity. -/
private lemma sdiff_insert_eq (X : Finset B) (S : Finset B) (p : B) :
    ((X \ {p}) \ S) = X \ (S ∪ {p}) := by
  ext x
  simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_singleton]
  tauto
/-- The key split: the count at `S ∪ {p}` is `1 +` the residual count over
`{t // t ≠ t0}` — the pendant color `t0 = {p, w}` is counted there unconditionally
(its leftover is the single point `w`), while every other color satisfies the same
condition as the residual one (`p ∉ A t \ {p}`, so
`(A t \ {p}) \ (S ∪ {p}) = (A t \ {p}) \ S` exactly). -/
theorem cnt_split (A : T → Finset B) (t0 : T) (p w : B) (hw : A t0 = {p, w}) (S : Finset B) :
    cnt A (S ∪ {p}) =
      1 + (Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
        ((A t.val \ {p}) \ S).card ≤ 1)).card := by
  classical
  have ht0 : ((A t0 \ (S ∪ {p})).card ≤ 1) := by
    rw [hw]
    refine' Finset.card_le_one.mpr (fun x ha y hb => _)
    rw [Finset.mem_sdiff] at ha hb
    obtain ⟨ha11, ha12⟩ := ha
    obtain ⟨hb11, hb12⟩ := hb
    simp at ha11 hb11
    rcases ha11 with h1 | h2
    · rcases hb11 with h3 | h4
      · rw [h1] at ha12; simp at ha12
      · rw [h1] at ha12; simp at ha12
    · rcases hb11 with h3 | h4
      · rw [h3] at hb12; simp at hb12
      · exact h2.trans h4.symm
  have hbridge : ∀ t : T, ((A t \ (S ∪ {p})).card ≤ 1) ↔ (((A t \ {p}) \ S).card ≤ 1) := by
    intro t
    rw [← sdiff_insert_eq]
  have ht0' := (hbridge t0).mp ht0
  have hswap : Finset.univ.filter (fun t : T => (((A t \ {p}) \ S).card ≤ 1)) =
      Finset.univ.filter (fun t : T => ((((A t \ {p}) \ S).card ≤ 1) ∧ t = t0)) ∪
      Finset.univ.filter (fun t : T => ((((A t \ {p}) \ S).card ≤ 1) ∧ t ≠ t0)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_union, true_and]
    by_cases hx : x = t0
    · simp [hx, ht0']
    · simp [hx]
  have hd1 : Disjoint
      (Finset.univ.filter (fun t : T => ((((A t \ {p}) \ S).card ≤ 1) ∧ t = t0)))
      (Finset.univ.filter (fun t : T => ((((A t \ {p}) \ S).card ≤ 1) ∧ t ≠ t0))) := by
    rw [Finset.disjoint_iff_ne]
    intro a ha b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    exact Ne.symm (fun h : b = a => hb.2 (h.trans ha.2))
  have hc1 : (Finset.univ.filter (fun t : T =>
      ((((A t \ {p}) \ S).card ≤ 1) ∧ t = t0))).card = 1 := by
    rw [Finset.card_eq_one]
    refine ⟨t0, ?_⟩
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_singleton, true_and]
    by_cases hx : x = t0
    · simp [hx, ht0']
    · simp [hx]
  have hcard : (Finset.univ.filter (fun t : T =>
        ((((A t \ {p}) \ S).card ≤ 1) ∧ t ≠ t0))).card
      = (Finset.univ.filter (fun t' : {t : T // t ≠ t0} =>
        (((A t'.val) \ {p}) \ S).card ≤ 1)).card := by
    refine Finset.card_bij (fun a ha => ⟨a, (Finset.mem_filter.mp ha).2.2⟩) ?_ ?_ ?_
    · intro a ha
      obtain ⟨hu, hc, hne⟩ := Finset.mem_filter.mp ha
      exact Finset.mem_filter.2 ⟨Finset.mem_univ (α := {t : T // t ≠ t0}) ⟨a, hne⟩, hc⟩
    · intro a ha b hb h
      exact congrArg Subtype.val h
    · intro b hb
      obtain ⟨hu, hc⟩ := Finset.mem_filter.mp hb
      have hw : b.val ∈ Finset.univ.filter (fun t : T =>
          ((((A t \ {p}) \ S).card ≤ 1) ∧ t ≠ t0)) :=
        Finset.mem_filter.2 ⟨Finset.mem_univ b.val, hc, b.property⟩
      exact ⟨b.val, hw, Subtype.eta b b.property⟩
  have heq : (Finset.univ.filter (fun t : T => ((A t \ (S ∪ {p})).card ≤ 1)))
      = (Finset.univ.filter (fun t : T => ((((A t \ {p}) \ S).card ≤ 1)))) := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hbridge t
  simp only [cnt, heq]
  rw [hswap, Finset.card_union_eq_card_add_card.mpr hd1, hc1, hcard]

/-- **Residual HP** (peeling a two-point color): dropping the color `t0 = {p, w}` and
removing `p` from every other color preserves the Hall condition — the peeled color is
counted at every `S ∪ {p}` (its leftover is the single point `w`), paying the +1 budget:
the residual count equals `N(S ∪ {p}) − 1 ≤ |S ∪ {p}| − 1 ≤ |S|`. -/
theorem resHP (A : T → Finset B) (t0 : T) (p w : B) (hw : A t0 = {p, w})
    (hHP : HPc A) :
    HPc (fun t : {t : T // t ≠ t0} => (A t.val) \ {p}) := by
  intro S
  show (Finset.univ.filter (fun t : {t : T // t ≠ t0} =>
      (((A t.val) \ {p}) \ S).card ≤ 1)).card ≤ S.card
  have h1 := cnt_split A t0 p w hw S
  have h2' := hHP (S ∪ {p})
  have h3 : (S ∪ {p}).card ≤ S.card + 1 := by
    rw [Finset.union_singleton]
    exact Finset.card_insert_le p S
  simp only [cnt] at h1 h2'
  omega

end ResidualCounting

section Assembly
variable {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]

/-- The partner point of a two-point color at its prescribed point: the prescribed point
may never equal its partner (the color has exactly two points). -/
private lemma two_point_color_partner {T B : Type} [DecidableEq B] {A : T → Finset B}
    {t0 : T} {v : B} (hcard : (A t0).card = 2) (hv : v ∈ A t0) :
    ∃ w : B, v ≠ w ∧ A t0 = {v, w} := by
  have hsd : (A t0 \ {v}).card = 1 := by
    have hi : {v} ∩ A t0 = {v} := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      exact ⟨fun h => h.1, fun h => ⟨h, h.symm ▸ hv⟩⟩
    rw [Finset.card_sdiff, hcard, hi, Finset.card_singleton]
  obtain ⟨w, hW⟩ := Finset.card_eq_one.mp hsd
  refine ⟨w, ?_, ?_⟩
  · intro hvw
    have hwmem : w ∈ A t0 \ {v} := by
      rw [hW]
      exact Finset.mem_singleton_self w
    rw [← hvw] at hwmem
    exact (Finset.mem_sdiff.mp hwmem).2 (Finset.mem_singleton_self v)
  · ext x
    constructor
    · intro hx
      -- `hx : x ∈ A t0`: show `x ∈ {v, w}`
      by_cases hxv : x = v
      · rw [hxv]
        exact Finset.mem_insert_self v {w}
      · have hxs : x ∈ A t0 \ {v} :=
          Finset.mem_sdiff.2 ⟨hx, Finset.mem_singleton.not.mpr hxv⟩
        rw [hW] at hxs
        rw [Finset.mem_singleton.mp hxs]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self w)
    · intro hx
      -- `hx : x ∈ {v, w}`: show `x ∈ A t0`
      rcases (Finset.mem_insert.mp hx) with hxe | hx
      · rw [hxe]
        exact hv
      · have hwmem : w ∈ A t0 \ {v} := by
          rw [hW]
          exact Finset.mem_singleton_self w
        simp only [Finset.mem_sdiff] at hwmem
        rw [Finset.mem_singleton.mp hx]
        exact hwmem.1

/-- **Pendant glue**: given a residual rainbow forest for the family `t ↦ (A t) \ {v}`
over the indices `t ≠ t0`, prescribed at the vertex `w`, with the color `t0 = {v, w}`
carrying the pendant edge `(v, w)`, the glued edge selection on the full index type is
again a rainbow linear forest prescribed at `v`. This is exactly the induction step of
the peeling construction: the acyclicity (the glued edge joins `v`, isolated in the
residual forest, to `w`) comes out of Mathlib's `IsAcyclic.sup_edge_of_not_reachable`,
and the degree bound at the glue vertex comes from the prescription at `w`. -/
private lemma pendant_glue {T B : Type} [Fintype T] [DecidableEq T] [Fintype B] [DecidableEq B]
    {t0 : T} {v w : B} (hvw : v ≠ w) (A : T → Finset B) (e : T → B × B)
    (hvA : v ∈ A t0) (hwA : w ∈ A t0)
    (he0 : e t0 = (v, w))
    (e1 : {t : T // t ≠ t0} → B × B)
    (he1 : ∀ (t : T) (ht : t ≠ t0), e t = e1 ⟨t, ht⟩)
    (hrf1 : RF (fun t' : {t : T // t ≠ t0} => (A t'.val) \ {v}) e1 w) :
    RF A e v := by
  obtain ⟨hval1, hinj1, hacy1, hdeg1, hpres1⟩ := hrf1
  set G1 : SimpleGraph B := SimpleGraph.fromRel
      (fun x y : B => ∃ t' : {t : T // t ≠ t0}, e1 t' = (x, y)) with hG1def
  -- every residual edge endpoint differs from `v` (the residual colors exclude `v`)
  have hnv : ∀ t' : {t : T // t ≠ t0}, (e1 t').1 ≠ v ∧ (e1 t').2 ≠ v := by
    intro t'
    obtain ⟨hmem1, hmem2, _⟩ := hval1 t'
    have hnot : ∀ (z : B) (hz : z ∈ (A t'.val) \ {v}), z ≠ v := by
      intro z hz
      simp only [Finset.mem_sdiff, Finset.mem_singleton] at hz
      exact hz.2
    exact ⟨fun hc => (hnot _ hmem1) hc, fun hc => (hnot _ hmem2) hc⟩
  -- `v` is isolated in the residual forest
  have hiso : ∀ y : B, ¬ G1.Adj v y := by
    intro y h
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨_, (⟨t', ht⟩ | ⟨t', ht⟩)⟩
    · exact (hnv t').1 (congrArg Prod.fst ht)
    · exact (hnv t').2 (congrArg Prod.snd ht)
  -- adjacency in the glued graph: either a residual forest edge or the pendant edge
  have hdecomp : ∀ x z : B,
      (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x z →
      G1.Adj x z ∨ (x = v ∧ z = w) ∨ (x = w ∧ z = v) := by
    intro x z h
    rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨hne, (⟨t, ht⟩ | ⟨t, ht⟩)⟩
    · by_cases hte : t = t0
      · right
        rw [hte, he0] at ht
        simp only [Prod.mk.injEq] at ht
        exact Or.inl ⟨ht.1.symm, ht.2.symm⟩
      · left
        rw [he1 t hte] at ht
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨⟨t, hte⟩, ht⟩⟩
    · by_cases hte : t = t0
      · right
        rw [hte, he0] at ht
        simp only [Prod.mk.injEq] at ht
        exact Or.inr ⟨ht.2.symm, ht.1.symm⟩
      · left
        rw [he1 t hte] at ht
        exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inr ⟨⟨t, hte⟩, ht⟩⟩
  -- the glued graph is the residual forest plus the pendant edge
  have hGeq : (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y)))
      = G1 ⊔ SimpleGraph.edge v w := by
    ext x y
    rw [SimpleGraph.fromRel_adj, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
    constructor
    · rintro ⟨hne, (⟨t, ht⟩ | ⟨t, ht⟩)⟩
      · by_cases hte : t = t0
        · right
          rw [hte, he0] at ht
          simp only [Prod.mk.injEq] at ht
          exact ⟨Or.inl ⟨ht.1.symm, ht.2.symm⟩, hne⟩
        · left
          rw [he1 t hte] at ht
          exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inl ⟨⟨t, hte⟩, ht⟩⟩
      · by_cases hte : t = t0
        · right
          rw [hte, he0] at ht
          simp only [Prod.mk.injEq] at ht
          exact ⟨Or.inr ⟨ht.2.symm, ht.1.symm⟩, hne⟩
        · left
          rw [he1 t hte] at ht
          exact (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hne, Or.inr ⟨⟨t, hte⟩, ht⟩⟩
    · rintro (h | hp)
      · rcases (SimpleGraph.fromRel_adj _ _ _).mp h with ⟨hne, (⟨t', ht⟩ | ⟨t', ht⟩)⟩
        · exact ⟨hne, Or.inl ⟨t'.val, by rw [he1 t'.val t'.property]; exact ht⟩⟩
        · exact ⟨hne, Or.inr ⟨t'.val, by rw [he1 t'.val t'.property]; exact ht⟩⟩
      · obtain ⟨hp1, hp2⟩ := hp
        rcases hp1 with (⟨hx, hy⟩ | ⟨hx, hy⟩)
        · exact ⟨hp2, Or.inl ⟨t0, by rw [he0, hx, hy]⟩⟩
        · exact ⟨hp2, Or.inr ⟨t0, by rw [he0, hy, hx]⟩⟩
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- every glued edge is valid
    intro t
    by_cases ht : t = t0
    · rw [ht, he0]
      exact ⟨hvA, hwA, hvw⟩
    · rw [he1 t ht]
      have h := hval1 ⟨t, ht⟩
      simp only [Finset.mem_sdiff] at h
      exact ⟨h.1.1, h.2.1.1, h.2.2⟩
  · -- injectivity
    intro a b hab
    have hab' : s((e a).1, (e a).2) = s((e b).1, (e b).2) := hab
    clear hab
    by_cases ha : a = t0
    · by_cases hb : b = t0
      · rw [ha, hb]
      · rw [ha, he0, he1 b hb, Sym2.eq_iff] at hab'
        rcases hab' with (⟨h1, _⟩ | ⟨h2, _⟩)
        · exact absurd h1.symm (hnv ⟨b, hb⟩).1
        · exact absurd h2.symm (hnv ⟨b, hb⟩).2
    · by_cases hb : b = t0
      · rw [hb, he0, he1 a ha, Sym2.eq_iff] at hab'
        rcases hab' with (⟨h1, _⟩ | ⟨h2, h2b⟩)
        · exact absurd h1 (hnv ⟨a, ha⟩).1
        · exact absurd h2b (hnv ⟨a, ha⟩).2
      · rw [he1 a ha, he1 b hb] at hab'
        exact congrArg Subtype.val (hinj1 hab')
  · -- acyclicity: the glued edge joins the isolated vertex `v` to `w`
    have hnreach : ¬ G1.Reachable v w := by
      rintro ⟨p⟩
      cases p with
      | nil => exact absurd rfl hvw
      | @cons _ y _ h2 _ => exact hiso y h2
    rw [hGeq]
    exact hacy1.sup_edge_of_not_reachable hnreach
  · -- degree at most 2 at every vertex
    intro x a b c ha hb hc
    by_cases hxv : x = v
    · rw [hxv] at ha hb hc
      have hz : ∀ z : B,
          (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v z → z = w := by
        intro z h
        rcases hdecomp v z h with h1 | h2
        · exact absurd h1 (hiso z)
        · rcases h2 with ⟨_, hz1⟩ | ⟨_, hz1⟩
          · exact hz1
          · exact absurd hz1 (Ne.symm ((SimpleGraph.fromRel_adj _ _ _).mp h).1)
      exact Or.inl ((hz a ha).trans (hz b hb).symm)
    · by_cases hxw : x = w
      · rw [hxw] at ha hb hc
        have hz : ∀ z : B,
            (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj w z →
            z = v ∨ G1.Adj w z := by
          intro z h
          rcases hdecomp w z h with h1 | h2
          · exact Or.inr h1
          · rcases h2 with ⟨_, hw1⟩ | ⟨_, hz1⟩
            · exact absurd hw1 (Ne.symm ((SimpleGraph.fromRel_adj _ _ _).mp h).1)
            · exact Or.inl hz1
        by_cases hap : a = v
        · by_cases hbp : b = v
          · exact Or.inl (hap.trans hbp.symm)
          · by_cases hcp : c = v
            · exact Or.inr (Or.inl (hap.trans hcp.symm))
            · rcases hz b hb with hbe | hb1
              · exact absurd hbe hbp
              · rcases hz c hc with hce | hc1
                · exact absurd hce hcp
                · exact Or.inr (Or.inr (hpres1 b c hb1 hc1))
        · by_cases hbp : b = v
          · by_cases hcp : c = v
            · exact Or.inr (Or.inr (hbp.trans hcp.symm))
            · rcases hz a ha with hae | ha1
              · exact absurd hae hap
              · rcases hz c hc with hce | hc1
                · exact absurd hce hcp
                · exact Or.inr (Or.inl (hpres1 a c ha1 hc1))
          · by_cases hcp : c = v
            · rcases hz a ha with hae | ha1
              · exact absurd hae hap
              · rcases hz b hb with hbe | hb1
                · exact absurd hbe hbp
                · exact Or.inl (hpres1 a b ha1 hb1)
            · rcases hz a ha with hae | ha1
              · exact absurd hae hap
              · rcases hz b hb with hbe | hb1
                · exact absurd hbe hbp
                · exact Or.inl (hpres1 a b ha1 hb1)
      · -- `x` is in the residual forest only
        have hall1 : ∀ z : B,
            (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj x z →
            G1.Adj x z := by
          intro z h
          rcases hdecomp x z h with h1 | h2
          · exact h1
          · rcases h2 with ⟨hv1, _⟩ | ⟨hw1, _⟩
            · exact absurd hv1 hxv
            · exact absurd hw1 hxw
        exact hdeg1 x a b c (hall1 a ha) (hall1 b hb) (hall1 c hc)
  · -- the prescribed vertex keeps degree at most one: only the pendant edge
    intro a b ha hb
    have hz : ∀ z : B,
        (SimpleGraph.fromRel (fun x y : B => ∃ t : T, e t = (x, y))).Adj v z → z = w :=
      fun z h => by
        rcases hdecomp v z h with h1 | h2
        · exact absurd h1 (hiso z)
        · rcases h2 with ⟨_, hz1⟩ | ⟨_, hz1⟩
          · exact hz1
          · exact absurd hz1 (Ne.symm ((SimpleGraph.fromRel_adj _ _ _).mp h).1)
    rw [hz a ha, hz b hb]

end Assembly

/-- The master implication. Every prescribed vertex either sits in a two-point color of
`A` (peel that color through `resHP`, delete the prescribed point from every other color,
and read the residual family's prescribed partner `w` off `H1` or `H2` — whichever case
`w` falls into) or lies in no two-point color (`H2` directly). The residual family is
again an HP family and the glue `pendant_glue` transports the residual forest back, so no
induction on a family measure is needed: the two hypotheses apply directly at the peel
point. -/
theorem main : H1 → H2 → OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3.H2 := by
  intro hA hB T B _ _ _ _ A hHP v
  classical
  by_cases hex : ∃ t0 : T, (A t0).card = 2 ∧ v ∈ A t0
  · -- Case A: peel the two-point color `t0 = {v, w}` at the prescribed point `v`.
    obtain ⟨t0, hcard, hv⟩ := hex
    obtain ⟨w, hwne, hA0⟩ := two_point_color_partner hcard hv
    have hHP' := resHP A t0 v w hA0 hHP
    by_cases hw2 : ∃ t' : {t : T // t ≠ t0}, ((A t'.val) \ {v}).card = 2 ∧ w ∈ (A t'.val) \ {v}
    · -- the partner `w` sits in a residual two-point color: `H1` on the residual family
      obtain ⟨t', hc2, hwm⟩ := hw2
      obtain ⟨e1, hrf1⟩ := hA _ _
        (fun t' : {t : T // t ≠ t0} => (A t'.val) \ {v}) hHP' w ⟨t', hc2, hwm⟩
      refine ⟨fun t => if ht : t = t0 then (v, w) else e1 ⟨t, ht⟩, ?_⟩
      exact pendant_glue hwne A (fun t => if ht : t = t0 then (v, w) else e1 ⟨t, ht⟩)
        hv (by rw [hA0]; simp) (by simp) e1
        (fun t ht => by
          show (if ht' : t = t0 then (v, w) else e1 ⟨t, ht'⟩) = e1 ⟨t, ht⟩
          rw [dif_neg ht])
        hrf1
    · -- the partner `w` lies in no residual two-point color: `H2` on the residual family
      obtain ⟨e1, hrf1⟩ := hB _ _
        (fun t' : {t : T // t ≠ t0} => (A t'.val) \ {v}) hHP' w
        (fun t' hc2 hwm => hw2 ⟨t', hc2, hwm⟩)
      refine ⟨fun t => if ht : t = t0 then (v, w) else e1 ⟨t, ht⟩, ?_⟩
      exact pendant_glue hwne A (fun t => if ht : t = t0 then (v, w) else e1 ⟨t, ht⟩)
        hv (by rw [hA0]; simp) (by simp) e1
        (fun t ht => by
          show (if ht' : t = t0 then (v, w) else e1 ⟨t, ht'⟩) = e1 ⟨t, ht⟩
          rw [dif_neg ht])
        hrf1
  · -- Case B: the prescribed vertex lies in no two-point color: `H2` directly.
    exact hB T B A hHP v (fun t ht2 hvm => hex ⟨t, ht2, hvm⟩)

end OMA.R_WrittenOnTheWallII_GraphConjecture40_conjecture40_R1_H1_R3_H2_R3