import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Card

/-!
Split the five pair-graphs of H4.R1.H3.R1.H3.R1.H2 into four cases:
- H1: P0 or P1 (incident to vertex 0)
- H2: P4 ({4,6}, {5,6})
- H3: P2 ({1,6}, {2,6})
- H4: P3 ({1,6}, {4,6})
-/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ P T R : Finset (Finset (Fin 7)),
    (P = {{0,1},{0,2},{0,3},{4,5},{0,6},{1,6}} ∨
     P = {{0,1},{0,2},{0,3},{4,5},{0,6},{4,6}}) →
    R ⊆ T → T.card + R.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ t ∈ R, 6 ∈ t ∧ ∀ p ∈ P, ¬ p ⊆ t) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card +
      (R.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r) ∧
      ∀ r ∈ R, 2 ≤ (univ.filter (fun i => L i = r)).card) → False

def H2 : Prop :=
  ∀ P T R : Finset (Finset (Fin 7)),
    P = {{0,1},{0,2},{0,3},{4,5},{4,6},{5,6}} →
    R ⊆ T → T.card + R.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ t ∈ R, 6 ∈ t ∧ ∀ p ∈ P, ¬ p ⊆ t) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card +
      (R.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r) ∧
      ∀ r ∈ R, 2 ≤ (univ.filter (fun i => L i = r)).card) → False

def H3 : Prop :=
  ∀ P T R : Finset (Finset (Fin 7)),
    P = {{0,1},{0,2},{0,3},{4,5},{1,6},{2,6}} →
    R ⊆ T → T.card + R.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ t ∈ R, 6 ∈ t ∧ ∀ p ∈ P, ¬ p ⊆ t) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card +
      (R.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r) ∧
      ∀ r ∈ R, 2 ≤ (univ.filter (fun i => L i = r)).card) → False

def H4 : Prop :=
  ∀ P T R : Finset (Finset (Fin 7)),
    P = {{0,1},{0,2},{0,3},{4,5},{1,6},{4,6}} →
    R ⊆ T → T.card + R.card = 8 → (∀ t ∈ T, t.card = 3) →
    (∀ t ∈ R, 6 ∈ t ∧ ∀ p ∈ P, ¬ p ⊆ t) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card +
      (R.filter (fun t => a ∈ t)).card = if a = 6 then 6 else 5) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ ((((univ : Finset (Fin 7)).erase 6).image
        fun a => ({a} : Finset (Fin 7))) ∪ P ∪ T), ∃ i, L i = r) ∧
      ∀ r ∈ R, 2 ≤ (univ.filter (fun i => L i = r)).card) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1.H2 := by
  intro h1 h2 h3 h4 P T R hP hRT hcard hT3 hR hdeg hex
  rcases hP with hP0 | hP1 | hP2 | hP3 | hP4
  · exact h1 P T R (Or.inl hP0) hRT hcard hT3 hR hdeg hex
  · exact h1 P T R (Or.inr hP1) hRT hcard hT3 hR hdeg hex
  · exact h3 P T R hP2 hRT hcard hT3 hR hdeg hex
  · exact h4 P T R hP3 hRT hcard hT3 hR hdeg hex
  · exact h2 P T R hP4 hRT hcard hT3 hR hdeg hex

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H2_R1
