import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1

/- Split H3.R1.H3 into three Aut(P)-invariant subcases by the number of triples in T containing {0, 3}. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1

def H1 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{3,4},{3,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (T.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card = 0 → False

def H2 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{3,4},{3,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (T.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card = 1 → False

def H3 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{3,4},{3,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    2 ≤ (T.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card → False

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1.H3 := by
  intro h1 h2 h3 T; dsimp only; intro hTcard hT3 hdeg hsubP hex
  by_cases hc0 : (T.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card = 0
  · exact h1 T hTcard hT3 hdeg hsubP hex hc0
  · by_cases hc1 : (T.filter (fun t => (0 : Fin 7) ∈ t ∧ (3 : Fin 7) ∈ t)).card = 1
    · exact h2 T hTcard hT3 hdeg hsubP hex hc1
    · exact h3 T hTcard hT3 hdeg hsubP hex (by omega)

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1
