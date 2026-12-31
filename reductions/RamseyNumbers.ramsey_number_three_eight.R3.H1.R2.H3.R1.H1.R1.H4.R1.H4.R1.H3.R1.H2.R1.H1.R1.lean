import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1

/- Split H3.R1.H2.R1.H1 into four Aut(P)-invariant subcases by |T ∩ {{0,2,6},{1,3,6}}| and |T ∩ {{0,3,6},{1,2,6}}|. -/

open Finset SimpleGraph
open scoped Classical

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7)))).card = 0 →
    ((T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card = 0 ∧
      (T ∩ ({{0,3,6},{1,2,6}} : Finset (Finset (Fin 7)))).card ≤ 1) → False

def H2 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7)))).card = 0 →
    ((T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card = 1 ∧
      (T ∩ ({{0,3,6},{1,2,6}} : Finset (Finset (Fin 7)))).card = 0) → False

def H3 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7)))).card = 0 →
    ((T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card = 1 ∧
      1 ≤ (T ∩ ({{0,3,6},{1,2,6}} : Finset (Finset (Fin 7)))).card) → False

def H4 : Prop :=
  ∀ (T : Finset (Finset (Fin 7))),
    let P : Finset (Finset (Fin 7)) := {{0,1},{0,2},{1,3},{4,5}}
    T.card = 9 → (∀ t ∈ T, t.card = 3) →
    (∀ a, (P.filter (fun p => a ∈ p)).card + (T.filter (fun t => a ∈ t)).card = 5) →
    (∀ t ∈ T, (P.filter (fun p => p ⊆ t)).card ≤ 1) →
    (∃ (G : SimpleGraph (Fin 21)) (L : Fin 21 → Finset (Fin 7)), G.CliqueFree 3 ∧
      (∀ i j, G.Adj i j → Disjoint (L i) (L j)) ∧
      (∀ I : Finset (Fin 21), Gᶜ.IsClique I → I.card ≤ (I.biUnion L).card) ∧
      (∀ r ∈ insert univ (((univ : Finset (Fin 7)).image (fun a => ({a} : Finset (Fin 7)))) ∪
        P ∪ T), ∃ i, L i = r)) →
    (T ∩ ({{0,1,6}, {2,3,6}, {4,5,6}} : Finset (Finset (Fin 7)))).card = 0 →
    (((T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card = 0 ∧
        2 ≤ (T ∩ ({{0,3,6},{1,2,6}} : Finset (Finset (Fin 7)))).card) ∨
      2 ≤ (T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card) → False

theorem main : H1 → H2 → H3 → H4 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 T; dsimp only; intro hTcard hT3 hdeg hsubP hex hsp
  by_cases ha0 : (T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card = 0
  · by_cases hb1 : (T ∩ ({{0,3,6},{1,2,6}} : Finset (Finset (Fin 7)))).card ≤ 1
    · exact h1 T hTcard hT3 hdeg hsubP hex hsp ⟨ha0, hb1⟩
    · exact h4 T hTcard hT3 hdeg hsubP hex hsp (Or.inl ⟨ha0, by omega⟩)
  · by_cases ha1 : (T ∩ ({{0,2,6},{1,3,6}} : Finset (Finset (Fin 7)))).card = 1
    · by_cases hb0 : (T ∩ ({{0,3,6},{1,2,6}} : Finset (Finset (Fin 7)))).card = 0
      · exact h2 T hTcard hT3 hdeg hsubP hex hsp ⟨ha1, hb0⟩
      · exact h3 T hTcard hT3 hdeg hsubP hex hsp ⟨ha1, by omega⟩
    · exact h4 T hTcard hT3 hdeg hsubP hex hsp (Or.inr (by omega))

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R2_H3_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1
