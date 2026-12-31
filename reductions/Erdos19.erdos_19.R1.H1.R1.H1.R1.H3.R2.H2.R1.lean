import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2

-- Reduction Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.H2.R1 of step Erdos19.erdos_19.R1.H1.R1.H1.R1.H3.R2.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2_H2_R1

open Finset
open OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 13))), L.Nonempty → (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    14 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card) →
    let F := L.filter fun a => 3 ≤ a.card
    ∃ (e : Equiv.Perm (Fin 13)) (g : F → Fin 13) (P : Fin 13 → Finset (Fin 13)),
      (∀ a b : F, a ≠ b → (a.val ∩ b.val).Nonempty → g a ≠ g b) ∧
      (∀ a : F, ∀ b ∈ L, b.card = 2 → (a.val ∩ b).Nonempty → (∑ v ∈ b, e v) ∉ P (g a)) ∧
      ∀ S : Finset (Fin 13), S.card ≤ (S.biUnion P).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 13))), ¬ L.Nonempty → (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 13, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, 13 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    14 ≤ L.card →
    14 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 9) →
    (L.card ≤ 32 ∨ 55 ≤ L.card ∨
      ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
      (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card) →
    let F := L.filter fun a => 3 ≤ a.card
    ∃ (e : Equiv.Perm (Fin 13)) (g : F → Fin 13) (P : Fin 13 → Finset (Fin 13)),
      (∀ a b : F, a ≠ b → (a.val ∩ b.val).Nonempty → g a ≠ g b) ∧
      (∀ a : F, ∀ b ∈ L, b.card = 2 → (a.val ∩ b).Nonempty → (∑ v ∈ b, e v) ∉ P (g a)) ∧
      ∀ S : Finset (Fin 13), S.card ≤ (S.biUnion P).card

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L.Nonempty
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H3_R2_H2_R1
