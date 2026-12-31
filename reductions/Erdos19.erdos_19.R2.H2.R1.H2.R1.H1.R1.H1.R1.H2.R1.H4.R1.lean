import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

-- Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1 of step Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H4
-- Credit: @adavidzh

section
open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1

open OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))), L.Nonempty → (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 12 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        ∀ v : Fin 12, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 12) →
    12 < L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ K : ℕ, 1 ≤ K ∧
      ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
        ∀ v : Fin 12, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
      (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ 12 - b.card + 1) ∧
      (∀ b ∈ L, 3 ≤ b.card →
        3 * (L.filter fun a => 3 ≤ a.card).card ≤ 12 - b.card + 2 ∨
        ∀ v : Fin 12, v ∉ b →
          2 * (L.filter fun a => 3 ≤ a.card).card +
            ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ 12 - b.card + 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Second half. -/
def H2 : Prop :=
  ∀ (L : Finset (Finset (Fin 12))), ¬ L.Nonempty → (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin 12, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      (∀ a ∈ S, 12 ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) ∧
      ¬ ∃ (k : ℕ) (c3 : ↑(L.filter fun b => 3 ≤ b.card) → Fin k),
        (∀ A B, A ≠ B → (A.1 ∩ B.1).Nonempty → c3 A ≠ c3 B) ∧
        ∀ v : Fin 12, k + (S.filter fun e => e.card = 2 ∧ v ∈ e).card + 1 ≤ 12) →
    12 < L.card →
    4 ≤ (L.filter fun b => 3 ≤ b.card).card →
    (∀ b ∈ L, b.card ≤ 5) →
    (¬ ∃ K : ℕ, 1 ≤ K ∧
      ((L.filter fun a => 3 ≤ a.card).card ≤ K * (2 * K + 1) ∨
        ∀ v : Fin 12, (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ K) ∧
      (∀ b ∈ L, 3 ≤ b.card → 2 * (L.filter fun a => 3 ≤ a.card).card + 2 * K ≤ 12 - b.card + 1) ∧
      (∀ b ∈ L, 3 ≤ b.card →
        3 * (L.filter fun a => 3 ≤ a.card).card ≤ 12 - b.card + 2 ∨
        ∀ v : Fin 12, v ∉ b →
          2 * (L.filter fun a => 3 ≤ a.card).card +
            ∑ a ∈ L.filter (fun a => 3 ≤ a.card ∧ v ∈ a), (a.card - 1) ≤ 12 - b.card + 1)) →
    ∃ c : L → Fin 12, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H4 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro L
  by_cases hc : L.Nonempty
  · exact @h1 L hc
  · exact @h2 L hc

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1
