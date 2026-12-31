import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1

-- Reduction Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2.R1 of step Erdos19.erdos_19.R2.H2.R1.H2.R1.H1.R1.H3.R1.H2.R1.H2.R1.H2
-- Credit: @adavidzh

section
open Finset
open scoped Classical

namespace OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

set_option maxHeartbeats 600000 in
open OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))), n % 2 = 0 → n % 2 ≠ 0 → 13 ≤ n →
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  2 ≤ (L.filter fun a => 3 ≤ a.card).card →
  ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
    (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
  (∀ b ∈ L, ∃ a ∈ (L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card,
    b.card ≤ ((((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).erase a).filter
      fun e => (a ∩ e).Nonempty).card + 1) →
  n < (L.filter fun a => 3 ≤ a.card).card →
  ¬ ((∀ a ∈ L, 3 ≤ a.card → n < a.card * a.card) ∧
    ((∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3) ∨
     (∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
       (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
       (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ n + 1))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))), n % 2 ≠ 0 → n % 2 ≠ 0 → 13 ≤ n →
  (∀ a ∈ L, 2 ≤ a.card) →
  (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
  (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
  (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
    ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
  2 ≤ (L.filter fun a => 3 ≤ a.card).card →
  ¬ (n = 13 ∧ (L.card ≤ 32 ∨ 55 ≤ L.card ∨
    ((L.filter fun b => 3 ≤ b.card).biUnion id).card ≤ 11 ∨
    (∃ b ∈ L, 7 ≤ b.card) ∨ 20 ≤ (L.filter fun b => 3 ≤ b.card).card)) →
  (∀ b ∈ L, 2 * b.card < n) →
  (∀ b ∈ L, b.card ≤ ((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).card) →
  (∀ b ∈ L, ∃ a ∈ (L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card,
    b.card ≤ ((((L.erase b).filter fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card).erase a).filter
      fun e => (a ∩ e).Nonempty).card + 1) →
  n < (L.filter fun a => 3 ≤ a.card).card →
  ¬ ((∀ a ∈ L, 3 ≤ a.card → n < a.card * a.card) ∧
    ((∀ v : Fin n, (L.filter fun a => a.card = 2 ∧ v ∈ a).card ≤ 3) ∨
     (∀ e ∈ L, e.card = 2 → ∀ u ∈ e, ∀ v ∈ e, u ≠ v →
       (L.filter fun a => a.card = 2 ∧ u ∈ a).card + (L.filter fun a => a.card = 2 ∧ v ∈ a).card +
       (L.filter fun a => 3 ≤ a.card ∧ u ∈ a).card + (L.filter fun a => 3 ≤ a.card ∧ v ∈ a).card ≤ n + 1))) →
  ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L
  by_cases hc : n % 2 = 0
  · exact @h1 n L hc
  · exact @h2 n L hc

end OMA.R_Erdos19_erdos_19_R2_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
