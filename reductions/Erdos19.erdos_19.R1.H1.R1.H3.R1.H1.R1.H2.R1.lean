import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1

-- Reduction Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2.R1 of step Erdos19.erdos_19.R1.H1.R1.H3.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1

open Finset
open scoped Classical
open OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))), n % 2 = 0 → 14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2) →
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    (∀ b ∈ L, ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      b.card ≤ ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).erase a).filter
        (fun e => (a ∩ e).Nonempty)).card + 1) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) →
    (∃ b ∈ L, n ≤ 2 * b.card) →
    (∀ b ∈ L, 5 * b.card + 5 < 3 * n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : ℕ) (L : Finset (Finset (Fin n))), n % 2 ≠ 0 → 14 ≤ n →
    (∀ a ∈ L, 2 ≤ a.card) →
    (∀ a ∈ L, ∀ b ∈ L, a ≠ b → (a ∩ b).card ≤ 1) →
    (∀ i j : Fin n, i ≠ j → ∃ e ∈ L, i ∈ e ∧ j ∈ e) →
    (∃ S ⊆ L, n + 1 ≤ S.card ∧ (∀ a ∈ L, 3 ≤ a.card → a ∈ S) ∧
      ∀ a ∈ S, n ≤ ((S.erase a).filter fun b => (a ∩ b).Nonempty).card) →
    3 ≤ (L.filter fun a => 3 ≤ a.card).card →
    (¬ ∃ b ∈ L, n ≤ b.card + 6) →
    (∀ b ∈ L, b.card < (5 * (n - b.card) - 10) / 2) →
    (∀ b ∈ L, b.card ≤ ((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).card) →
    (∀ b ∈ L, ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card),
      b.card ≤ ((((L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card)).erase a).filter
        (fun e => (a ∩ e).Nonempty)).card + 1) →
    (∀ b ∈ L, n ≤ 2 * b.card →
      ∃ a ∈ (L.erase b).filter (fun e => 2 ≤ (e ∩ (Finset.univ \ b)).card), (a ∩ b).Nonempty) →
    (∃ b ∈ L, n ≤ 2 * b.card) →
    (∀ b ∈ L, 5 * b.card + 5 < 3 * n) →
    ∃ c : L → Fin n, ∀ A B : L, A ≠ B → (A.val ∩ B.val).Nonempty → c A ≠ c B

theorem main : H1 → H2 →
    OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n L
  by_cases hc : n % 2 = 0
  · exact @h1 n L hc
  · exact @h2 n L hc

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H1_R1_H2_R1
