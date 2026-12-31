import OMAReductions.R_wp_frankl_conjecture_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (F : Finset (Finset (Fin n))),
    (∅ : Finset (Fin n)) ∈ F →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) →
    (∃ A ∈ F, A.Nonempty) →
    (∀ i : Fin n, ∃ A ∈ F, i ∈ A) →
    (∀ i j : Fin n, i ≠ j → ∃ A ∈ F, (i ∈ A ∧ j ∉ A) ∨ (j ∈ A ∧ i ∉ A)) →
    (∀ A ∈ F, A = ∅ ∨ 3 ≤ A.card) →
    (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ i : Fin n, F.card ≤ 2 * (F.filter (fun A => i ∈ A)).card

theorem main : H1 → H2 → OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_wp_frankl_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1
