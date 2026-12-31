import OMAReductions.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 150 → ∀ (F : Finset (Finset (Fin n))), (∃ U ∈ F, 1 + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ 1 + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ y : Fin n → ℕ, (∃ k, 0 < y k) ∧ ∀ j, 0 ≤ ∑ k, (y k : ℝ) * (((((F.filter (k ∈ ·)).filter (fun A => j ∈ A.erase k)).card : ℕ) : ℝ) -
      ((((F.filter (k ∉ ·)).filter (fun A => j ∈ A)).card : ℕ) : ℝ))

def H2 : Prop :=
  ∀ n : ℕ, 150 < n → n ≤ 300 → ∀ (F : Finset (Finset (Fin n))), (∃ U ∈ F, 1 + 5 ≤ U.card ∧ (∀ A ∈ F, A ⊆ U) ∧
      ∃ C ⊆ U, C ∉ F ∧ 1 + 2 * (U \ C).card < U.card) →
    (∀ A ∈ F, ∀ B ∈ F, A ∪ B ∈ F) → (∀ A ∈ F, A.Nonempty → 3 ≤ A.card) →
    (∀ T ∈ F, ∀ k ∈ T, ¬ (∀ A ∈ F, k ∉ A → ∀ B ∈ F, k ∉ B → A ∪ T = B ∪ T → A = B)) → (∃ A ∈ F, ∃ B ∈ F, A ∩ B ∉ F) →
    ∃ y : Fin n → ℕ, (∃ k, 0 < y k) ∧ ∀ j, 0 ≤ ∑ k, (y k : ℝ) * (((((F.filter (k ∈ ·)).filter (fun A => j ∈ A.erase k)).card : ℕ) : ℝ) -
      ((((F.filter (k ∉ ·)).filter (fun A => j ∈ A)).card : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 150
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_514705_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
