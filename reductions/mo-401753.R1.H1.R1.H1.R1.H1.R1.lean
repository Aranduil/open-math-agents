import OMAReductions.R_mo_401753_R1_H1_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_mo_401753_R1_H1_R1_H1_R1_H1_R1

open OMA.S_mo_401753 Multiset
open Filter

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → ∃ A : Finset ℕ, n ≤ A.card ∧ (∀ x ∈ A, 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ∣ y) ∧
    ∀ L : Set (Multiset ℕ), IsPSet L → ∀ T : Finset ℕ, T ⊆ A → 4 ≤ T.card → T.val ∈ L

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → ∃ A : Finset ℕ, n ≤ A.card ∧ (∀ x ∈ A, 0 < x) ∧
    (∀ x ∈ A, ∀ y ∈ A, x < y → 2 * x ∣ y) ∧
    ∀ L : Set (Multiset ℕ), IsPSet L → ∀ T : Finset ℕ, T ⊆ A → 4 ≤ T.card → T.val ∈ L

theorem main : H1 → H2 → OMA.R_mo_401753_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_mo_401753_R1_H1_R1_H1_R1_H1_R1
