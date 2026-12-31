import OMAReductions.R_oeis_a055174_R1_H2_R1_H3_R1_H2_R1

/-!
Refine H2 at m = 1952.
-/

namespace OMA.R_oeis_a055174_R1_H2_R1_H3_R1_H2_R1_H2_R1

open OMA.S_oeis_a055174
open Finset

def H1 : Prop :=
  ∀ m : ℕ, 976 < m → m ≤ 1952 → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

def H2 : Prop :=
  ∀ m : ℕ, 1952 < m → (∃ K : ℕ, ∀ j : ℕ, 0 < j → j < m → j ∈ stage K) →
    ∃ n x : ℕ, 2 < (stage n).count x ∧
      ∀ j : ℕ, j < n+m → ∀ y : ℕ, (stage j).count y = (stage n).count x → y = x

theorem main : H1 → H2 → OMA.R_oeis_a055174_R1_H2_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1952
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a055174_R1_H2_R1_H3_R1_H2_R1_H2_R1
