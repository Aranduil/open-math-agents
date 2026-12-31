import OMAReductions.R_oeis_a354971_R1_H3_R1_H2_R1

/-!
Bisect H1 band (304, 608] at q = 456.
-/

namespace OMA.R_oeis_a354971_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a354971

def H1 : Prop :=
  ∀ q : ℕ, 304 < q → q ≤ 456 → ∀ t : ℕ, 1 ≤ t → t < 1 + ((2*q)^3+1)*(2*(2*q)^2+2) →
    (2*q)^2 ≤ a t → (∀ i : ℕ, 1 ≤ i → i < t → a i < (2*q)^2) →
    ∀ m : ℕ, (q-1)^2 < m → m ≤ q^2 → ∃ j : ℕ, j ≤ t ∧ a j = m

def H2 : Prop :=
  ∀ q : ℕ, 456 < q → q ≤ 608 → ∀ t : ℕ, 1 ≤ t → t < 1 + ((2*q)^3+1)*(2*(2*q)^2+2) →
    (2*q)^2 ≤ a t → (∀ i : ℕ, 1 ≤ i → i < t → a i < (2*q)^2) →
    ∀ m : ℕ, (q-1)^2 < m → m ≤ q^2 → ∃ j : ℕ, j ≤ t ∧ a j = m

theorem main : H1 → H2 → OMA.R_oeis_a354971_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 q hlo hhi
  by_cases h : q ≤ 456
  · exact h1 q hlo h
  · exact h2 q (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a354971_R1_H3_R1_H2_R1_H1_R1
