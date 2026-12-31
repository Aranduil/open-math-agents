import OMAReductions.R_oeis_a036236_R1_H2_R1

/-!
Refine H2 at n = 11.
-/

namespace OMA.R_oeis_a036236_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 11 → (¬ ∃ j : ℕ, n = 2 ^ j) →
    ∀ B : ℕ, ∃ k : ℕ, max B n < k ∧ k ∣ 2 ^ k - n

def H2 : Prop :=
  ∀ n : ℕ, 11 < n → (¬ ∃ j : ℕ, n = 2 ^ j) →
    ∀ B : ℕ, ∃ k : ℕ, max B n < k ∧ k ∣ 2 ^ k - n

theorem main : H1 → H2 → OMA.R_oeis_a036236_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 11
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a036236_R1_H2_R1_H2_R1
