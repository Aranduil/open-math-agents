import OMAReductions.R_oeis_a036236_R1_H2_R1_H2_R1

/-!
Bisect H1 band (1, 11] at n = 6.
-/

namespace OMA.R_oeis_a036236_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 6 → (¬ ∃ j : ℕ, n = 2 ^ j) →
    ∀ B : ℕ, ∃ k : ℕ, max B n < k ∧ k ∣ 2 ^ k - n

def H2 : Prop :=
  ∀ n : ℕ, 6 < n → n ≤ 11 → (¬ ∃ j : ℕ, n = 2 ^ j) →
    ∀ B : ℕ, ∃ k : ℕ, max B n < k ∧ k ∣ 2 ^ k - n

theorem main : H1 → H2 → OMA.R_oeis_a036236_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 6
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a036236_R1_H2_R1_H2_R1_H1_R1
