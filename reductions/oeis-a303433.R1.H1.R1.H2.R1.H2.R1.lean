import OMAReductions.R_oeis_a303433_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a303433_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a303433.collatz^[k] n ≤ B

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n % 32 ∈ ({7, 15, 27, 31} : Finset ℕ) →
    ∃ B : ℕ, ∀ k : ℕ, OMA.S_oeis_a303433.collatz^[k] n ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a303433_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a303433_R1_H1_R1_H2_R1_H2_R1
