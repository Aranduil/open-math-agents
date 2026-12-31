import OMAReductions.R_oeis_a003327_R3_H2_R1_H2_R1

/-!
Bisect H1 band (7373170280150, 14746340560300] at n = 11059755420225.
-/

namespace OMA.R_oeis_a003327_R3_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a003327 (IsSumOfFourPositiveCubes)

def H1 : Prop :=
  ∀ n : ℕ, 7373170280150 < n → n ≤ 11059755420225 → (∃ a b c : ℕ, n = a^3 + b^3 + c^3) →
    (∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850) →
    IsSumOfFourPositiveCubes n

def H2 : Prop :=
  ∀ n : ℕ, 11059755420225 < n → n ≤ 14746340560300 → (∃ a b c : ℕ, n = a^3 + b^3 + c^3) →
    (∀ q d : ℕ, 1 < d → n = q * d^3 → q ≤ 7373170279850) →
    IsSumOfFourPositiveCubes n

theorem main : H1 → H2 → OMA.R_oeis_a003327_R3_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 11059755420225
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a003327_R3_H2_R1_H2_R1_H1_R1
