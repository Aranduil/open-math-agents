import OMAReductions.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a007850 OMA.GiugaDeriv

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → IsGiuga n → Odd n → Even n.primeFactors.card →
    30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 2 →
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → IsGiuga n → Odd n → Even n.primeFactors.card →
    30678 ≤ n.primeFactors.card → n.primeFactors.card % 4 = 2 →
      (∑ p ∈ n.primeFactors, (1 / (p : ℚ))) < 3

theorem main : H1 → H2 → OMA.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a007850_R1_H3_R1_H2_R1_H2_R1_H2_R1
