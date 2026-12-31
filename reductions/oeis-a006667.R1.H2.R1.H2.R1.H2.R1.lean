import OMAReductions.R_oeis_a006667_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a006667_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a006667 Finset

def H1 : Prop :=
  ∀ n j : ℕ, 600 < n → n ≤ 1200 → 2 ≤ n → n * 6^n ≤ 2^(j+5) →
    (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 32

def H2 : Prop :=
  ∀ n j : ℕ, 1200 < n → 2 ≤ n → n * 6^n ≤ 2^(j+5) →
    (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 32

theorem main : H1 → H2 → OMA.R_oeis_a006667_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n j hlo
  by_cases h : n ≤ 1200
  · exact h1 n j hlo h
  · exact h2 n j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a006667_R1_H2_R1_H2_R1_H2_R1
