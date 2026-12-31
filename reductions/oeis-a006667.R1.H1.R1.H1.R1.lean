import OMAReductions.R_oeis_a006667_R1_H1_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a006667_R1_H1_R1_H1_R1

open OMA.S_oeis_a006667 Finset

def H1 : Prop :=
  ∀ n j : ℕ, n ≤ 150 → 2 ≤ n → n * 6^n ≤ 2^(j+5) →
    (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 5

def H2 : Prop :=
  ∀ n j : ℕ, 150 < n → n ≤ 300 → 2 ≤ n → n * 6^n ≤ 2^(j+5) →
    (2^(j+5))^4 ≤ (n * 6^n)^4 * (n+1) → T^[j] n ≠ 5

theorem main : H1 → H2 → OMA.R_oeis_a006667_R1_H1_R1.H1 := by
  intro h1 h2 n j hhi
  by_cases h : n ≤ 150
  · exact h1 n j h
  · exact h2 n j (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a006667_R1_H1_R1_H1_R1
