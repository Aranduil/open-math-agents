import OMAReductions.R_oeis_a227760_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a227760_R1_H2_R1_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = n % p) →
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → ¬ n.Prime →
    (∀ p : ℕ, p.Prime → p ∣ sigma 1 n →
      sigma 1 (sigma 1 n / p ^ (sigma 1 n).factorization p) % p = n % p) →
    sigma 1 (sigma 1 n) ≠ sigma 1 n + n

theorem main : H1 → H2 → OMA.R_oeis_a227760_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a227760_R1_H2_R1_H2_R1_H2_R1_H2_R1
