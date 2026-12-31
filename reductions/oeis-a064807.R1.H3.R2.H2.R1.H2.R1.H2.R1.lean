import OMAReductions.R_oeis_a064807_R1_H3_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a064807_R1_H3_R2_H2_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p e m u j : ℕ, 600 < p → p ≤ 1200 → p.Prime → p ≠ 5 → p % 3 = 2 → Odd e →
    0 < m → p.Coprime m → m % 3 = 1 → ¬ 3 ∣ sigma 1 m →
    (p ^ e * m) % 9 = 5 → sigma 1 (p ^ e) = 3 * u →
    ¬ 3 ∣ u → ¬ 3 ∣ j → u * sigma 1 m = p ^ e * m * j → 5 ∣ m

def H2 : Prop :=
  ∀ p e m u j : ℕ, 1200 < p → p.Prime → p ≠ 5 → p % 3 = 2 → Odd e →
    0 < m → p.Coprime m → m % 3 = 1 → ¬ 3 ∣ sigma 1 m →
    (p ^ e * m) % 9 = 5 → sigma 1 (p ^ e) = 3 * u →
    ¬ 3 ∣ u → ¬ 3 ∣ j → u * sigma 1 m = p ^ e * m * j → 5 ∣ m

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p e m u j hlo
  by_cases h : p ≤ 1200
  · exact h1 p e m u j hlo h
  · exact h2 p e m u j (Nat.lt_of_not_ge h)

end OMA.R_oeis_a064807_R1_H3_R2_H2_R1_H2_R1_H2_R1
