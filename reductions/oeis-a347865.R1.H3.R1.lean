import OMAReductions.R_oeis_a347865_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a347865_R1_H3_R1

open OMA.S_oeis_a347865

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 2 = 0 → ¬ 16 ∣ n → n ≠ 744 →
    ∃ y z r : ℕ, y ^ 4 + 3 * z ^ 4 + r = n ∧
      ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 2 = 0 → ¬ 16 ∣ n → n ≠ 744 →
    ∃ y z r : ℕ, y ^ 4 + 3 * z ^ 4 + r = n ∧
      ∀ p ∈ r.primeFactors, (p % 8 = 5 ∨ p % 8 = 7) → Even (r.factorization p)

theorem main : H1 → H2 → OMA.R_oeis_a347865_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a347865_R1_H3_R1
