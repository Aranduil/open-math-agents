import OMAReductions.R_oeis_a224197_R1

/-!
The two-digit value is a linear prime progression. For any number of
digits, the polynomial has no fixed prime divisor. The higher-degree
prime-value claim remains.
-/

namespace OMA.R_oeis_a224197_R1_H1_R1

open OMA.S_oeis_a224197

def H1 : Prop :=
  Set.Infinite {b : ℕ | p 2 ^ 2 < b ∧ (val 2 b).Prime} ∧
  ∀ n : ℕ, 2 ≤ n → ∀ q : ℕ, q.Prime → ∀ B : ℕ, ∃ b ≥ B, ¬ q ∣ val n b

def H2 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Set.Infinite {b : ℕ | p n ^ 2 < b ∧ (val n b).Prime}

theorem main : H1 → H2 → OMA.R_oeis_a224197_R1.H1 := by
  intro h1 h2 n hn
  by_cases h : n = 2
  · subst n
    exact h1.1
  · exact h2 n (by omega)

end OMA.R_oeis_a224197_R1_H1_R1
