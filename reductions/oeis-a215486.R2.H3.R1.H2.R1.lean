import OMAReductions.R_oeis_a215486_R2_H3_R1

/-!
Refine H2 at n = 1400.
-/

namespace OMA.R_oeis_a215486_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 700 < n → n ≤ 1400 → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 2 →
    (n - 1) % Nat.totient n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 1400 < n → Odd n → ¬ n.Prime → Squarefree n → n % 3 = 2 →
    (n - 1) % Nat.totient n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a215486_R2_H3_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1400
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a215486_R2_H3_R1_H2_R1
