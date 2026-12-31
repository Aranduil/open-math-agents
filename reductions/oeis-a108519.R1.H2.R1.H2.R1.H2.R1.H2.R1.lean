import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1204.
-/

namespace OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1_H2_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 602 < n → n ≤ 1204 → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k : ℕ, p.Prime → 2 ≤ k → p ^ k ≤ N.factorial → p ^ k + N ^ 2 < N.factorial

def H2 : Prop :=
  ∀ n : ℕ, 1204 < n → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k : ℕ, p.Prime → 2 ≤ k → p ^ k ≤ N.factorial → p ^ k + N ^ 2 < N.factorial

theorem main : H1 → H2 → OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1204
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1_H2_R1
