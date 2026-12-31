import OMAReductions.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (301, 602] at n = 451.
-/

namespace OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 301 < n → n ≤ 451 → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k : ℕ, p.Prime → 2 ≤ k → p ^ k ≤ N.factorial → p ^ k + N ^ 2 < N.factorial

def H2 : Prop :=
  ∀ n : ℕ, 451 < n → n ≤ 602 → n % 2 = 0 →
    let N : ℕ := 10 ^ n
    ∀ p k : ℕ, p.Prime → 2 ≤ k → p ^ k ≤ N.factorial → p ^ k + N ^ 2 < N.factorial

theorem main : H1 → H2 → OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 451
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a108519_R1_H2_R1_H2_R1_H2_R1_H1_R1
