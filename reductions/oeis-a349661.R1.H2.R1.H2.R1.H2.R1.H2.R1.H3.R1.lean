import OMAReductions.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H3 at n = 2067109164.
-/

namespace OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 1033554582 < n → n ≤ 2067109164 → n%4 = 0 → n%16 ≠ 0 → n%64 ≠ 56 →
    ∃ x k : ℕ, x^4 + 2*4^k ≤ n ∧
    let m := n - (x^4 + 2*4^k)
    (∀ a b : ℕ, m = 2^a*b → Odd b → b%8 = 1 ∨ b%8 = 3) ∧
    ∀ p : ℕ, Nat.Prime p → p*p ≤ m → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p)

def H2 : Prop :=
  ∀ n : ℕ, 2067109164 < n → n%4 = 0 → n%16 ≠ 0 → n%64 ≠ 56 →
    ∃ x k : ℕ, x^4 + 2*4^k ≤ n ∧
    let m := n - (x^4 + 2*4^k)
    (∀ a b : ℕ, m = 2^a*b → Odd b → b%8 = 1 ∨ b%8 = 3) ∧
    ∀ p : ℕ, Nat.Prime p → p*p ≤ m → p%8 = 5 ∨ p%8 = 7 → Even (m.factorization p)

theorem main : H1 → H2 → OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 2067109164
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a349661_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
