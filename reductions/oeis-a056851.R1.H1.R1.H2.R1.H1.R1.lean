import OMAReductions.R_oeis_a056851_R1_H1_R1_H2_R1

/-!
Bisect H1 at n = 150.
-/

namespace OMA.R_oeis_a056851_R1_H1_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 150 → 8 ≤ k → Even n → (n % 128 = 0) → n % 9 = 1 →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

def H2 : Prop :=
  ∀ n k : ℕ, 150 < n → n ≤ 300 → 8 ≤ k → Even n → (n % 128 = 0) → n % 9 = 1 →
    (n % 5 = 0 ∨ n % 5 = 1 ∨ n % 5 = 4) → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →
    n ^ 3 - n ≠ k.factorial

theorem main : H1 → H2 → OMA.R_oeis_a056851_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n k hhi
  by_cases h : n ≤ 150
  · exact h1 n k h
  · exact h2 n k (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a056851_R1_H1_R1_H2_R1_H1_R1
