import OMAReductions.R_oeis_a237615_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1260.
-/

namespace OMA.R_oeis_a237615_R1_H4_R1_H2_R1_H2_R1

open OMA.S_oeis_a237615

def H1 : Prop :=
  ∀ n : ℕ, 630 < n → n ≤ 1260 → ∃ k, 0 < k ∧ k < n ∧ (Nat.primeCounting k - 1).Prime ∧
            (Nat.primeCounting (k * n)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1260 < n → ∃ k, 0 < k ∧ k < n ∧ (Nat.primeCounting k - 1).Prime ∧
            (Nat.primeCounting (k * n)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a237615_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1260
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a237615_R1_H4_R1_H2_R1_H2_R1
