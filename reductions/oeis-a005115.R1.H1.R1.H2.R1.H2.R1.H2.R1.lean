import OMAReductions.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1312.
-/

namespace OMA.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.R_oeis_a005115_R1

def H1 : Prop :=
  ∀ n : ℕ, 656 < n → n ≤ 1312 → Even n → ¬ (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 1312 < n → Even n → ¬ (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1312
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1_H2_R1
