import OMAReductions.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1

/-!
Bisect H1 band (328, 656] at n = 492.
-/

namespace OMA.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1_H1_R1

open Finset OMA.R_oeis_a005115_R1

def H1 : Prop :=
  ∀ n : ℕ, 328 < n → n ≤ 492 → Even n → ¬ (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 492 < n → n ≤ 656 → Even n → ¬ (n + 1).Prime →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 492
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005115_R1_H1_R1_H2_R1_H2_R1_H1_R1
