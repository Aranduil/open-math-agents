import OMAReductions.R_oeis_a005115_R1_H2_R1_H1_R1

/-!
Bisect H1 band [29, 329] at n = 179.
-/

namespace OMA.R_oeis_a005115_R1_H2_R1_H1_R1_H1_R1

open Finset OMA.R_oeis_a005115_R1

def H1 : Prop :=
  ∀ n : ℕ, 29 ≤ n → n ≤ 179 → n.Prime → n % 4 = 1 →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime

def H2 : Prop :=
  ∀ n : ℕ, 179 < n → n ≤ 329 → n.Prime → n % 4 = 1 →
    ∃ a k : ℕ, 0 < k ∧
      a + (n - 1) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p) ≤ n.factorial + 1 ∧
      ∀ i : Fin n, (a + (i : ℕ) * (k * ∏ p ∈ (Finset.range n).filter Nat.Prime, p)).Prime

theorem main : H1 → H2 → OMA.R_oeis_a005115_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 179
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005115_R1_H2_R1_H1_R1_H1_R1
