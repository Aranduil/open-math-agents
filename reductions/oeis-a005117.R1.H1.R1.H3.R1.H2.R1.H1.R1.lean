import OMAReductions.R_oeis_a005117_R1_H1_R1_H3_R1_H2_R1

/-!
Bisect H1 band (305, 610] at n = 457.
-/

namespace OMA.R_oeis_a005117_R1_H1_R1_H3_R1_H2_R1_H1_R1

open OMA.S_oeis_a005117

def H1 : Prop :=
  ∀ n : ℕ, 305 < n → n ≤ 457 → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    {b : ℕ | b ∈ primeBases n ∧ 2 ∣ b}.Infinite

def H2 : Prop :=
  ∀ n : ℕ, 457 < n → n ≤ 610 → 2 ∣ (∑ i ∈ Finset.range n, coeff i) →
    {b : ℕ | b ∈ primeBases n ∧ 2 ∣ b}.Infinite

theorem main : H1 → H2 → OMA.R_oeis_a005117_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 457
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a005117_R1_H1_R1_H3_R1_H2_R1_H1_R1
