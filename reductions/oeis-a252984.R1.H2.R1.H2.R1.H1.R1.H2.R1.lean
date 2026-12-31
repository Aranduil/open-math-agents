import OMAReductions.R_oeis_a252984_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at m = 300.
-/

namespace OMA.R_oeis_a252984_R1_H2_R1_H2_R1_H1_R1_H2_R1

open OMA.S_oeis_a252984

def H1 : Prop :=
  ∀ m K : ℕ, 150 < m → m ≤ 300 → m ≤ 300 → 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

def H2 : Prop :=
  ∀ m K : ℕ, 300 < m → m ≤ 300 → 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

theorem main : H1 → H2 → OMA.R_oeis_a252984_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 m K hlo
  by_cases h : m ≤ 300
  · exact h1 m K hlo h
  · exact h2 m K (Nat.lt_of_not_ge h)

end OMA.R_oeis_a252984_R1_H2_R1_H2_R1_H1_R1_H2_R1
