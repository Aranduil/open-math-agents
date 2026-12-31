import OMAReductions.R_oeis_a252984_R1_H2_R1_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_oeis_a252984_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a252984

def H1 : Prop :=
  ∀ m K : ℕ, m ≤ 150 → 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

def H2 : Prop :=
  ∀ m K : ℕ, 150 < m → m ≤ 300 → 1 ≤ m → (∀ j : ℕ, 1 ≤ j → j < m → j ∈ tab K) →
    ∃ k : ℕ, K ≤ k ∧ ((tab k).sum + m) ∣ (tab k).prod * (tab k).sum

theorem main : H1 → H2 → OMA.R_oeis_a252984_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 m K hhi
  by_cases h : m ≤ 150
  · exact h1 m K h
  · exact h2 m K (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a252984_R1_H2_R1_H2_R1_H1_R1
