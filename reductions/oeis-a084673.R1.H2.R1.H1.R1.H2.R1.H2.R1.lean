import OMAReductions.R_oeis_a084673_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at n = 1328.
-/

namespace OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a084673

def H1 : Prop :=
  ∀ n : ℕ, 664 < n → n ≤ 1328 → (∃ prime digit : ℕ, prime.Prime ∧ digit < 10 ∧ (Nat.digits 10 prime).count digit = n ∧ 10^(n+1) ≤ prime) →
    ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n

def H2 : Prop :=
  ∀ n : ℕ, 1328 < n → (∃ prime digit : ℕ, prime.Prime ∧ digit < 10 ∧ (Nat.digits 10 prime).count digit = n ∧ 10^(n+1) ≤ prime) →
    ∃ candidate : ℕ, candidate.Prime ∧ candidate ∈ candidateSet n

theorem main : H1 → H2 → OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1328
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a084673_R1_H2_R1_H1_R1_H2_R1_H2_R1
