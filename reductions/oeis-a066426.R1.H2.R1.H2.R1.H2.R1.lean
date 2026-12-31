import OMAReductions.R_oeis_a066426_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1204.
-/

namespace OMA.R_oeis_a066426_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 602 < k → k ≤ 1204 → ((k.primeFactors.erase 2).card ≤ 3 ∨ ((15 + k).primeFactors.erase 2).card ≤ 3) →
    (((∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 1) ∧ ¬ 9 ∣ k) ∨
      ((∀ p : ℕ, p.Prime → p ∣ 15 + k → p % 3 ≠ 1) ∧ ¬ 9 ∣ 15 + k)) →
      Nat.totient (15 + k) ≠ Nat.totient 15 + Nat.totient k

def H2 : Prop :=
  ∀ k : ℕ, 1204 < k → ((k.primeFactors.erase 2).card ≤ 3 ∨ ((15 + k).primeFactors.erase 2).card ≤ 3) →
    (((∀ p : ℕ, p.Prime → p ∣ k → p % 3 ≠ 1) ∧ ¬ 9 ∣ k) ∨
      ((∀ p : ℕ, p.Prime → p ∣ 15 + k → p % 3 ≠ 1) ∧ ¬ 9 ∣ 15 + k)) →
      Nat.totient (15 + k) ≠ Nat.totient 15 + Nat.totient k

theorem main : H1 → H2 → OMA.R_oeis_a066426_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k hlo
  by_cases h : k ≤ 1204
  · exact h1 k hlo h
  · exact h2 k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a066426_R1_H2_R1_H2_R1_H2_R1
