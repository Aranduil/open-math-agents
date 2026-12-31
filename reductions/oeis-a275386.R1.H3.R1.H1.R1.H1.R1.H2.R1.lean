import OMAReductions.R_oeis_a275386_R1_H3_R1_H1_R1_H1_R1

/-!
Refine H2 at q = 300.
-/

namespace OMA.R_oeis_a275386_R1_H3_R1_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a275386

def H1 : Prop :=
  ∀ q c e : ℕ, 150 < q → q ≤ 300 → q ≤ 300 → q.Prime → c % 2 = 1 → c % 5 ≠ 0 → ¬ q ∣ c →
    ∃ K : ℕ, ∀ k ≥ K, ∀ E : Finset ℕ, E.card ≤ k^2 →
      ∃ i : ℕ, i ∉ E ∧ k^4 ≤ i ∧ i ≤ k^4 + k^3 ∧
      (10 * q * 10^e * i + c).Prime

def H2 : Prop :=
  ∀ q c e : ℕ, 300 < q → q ≤ 300 → q.Prime → c % 2 = 1 → c % 5 ≠ 0 → ¬ q ∣ c →
    ∃ K : ℕ, ∀ k ≥ K, ∀ E : Finset ℕ, E.card ≤ k^2 →
      ∃ i : ℕ, i ∉ E ∧ k^4 ≤ i ∧ i ≤ k^4 + k^3 ∧
      (10 * q * 10^e * i + c).Prime

theorem main : H1 → H2 → OMA.R_oeis_a275386_R1_H3_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 q c e hlo
  by_cases h : q ≤ 300
  · exact h1 q c e hlo h
  · exact h2 q c e (Nat.lt_of_not_ge h)

end OMA.R_oeis_a275386_R1_H3_R1_H1_R1_H1_R1_H2_R1
