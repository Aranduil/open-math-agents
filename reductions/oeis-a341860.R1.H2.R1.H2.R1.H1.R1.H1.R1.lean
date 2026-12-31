import OMAReductions.R_oeis_a341860_R1_H2_R1_H2_R1_H1_R1

/-!
Bisect H1 at p = 75.
-/

namespace OMA.R_oeis_a341860_R1_H2_R1_H2_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p e : ℕ, p ≤ 75 → p.Prime → p ≠ 2 → 0 < e → 1000 < p^e →
    (¬ ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2 * ∏ s ∈ T, s) →
    ∃ S : Finset ℕ,
      (∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * p^e * ∏ s ∈ S, s) ∧
      ∃ q ∈ S, p^e ∣ q-1

def H2 : Prop :=
  ∀ p e : ℕ, 75 < p → p ≤ 150 → p.Prime → p ≠ 2 → 0 < e → 1000 < p^e →
    (¬ ∃ T : Finset ℕ, p ∈ T ∧ ∀ r ∈ T, r.Prime ∧ r-1 ∣ 2 * ∏ s ∈ T, s) →
    ∃ S : Finset ℕ,
      (∀ r ∈ S, r.Prime ∧ r-1 ∣ 2 * p^e * ∏ s ∈ S, s) ∧
      ∃ q ∈ S, p^e ∣ q-1

theorem main : H1 → H2 → OMA.R_oeis_a341860_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 p e hhi
  by_cases h : p ≤ 75
  · exact h1 p e h
  · exact h2 p e (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a341860_R1_H2_R1_H2_R1_H1_R1_H1_R1
