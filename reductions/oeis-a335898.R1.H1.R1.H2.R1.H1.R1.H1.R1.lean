import OMAReductions.R_oeis_a335898_R1_H1_R1_H2_R1_H1_R1

/-!
Bisect H1 at k = 75.
-/

namespace OMA.R_oeis_a335898_R1_H1_R1_H2_R1_H1_R1_H1_R1

open OMA.S_oeis_a335898 BookerAlkan

def H1 : Prop :=
  ∀ k r : ℕ, k ≤ 75 → 2 ≤ k → 11 ≤ r → 2^k ≤ r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) ≤ i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a ((2*r+1)*(q+1)-1) = 2*r+1 ∧ a ((2*r+1)*(q+1)) = 2*r+1

def H2 : Prop :=
  ∀ k r : ℕ, 75 < k → k ≤ 150 → 2 ≤ k → 11 ≤ r → 2^k ≤ r → r < 2^(k+1) →
    (∃ i, 3 * 2^(k*(k+1)/2) ≤ i ∧ i < 2 * 2^((k+1)*(k+2)/2) ∧
      a i = r ∧ a (i+1) = r+1) →
    ∃ q : ℕ, a q = r ∧ a (q+1) = r+1 ∧
      a ((2*r+1)*(q+1)-1) = 2*r+1 ∧ a ((2*r+1)*(q+1)) = 2*r+1

theorem main : H1 → H2 → OMA.R_oeis_a335898_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 k r hhi
  by_cases h : k ≤ 75
  · exact h1 k r h
  · exact h2 k r (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a335898_R1_H1_R1_H2_R1_H1_R1_H1_R1
