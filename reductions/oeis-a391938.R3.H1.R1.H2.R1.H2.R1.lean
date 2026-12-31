import OMAReductions.R_oeis_a391938_R3_H1_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a391938_R3_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a391938 Nat Finset

def H1 : Prop :=
  ∀ k b q r : ℕ, 600 < k → k ≤ 1200 → NoPP k → ¬ 2 ∣ k → Squarefree k → Squarefree (primorialLog k) →
    q.Prime → r.Prime → q < r → (∀ p ∈ k.primeFactors, p < q) →
    primorialLog k = b*(q*r) → k ≠ b*(q+r) + q*r*arithDeriv b

def H2 : Prop :=
  ∀ k b q r : ℕ, 1200 < k → NoPP k → ¬ 2 ∣ k → Squarefree k → Squarefree (primorialLog k) →
    q.Prime → r.Prime → q < r → (∀ p ∈ k.primeFactors, p < q) →
    primorialLog k = b*(q*r) → k ≠ b*(q+r) + q*r*arithDeriv b

theorem main : H1 → H2 → OMA.R_oeis_a391938_R3_H1_R1_H2_R1.H2 := by
  intro h1 h2 k b q r hlo
  by_cases h : k ≤ 1200
  · exact h1 k b q r hlo h
  · exact h2 k b q r (Nat.lt_of_not_ge h)

end OMA.R_oeis_a391938_R3_H1_R1_H2_R1_H2_R1
