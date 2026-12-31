import OMAReductions.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a076614

def H1 : Prop :=
  ∀ k n l m : ℕ, 600 < k → k ≤ 1200 → 1 ≤ k → 2 ≤ m → k < l → m < n →
    ¬ (Even k ∧ Even l) → n ≡ m [MOD 2] → S k n = S l m → S k n = 160

def H2 : Prop :=
  ∀ k n l m : ℕ, 1200 < k → 1 ≤ k → 2 ≤ m → k < l → m < n →
    ¬ (Even k ∧ Even l) → n ≡ m [MOD 2] → S k n = S l m → S k n = 160

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 k n l m hlo
  by_cases h : k ≤ 1200
  · exact h1 k n l m hlo h
  · exact h2 k n l m (Nat.lt_of_not_ge h)

end OMA.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1_H2_R1
