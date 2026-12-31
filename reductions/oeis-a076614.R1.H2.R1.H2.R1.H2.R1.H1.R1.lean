import OMAReductions.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at k = 450.
-/

namespace OMA.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1_H1_R1

open OMA.S_oeis_a076614

def H1 : Prop :=
  ∀ k n l m : ℕ, 300 < k → k ≤ 450 → 1 ≤ k → 2 ≤ m → k < l → m < n →
    ¬ (Even k ∧ Even l) → n ≡ m [MOD 2] → S k n = S l m → S k n = 160

def H2 : Prop :=
  ∀ k n l m : ℕ, 450 < k → k ≤ 600 → 1 ≤ k → 2 ≤ m → k < l → m < n →
    ¬ (Even k ∧ Even l) → n ≡ m [MOD 2] → S k n = S l m → S k n = 160

theorem main : H1 → H2 → OMA.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 k n l m hlo hhi
  by_cases h : k ≤ 450
  · exact h1 k n l m hlo h
  · exact h2 k n l m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a076614_R1_H2_R1_H2_R1_H2_R1_H1_R1
