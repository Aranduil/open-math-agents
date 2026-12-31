import OMAReductions.R_oeis_a091508_R2_H1_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a091508 Finset

def H1 : Prop :=
  ∀ n C : ℕ, 600 < n → n ≤ 1200 → 0 < n → (∀ N : ℕ, ∃ i ≥ N, b n i = C) →
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ J N : ℕ, L ≤ N ∧
      N ≤ K * ((Ico J (J+N)).filter (fun i => b n i = C)).card

variable {n j k h C A B D : ℕ}

def H2 : Prop :=
  ∀ n C : ℕ, 1200 < n → 0 < n → (∀ N : ℕ, ∃ i ≥ N, b n i = C) →
    ∃ K : ℕ, 0 < K ∧ ∀ L : ℕ, ∃ J N : ℕ, L ≤ N ∧
      N ≤ K * ((Ico J (J+N)).filter (fun i => b n i = C)).card

variable {n j k h C A B D : ℕ}

theorem main : H1 → H2 → OMA.R_oeis_a091508_R2_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n C hlo
  by_cases h : n ≤ 1200
  · exact h1 n C hlo h
  · exact h2 n C (Nat.lt_of_not_ge h)

end OMA.R_oeis_a091508_R2_H1_R1_H2_R1_H2_R1_H2_R1
