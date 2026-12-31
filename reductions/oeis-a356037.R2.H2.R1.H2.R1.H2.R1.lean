import OMAReductions.R_oeis_a356037_R2_H2_R1_H2_R1

/-!
Refine H2 at k = 1200.
-/

namespace OMA.R_oeis_a356037_R2_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a356037

def H1 : Prop :=
  ∀ k n : ℕ, 600 < k → k ≤ 1200 → 7023 ≤ k → k.choose 3 + 25000000 < n → n < (k+1).choose 3 + 343868 →
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n

def H2 : Prop :=
  ∀ k n : ℕ, 1200 < k → 7023 ≤ k → k.choose 3 + 25000000 < n → n < (k+1).choose 3 + 343868 →
    ∃ v : Fin 5 → ℕ, ∑ i, (v i).choose 3 = n

theorem main : H1 → H2 → OMA.R_oeis_a356037_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 k n hlo
  by_cases h : k ≤ 1200
  · exact h1 k n hlo h
  · exact h2 k n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a356037_R2_H2_R1_H2_R1_H2_R1
