import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a268112

def H1 : Prop :=
  ∀ p k : ℕ, 600 < p → p ≤ 1200 → p.Prime → 3511 < p → 1 ≤ k → 2*k+1 < p → (p:ℤ) ∣ (H k).num →
    (¬ (p:ℤ)^4 ∣ (H k).num) ∧ (¬ (p:ℤ)^4 ∣ (H (p-1-k)).num)

def H2 : Prop :=
  ∀ p k : ℕ, 1200 < p → p.Prime → 3511 < p → 1 ≤ k → 2*k+1 < p → (p:ℤ) ∣ (H k).num →
    (¬ (p:ℤ)^4 ∣ (H k).num) ∧ (¬ (p:ℤ)^4 ∣ (H (p-1-k)).num)

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p k hlo
  by_cases h : p ≤ 1200
  · exact h1 p k hlo h
  · exact h2 p k (Nat.lt_of_not_ge h)

end OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1
