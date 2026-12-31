import OMAReductions.R_oeis_a208059_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 40.
-/

namespace OMA.R_oeis_a208059_R1_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a208059

def H1 : Prop :=
  ∀ n : ℕ, 20 < n → n ≤ 40 → ∃ M : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    ∀ i ≤ (state n t).2.length,
      (∀ j ≤ t + i, (state n j).1 ≠ 0) → (state n (t + i)).1.natAbs ≤ M

def H2 : Prop :=
  ∀ n : ℕ, 40 < n → ∃ M : ℕ, ∀ T : ℕ, ∃ t ≥ T,
    ∀ i ≤ (state n t).2.length,
      (∀ j ≤ t + i, (state n j).1 ≠ 0) → (state n (t + i)).1.natAbs ≤ M

theorem main : H1 → H2 → OMA.R_oeis_a208059_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 40
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_oeis_a208059_R1_H2_R1_H2_R1_H2_R1
