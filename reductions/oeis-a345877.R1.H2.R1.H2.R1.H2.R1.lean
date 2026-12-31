import OMAReductions.R_oeis_a345877_R1_H2_R1_H2_R1

/-!
Refine H2 at i = 1208.
-/

namespace OMA.R_oeis_a345877_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ i : ℕ, 604 < i → i ≤ 1208 → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

def H2 : Prop :=
  ∀ i : ℕ, 1208 < i → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

theorem main : H1 → H2 → OMA.R_oeis_a345877_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 i hlo
  by_cases h : i ≤ 1208
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h)

end OMA.R_oeis_a345877_R1_H2_R1_H2_R1_H2_R1
