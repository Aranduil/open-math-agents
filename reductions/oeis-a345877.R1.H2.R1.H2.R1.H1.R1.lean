import OMAReductions.R_oeis_a345877_R1_H2_R1_H2_R1

/-!
Bisect H1 band (302, 604] at i = 453.
-/

namespace OMA.R_oeis_a345877_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ i : ℕ, 302 < i → i ≤ 453 → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

def H2 : Prop :=
  ∀ i : ℕ, 453 < i → i ≤ 604 → ∀ q : ℕ, 1 ≤ q →
    Set.Infinite {n : ℕ | 1 ≤ n ∧ OMA.S_oeis_a345877.a i n = (i + 1) ^ 3 * q}

theorem main : H1 → H2 → OMA.R_oeis_a345877_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 i hlo hhi
  by_cases h : i ≤ 453
  · exact h1 i hlo h
  · exact h2 i (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a345877_R1_H2_R1_H2_R1_H1_R1
