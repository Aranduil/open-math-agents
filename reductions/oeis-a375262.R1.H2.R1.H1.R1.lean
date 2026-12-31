import OMAReductions.R_oeis_a375262_R1_H2_R1

/-!
Bisect H1 at P = 150.
-/

namespace OMA.R_oeis_a375262_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ P : ℕ, P ≤ 150 → P.Prime → ∀ r : ℚ, 1 < r → r < ((P : ℚ) + 1) / ((P : ℚ) - 1) →
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ P ≤ q) ∧
      r = ∏ q ∈ s, (((q : ℚ) + 1) / ((q : ℚ) - 1))

def H2 : Prop :=
  ∀ P : ℕ, 150 < P → P ≤ 300 → P.Prime → ∀ r : ℚ, 1 < r → r < ((P : ℚ) + 1) / ((P : ℚ) - 1) →
    ∃ s : Finset ℕ, (∀ q ∈ s, q.Prime ∧ P ≤ q) ∧
      r = ∏ q ∈ s, (((q : ℚ) + 1) / ((q : ℚ) - 1))

theorem main : H1 → H2 → OMA.R_oeis_a375262_R1_H2_R1.H1 := by
  intro h1 h2 P hhi
  by_cases h : P ≤ 150
  · exact h1 P h
  · exact h2 P (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a375262_R1_H2_R1_H1_R1
