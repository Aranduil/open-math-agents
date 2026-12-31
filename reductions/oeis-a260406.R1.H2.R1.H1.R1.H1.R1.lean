import OMAReductions.R_oeis_a260406_R1_H2_R1_H1_R1

/-!
Bisect H1 at m = 75.
-/

namespace OMA.R_oeis_a260406_R1_H2_R1_H1_R1_H1_R1

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 75 → Even m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    ¬ (m ^ 2 - 1 ∣ 2 ^ m - 1 ∧ m ^ 4 - 1 ∣ 2 ^ m - 1)

def H2 : Prop :=
  ∀ m : ℕ, 75 < m → m ≤ 150 → Even m → (¬ ∃ e : ℕ, m = 2 ^ e) →
    ¬ (m ^ 2 - 1 ∣ 2 ^ m - 1 ∧ m ^ 4 - 1 ∣ 2 ^ m - 1)

theorem main : H1 → H2 → OMA.R_oeis_a260406_R1_H2_R1_H1_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 75
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a260406_R1_H2_R1_H1_R1_H1_R1
