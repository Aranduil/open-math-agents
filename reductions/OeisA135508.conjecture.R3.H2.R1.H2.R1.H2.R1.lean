import OMAReductions.R_OeisA135508_conjecture_R3_H2_R1_H2_R1

/-!
Refine H2 at m = 1220.
-/

namespace OMA.R_OeisA135508_conjecture_R3_H2_R1_H2_R1_H2_R1

open OeisA135508

def H1 : Prop :=
  ∀ m : ℕ, 610 < m → m ≤ 1220 → ¬ m.Prime → (m + 2).Prime →
    m.primeFactorsList.length ≤ 2 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

def H2 : Prop :=
  ∀ m : ℕ, 1220 < m → ¬ m.Prime → (m + 2).Prime →
    m.primeFactorsList.length ≤ 2 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 m hlo
  by_cases h : m ≤ 1220
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h)

end OMA.R_OeisA135508_conjecture_R3_H2_R1_H2_R1_H2_R1
