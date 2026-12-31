import OMAReductions.R_OeisA135508_conjecture_R3_H3_R1_H2_R1

/-!
Bisect H1 band (305, 610] at m = 457.
-/

namespace OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1

open OeisA135508

def H1 : Prop :=
  ∀ m : ℕ, 305 < m → m ≤ 457 → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

def H2 : Prop :=
  ∀ m : ℕ, 457 < m → m ≤ 610 → (m + 2).Prime →
    m.primeFactorsList.length = 3 → m < m.minFac^4 →
    ∃ q s : ℕ, q.Prime ∧ q ∣ m ∧ s.Prime ∧ s < m ∧ ¬ (s - 2).Prime ∧ q ∣ s + 2

theorem main : H1 → H2 → OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1.H1 := by
  intro h1 h2 m hlo hhi
  by_cases h : m ≤ 457
  · exact h1 m hlo h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA135508_conjecture_R3_H3_R1_H2_R1_H1_R1
