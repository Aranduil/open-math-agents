import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1

open Polynomial OeisA115257

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
