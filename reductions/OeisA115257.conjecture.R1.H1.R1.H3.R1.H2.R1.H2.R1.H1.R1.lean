import OMAReductions.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1

open Polynomial OeisA115257

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → Odd n → 1 ≤ n → (¬ ∃ r : ℕ, n = 2 ^ r) →
    ∀ g : ℚ[X], g.Monic → 3 ≤ g.natDegree → g.natDegree ≤ (polyP n).natDegree / 2 →
      Odd g.natDegree → (∀ r : ℕ, 2 ^ r ≤ n →
        g.natDegree ≤ n - 2 ^ r ∨ 2 ^ r ≤ 2 * g.natDegree) →
      n < 16 * g.natDegree * 32^g.natDegree →
      (1 + 1 / (32:ℝ)^g.natDegree)^n ≤ 8*(n:ℝ) → ¬ g ∣ polyP n

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_OeisA115257_conjecture_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1
