import OMAReductions.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

/-!
Refine H2 at r = 300.
-/

namespace OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Polynomial OeisA115257
open OMA.R_OeisA115257_conjecture_R1

def H1 : Prop :=
  ∀ r m : ℕ, 150 < r → r ≤ 300 → r ≤ 300 → 3 ≤ r → Odd m → 5 ≤ m → m < 2 ^ r →
  ∀ g : ℚ[X], g.Monic → 5 ≤ g.natDegree → g.natDegree ≤ m →
    g.natDegree ≤ (polyQ (2 ^ r + m)).natDegree / 2 →
    Odd g.natDegree → ¬ g ∣ polyQ (2 ^ r + m)

def H2 : Prop :=
  ∀ r m : ℕ, 300 < r → r ≤ 300 → 3 ≤ r → Odd m → 5 ≤ m → m < 2 ^ r →
  ∀ g : ℚ[X], g.Monic → 5 ≤ g.natDegree → g.natDegree ≤ m →
    g.natDegree ≤ (polyQ (2 ^ r + m)).natDegree / 2 →
    Odd g.natDegree → ¬ g ∣ polyQ (2 ^ r + m)

theorem main : H1 → H2 → OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 r m hlo
  by_cases h : r ≤ 300
  · exact h1 r m hlo h
  · exact h2 r m (Nat.lt_of_not_ge h)

end OMA.R_OeisA115257_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
