import OMAReductions.R_oeis_a230107_R2_H1_R1_H2_R1

/-!
Refine H2 at C = 1200.
-/

namespace OMA.R_oeis_a230107_R2_H1_R1_H2_R1_H2_R1

open OMA.S_oeis_a230107 Finset

def H1 : Prop :=
  ∀ C : ℕ, 600 < C → C ≤ 1200 → ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

def H2 : Prop :=
  ∀ C : ℕ, 1200 < C → ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

theorem main : H1 → H2 → OMA.R_oeis_a230107_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 C hlo
  by_cases h : C ≤ 1200
  · exact h1 C hlo h
  · exact h2 C (Nat.lt_of_not_ge h)

end OMA.R_oeis_a230107_R2_H1_R1_H2_R1_H2_R1
