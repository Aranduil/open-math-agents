import OMAReductions.R_oeis_a230107_R2_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at C = 450.
-/

namespace OMA.R_oeis_a230107_R2_H1_R1_H2_R1_H1_R1

open OMA.S_oeis_a230107 Finset

def H1 : Prop :=
  ∀ C : ℕ, 300 < C → C ≤ 450 → ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

def H2 : Prop :=
  ∀ C : ℕ, 450 < C → C ≤ 600 → ∃ c h y : ℕ, C ≤ c ∧ 4 ≤ c ∧ 10*c*(h+1)+9 ≤ 10^c ∧
    ∀ (p : ℕ → ℕ) (u : ℕ), (∀ i < h, step (p i) = p (i+1) + 10*c) →
      step (p h) + u + 1 = 10*c → (c+1+u).gcd 9 = 1 → u = y

theorem main : H1 → H2 → OMA.R_oeis_a230107_R2_H1_R1_H2_R1.H1 := by
  intro h1 h2 C hlo hhi
  by_cases h : C ≤ 450
  · exact h1 C hlo h
  · exact h2 C (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a230107_R2_H1_R1_H2_R1_H1_R1
