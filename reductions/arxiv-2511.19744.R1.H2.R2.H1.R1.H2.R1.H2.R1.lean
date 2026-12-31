import OMAReductions.R_arxiv_2511_19744_R1_H2_R2_H1_R1_H2_R1

/-!
Refine H2 at number = 1200.
-/

namespace OMA.R_arxiv_2511_19744_R1_H2_R2_H1_R1_H2_R1_H2_R1

open OMA.S_arxiv_2511_19744 OMA.R_arxiv_2511_19744_R1

def H1 : Prop :=
  ∀ number : ℕ, 600 < number → number ≤ 1200 → 10 ^ 100 < number → 273 ∣ number → ¬ 5 ∣ number →
    (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →
      prime ≠ 5 → prime ∣ number) → ∃ extra : ℕ, extra ≠ 5 ∧ IsTodaPrime number extra

def H2 : Prop :=
  ∀ number : ℕ, 1200 < number → 10 ^ 100 < number → 273 ∣ number → ¬ 5 ∣ number →
    (∀ prime : ℕ, IsTodaPrime (Nat.gcd (273 * 5 * 29 * 43 * 53 * 79 * 157 * 547 * 1093) number) prime →
      prime ≠ 5 → prime ∣ number) → ∃ extra : ℕ, extra ≠ 5 ∧ IsTodaPrime number extra

theorem main : H1 → H2 → OMA.R_arxiv_2511_19744_R1_H2_R2_H1_R1_H2_R1.H2 := by
  intro h1 h2 number hlo
  by_cases h : number ≤ 1200
  · exact h1 number hlo h
  · exact h2 number (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2511_19744_R1_H2_R2_H1_R1_H2_R1_H2_R1
