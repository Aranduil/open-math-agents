import OMAReductions.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1

/-!
Refine H2 at p = 1200.
-/

namespace OMA.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1_H2_R1

open OMA.S_wp_new_mersenne_conjecture

def H1 : Prop :=
  ∀ p : ℕ, 600 < p → p ≤ 1200 → p.Prime → 5 ≤ p → ¬OfMersenneLikeForm p →
    ¬(2 * p + 1).Prime →
    ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p

def H2 : Prop :=
  ∀ p : ℕ, 1200 < p → p.Prime → 5 ≤ p → ¬OfMersenneLikeForm p →
    ¬(2 * p + 1).Prime →
    ∃ q : ℕ, q.Prime ∧ 2 * p ∣ q - 1 ∧ q % 8 ≠ 5 ∧
      q ^ 2 ≤ 2 ^ p - 1 ∧ orderOf (4 : ZMod q) = p

theorem main : H1 → H2 → OMA.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 1200
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_wp_new_mersenne_conjecture_R2_H2_R1_H2_R1_H2_R1
