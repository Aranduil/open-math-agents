import OMAReductions.R_oeis_a359256_R1_H2_R2_H2_R1

/-!
Bisect H1 band (0, 300] at d = 150.
-/

namespace OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1

open OMA.S_oeis_a359256
open OMA.R_oeis_a359256_R1 (length_terms terms_succ a_eq mem_terms a_add_three a_one)
open OMA.S_oeis_a359256

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 150 → ∀ B : ℕ, 1 < B → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∀ l r : ℕ, 0 < l → r ≤ B ^ (4 * t) → l + B ^ (2 * t) ≤ r →
      ∃ x : ℕ, d ∣ x ∧ l ≤ x ∧ x ≤ r ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x

def H2 : Prop :=
  ∀ d : ℕ, 150 < d → d ≤ 300 → ∀ B : ℕ, 1 < B → ∃ T : ℕ, ∀ t : ℕ, T ≤ t →
    ∀ l r : ℕ, 0 < l → r ≤ B ^ (4 * t) → l + B ^ (2 * t) ≤ r →
      ∃ x : ℕ, d ∣ x ∧ l ≤ x ∧ x ≤ r ∧ ∃ n : ℕ, 1 ≤ n ∧ a n = x

theorem main : H1 → H2 → OMA.R_oeis_a359256_R1_H2_R2_H2_R1.H1 := by
  intro h1 h2 d hlo hhi
  by_cases h : d ≤ 150
  · exact h1 d hlo h
  · exact h2 d (Nat.lt_of_not_ge h) hhi

end OMA.R_oeis_a359256_R1_H2_R2_H2_R1_H1_R1
