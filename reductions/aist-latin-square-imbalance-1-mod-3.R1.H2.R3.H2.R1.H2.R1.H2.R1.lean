import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H2_R1

/-!
Refine H2 at n = 1200.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H2_R1_H2_R1

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, 600 < n → n ≤ 1200 → n % 6 = 4 → 82 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 1200 < n → n % 6 = 4 → 82 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1200
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H2_R1_H2_R1
