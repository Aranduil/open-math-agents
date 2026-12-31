import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H1_R1

/-!
Bisect H1 at n = 75.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H1_R1_H1_R1

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 75 → n % 6 = 4 → 82 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 75 < n → n ≤ 150 → n % 6 = 4 → 82 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H1_R1.H1 := by
  intro h1 h2 n hhi
  by_cases h : n ≤ 75
  · exact h1 n h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H2_R1_H1_R1_H1_R1
