import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1

/-!
Bisect H1 band (300, 600] at n = 450.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H1_R1

open Finset OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, 300 < n → n ≤ 450 → n % 6 = 1 → 85 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 600 → n % 6 = 1 → 85 ≤ n →
    ∃ L : Fin n → Fin n → Fin n, IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1.H1 := by
  intro h1 h2 n hlo hhi
  by_cases h : n ≤ 450
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h) hhi

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R3_H1_R1_H2_R1_H1_R1
