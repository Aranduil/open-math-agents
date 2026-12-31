import OMAReductions.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2_H2_R1

open OMA.S_aist_latin_square_imbalance_1_mod_3
open OMA.S_aist_latin_square_imbalance_1_mod_3

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 3 = 1 → 58 ≤ n → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 3 = 1 → 58 ≤ n → ∃ L : Fin n → Fin n → Fin n,
    IsLatin L ∧ imbalance L = (4 * n * (n - 1) / 9 : ℚ)

theorem main : H1 → H2 → OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_aist_latin_square_imbalance_1_mod_3_R1_H2_R2_H2_R1
