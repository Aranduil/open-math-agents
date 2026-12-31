import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-!
Split tail 6 ≤ r at r = 306.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting

def H1 : Prop :=
  ∀ r : ℕ, 6 ≤ r → r ≤ 306 → r % 2 = 0 → ∀ n : ℕ, 4 * r < n → 2 * n < 11 * r + 8 → 2 * n < 13 * r - 7 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

def H2 : Prop :=
  ∀ r : ℕ, 306 < r → r % 2 = 0 → ∀ n : ℕ, 4 * r < n → 2 * n < 11 * r + 8 → 2 * n < 13 * r - 7 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases hle : r ≤ 306
  · exact h1 r hlo hle
  · exact h2 r (by omega)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1
