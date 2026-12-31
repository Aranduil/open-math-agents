import OMAReductions.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

/-!
Refine H2 at r = 1220.
-/

namespace OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset UV FinsetFamily
open OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.Support.Shifting

def H1 : Prop :=
  ∀ r : ℕ, 610 < r → r ≤ 1220 → r % 2 = 1 → ∀ n : ℕ, 4 * r < n → 2 * n < 11 * r + 1 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

def H2 : Prop :=
  ∀ r : ℕ, 1220 < r → r % 2 = 1 → ∀ n : ℕ, 4 * r < n → 2 * n < 11 * r + 1 →
    Erdos1020.f n r 4 ≤ max ((4 * r - 1).choose r) (n.choose r - (n - 3).choose r)

theorem main : H1 → H2 → OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 r hlo
  by_cases h : r ≤ 1220
  · exact h1 r hlo h
  · exact h2 r (Nat.lt_of_not_ge h)

end OMA.R_Erdos1020_erdos_1020_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1
