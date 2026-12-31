import OMAReductions.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1

/-!
Bisect H1 band (38482, 39482] at N = 38982.
-/

namespace OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H1_R1

open PollocksConjecture

def H1 : Prop :=
  ∀ N : ℕ, 38482 < N → N ≤ 38982 → ∃ k c R x y : ℕ, x ≤ c ∧ y ≤ c + 1 ∧
      N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral (c + 1) + R ∧
      R % (c + 1) = y ^ 2 % (c + 1) ∧
      (R + x ^ 2) % (c + 2) = 0 ∧
      R / ((c + 1) * (c + 2)) =
        ((c + 1) * x ^ 2 + (c + 2) * y ^ 2) / ((c + 1) * (c + 2))

def H2 : Prop :=
  ∀ N : ℕ, 38982 < N → N ≤ 39482 → ∃ k c R x y : ℕ, x ≤ c ∧ y ≤ c + 1 ∧
      N = tetrahedral k + 2 * tetrahedral c + 2 * tetrahedral (c + 1) + R ∧
      R % (c + 1) = y ^ 2 % (c + 1) ∧
      (R + x ^ 2) % (c + 2) = 0 ∧
      R / ((c + 1) * (c + 2)) =
        ((c + 1) * x ^ 2 + (c + 2) * y ^ 2) / ((c + 1) * (c + 2))

theorem main : H1 → H2 → OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1.H1 := by
  intro h1 h2 N hlo hhi
  by_cases h : N ≤ 38982
  · exact h1 N hlo h
  · exact h2 N (Nat.lt_of_not_ge h) hhi

end OMA.R_PollocksConjecture_pollock_tetrahedral_R3_H2_R1_H1_R1
