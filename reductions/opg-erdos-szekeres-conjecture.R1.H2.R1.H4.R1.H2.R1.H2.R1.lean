import OMAReductions.R_opg_erdos_szekeres_conjecture_R1_H2_R1_H4_R1_H2_R1

/-!
Refine H2 at n = 1228.
-/

namespace OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1

open OMA.S_opg_erdos_szekeres_conjecture

def H1 : Prop :=
  ∀ n : ℕ, 614 < n → n ≤ 1228 → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T

def H2 : Prop :=
  ∀ n : ℕ, 1228 < n → ∀ S : Finset (EuclideanSpace ℝ (Fin 2)),
    IsGeneralPosition S → S.card = 2 ^ (n - 2) + 1 →
    (∀ a ∈ S, ∀ b ∈ S, a ≠ b → a 0 ≠ b 0) →
      ∃ T : Finset (EuclideanSpace ℝ (Fin 2)), T ⊆ S ∧ T.card = n ∧ InConvexPosition T

theorem main : H1 → H2 → OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1_H4_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases h : n ≤ 1228
  · exact h1 n hlo h
  · exact h2 n (Nat.lt_of_not_ge h)

end OMA.R_opg_erdos_szekeres_conjecture_R1_H2_R1_H4_R1_H2_R1_H2_R1
