import OMAReductions.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2_H2_R1

/-!
Bisect H1 at m = 150.
-/

namespace OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2_H2_R1_H1_R1

open GyarfasSumnerConjecture

def H1 : Prop :=
  ∀ m : ℕ, m ≤ 150 → 7 ≤ m → ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin m, ∀ w : Fin m, T.dist c w ≤ 2) → (∃ w : Fin m, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f

def H2 : Prop :=
  ∀ m : ℕ, 150 < m → m ≤ 300 → 7 ≤ m → ∀ (T : SimpleGraph (Fin m)) [DecidableRel T.Adj],
    T.IsTree → (¬ ∃ c : Fin m, ∀ w : Fin m, T.dist c w ≤ 2) → (∃ w : Fin m, 3 ≤ T.degree w) →
      ∃ f : ℕ → ℕ, IsChiBoundedBy T f

theorem main : H1 → H2 → OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2_H2_R1.H1 := by
  intro h1 h2 m hhi
  by_cases h : m ≤ 150
  · exact h1 m h
  · exact h2 m (Nat.lt_of_not_ge h) hhi

end OMA.R_GyarfasSumnerConjecture_gyarfas_sumner_conjecture_R1_H3_R2_H2_R1_H1_R1
