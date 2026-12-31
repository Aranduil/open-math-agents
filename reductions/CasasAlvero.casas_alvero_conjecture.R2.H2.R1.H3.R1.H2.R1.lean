import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1

-- Reduction CasasAlvero.casas_alvero_conjecture.R2.H2.R1.H3.R1.H2.R1 of step CasasAlvero.casas_alvero_conjecture.R2.H2.R1.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1_H2_R1

open Polynomial CasasAlvero
open OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1

/-- First half. -/
def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]), Nonempty K → Q.Monic → 15 ≤ Q.natDegree →
    ¬ IsPrimePow Q.natDegree → ¬ (2 ∣ Q.natDegree ∧ IsPrimePow (Q.natDegree / 2)) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Q.natDegree ∧ q ∣ Q.natDegree) →
    Q.IsRoot 0 → Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

/-- Second half. -/
def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (Q : K[X]), ¬ Nonempty K → Q.Monic → 15 ≤ Q.natDegree →
    ¬ IsPrimePow Q.natDegree → ¬ (2 ∣ Q.natDegree ∧ IsPrimePow (Q.natDegree / 2)) →
    (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p ≠ q ∧ p ∣ Q.natDegree ∧ q ∣ Q.natDegree) →
    Q.IsRoot 0 → Q.coeff (Q.natDegree - 1) = 0 → Q.coeff 0 = 0 →
    HasCasasAlveroProp Q → Q = X ^ Q.natDegree

theorem main : H1 → H2 →
    OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro K _inst1 _inst2 Q
  by_cases hc : Nonempty K
  · exact @h1 K _inst1 _inst2 Q hc
  · exact @h2 K _inst1 _inst2 Q hc

end OMA.R_CasasAlvero_casas_alvero_conjecture_R2_H2_R1_H3_R1_H2_R1
