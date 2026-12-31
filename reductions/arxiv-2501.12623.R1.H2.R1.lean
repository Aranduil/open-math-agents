import OMAReductions.R_arxiv_2501_12623_R1

/-!
Split H2 at Fintype.card F = 10.
-/

namespace OMA.R_arxiv_2501_12623_R1_H2_R1

def H1 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r d : ℕ), Fintype.card F ≤ 10 → 2 ≤ n → 0 < r → 0 < d →
    ∀ equations : Fin r → MvPolynomial (Fin n) F,
      (∀ j, (equations j).totalDegree ≤ d) →
      ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
        P.natDegree + Q.natDegree ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n ∧
        (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
          (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
            (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) *
              OMA.S_arxiv_2501_12623.pointCountSeries equations

def H2 : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] (n r d : ℕ), 10 < Fintype.card F → 2 ≤ n → 0 < r → 0 < d →
    ∀ equations : Fin r → MvPolynomial (Fin n) F,
      (∀ j, (equations j).totalDegree ≤ d) →
      ∃ P Q : Polynomial ℚ, P.coeff 0 = 1 ∧ Q.coeff 0 = 1 ∧ IsCoprime P Q ∧
        P.natDegree + Q.natDegree ≤ 3 ^ r * (n + r - 1).choose (r - 1) * (2 * d + 1) ^ n ∧
        (P.derivative : PowerSeries ℚ) * (Q : PowerSeries ℚ) -
          (P : PowerSeries ℚ) * (Q.derivative : PowerSeries ℚ) =
            (P : PowerSeries ℚ) * (Q : PowerSeries ℚ) *
              OMA.S_arxiv_2501_12623.pointCountSeries equations

theorem main : H1 → H2 → OMA.R_arxiv_2501_12623_R1.H2 := by
  intro h1 h2 F _ _ n r d
  by_cases h : Fintype.card F ≤ 10
  · exact h1 F n r d h
  · exact h2 F n r d (Nat.lt_of_not_ge h)

end OMA.R_arxiv_2501_12623_R1_H2_R1
