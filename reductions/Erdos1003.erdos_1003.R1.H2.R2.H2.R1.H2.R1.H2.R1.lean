import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1_H2_R1

-- Reduction Erdos1003.erdos_1003.R1.H2.R2.H2.R1.H2.R1.H2.R1 of step Erdos1003.erdos_1003.R1.H2.R2.H2.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1_H2_R1_H2_R1

open scoped Nat
open OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (N : ℕ), N % 2 = 0 → N % 2 ≠ 0 → ∃ A S D g p q : ℕ,
    Squarefree A ∧ Squarefree S ∧ N ≤ A * p * S ∧
    q.Prime ∧ q ≠ 2 ∧ q ∣ S ∧
    0 < D ∧ S * φ A = A * φ S + D ∧
    0 < g ∧ g ∣ φ S ∧ D * p = S * φ A + g ∧
    p.Prime ∧ p ≠ 2 ∧ A.Coprime p ∧ g ∣ φ A * (p - 1) ∧
    (φ S / g).primeFactors ⊆ (A * p).primeFactors ∧
    (φ A * (p - 1) / g).primeFactors ⊆ S.primeFactors

/-- Second half. -/
def H2 : Prop :=
  ∀ (N : ℕ), N % 2 ≠ 0 → N % 2 ≠ 0 → ∃ A S D g p q : ℕ,
    Squarefree A ∧ Squarefree S ∧ N ≤ A * p * S ∧
    q.Prime ∧ q ≠ 2 ∧ q ∣ S ∧
    0 < D ∧ S * φ A = A * φ S + D ∧
    0 < g ∧ g ∣ φ S ∧ D * p = S * φ A + g ∧
    p.Prime ∧ p ≠ 2 ∧ A.Coprime p ∧ g ∣ φ A * (p - 1) ∧
    (φ S / g).primeFactors ⊆ (A * p).primeFactors ∧
    (φ A * (p - 1) / g).primeFactors ⊆ S.primeFactors

theorem main : H1 → H2 →
    OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro N
  by_cases hc : N % 2 = 0
  · exact @h1 N hc
  · exact @h2 N hc

end OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1_H2_R1_H2_R1
