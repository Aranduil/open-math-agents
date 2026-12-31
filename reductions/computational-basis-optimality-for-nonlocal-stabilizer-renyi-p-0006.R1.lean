import OMAStatements.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006

-- Reduction computational-basis-optimality-for-nonlocal-stabilizer-renyi-p-0006.R1 of Computational-basis optimality for nonlocal stabilizer Rényi entropy
-- Credit: @adavidzh

namespace OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1
open OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006
open BigOperators
open scoped ComplexConjugate

/-- First half. -/
def H1 : Prop :=
  ∀ (nA nB r : ℕ), nA % 2 = 0 → 1 ≤ nA → 1 ≤ nB →
    0 < r → r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (ψ : State nA nB), IsUnitState ψ →
    ∀ (A : LocalMatrix nA) (B : LocalMatrix nB),
    IsLocalUnitary A → IsLocalUnitary B →
    ψ = localAction A B (cbState μ) →
    ∀ (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) ≤
      stabilizerEntropy (localAction U V ψ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (nA nB r : ℕ), nA % 2 ≠ 0 → 1 ≤ nA → 1 ≤ nB →
    0 < r → r ≤ 2 ^ nA → r ≤ 2 ^ nB →
    ∀ (μ : Fin r → ℝ), (∀ i, 0 < μ i) → Antitone μ →
    (∑ i, (μ i) ^ 2) = 1 →
    ∀ (ψ : State nA nB), IsUnitState ψ →
    ∀ (A : LocalMatrix nA) (B : LocalMatrix nB),
    IsLocalUnitary A → IsLocalUnitary B →
    ψ = localAction A B (cbState μ) →
    ∀ (U : LocalMatrix nA) (V : LocalMatrix nB),
    IsLocalUnitary U → IsLocalUnitary V →
    stabilizerEntropy (cbState (nA := nA) (nB := nB) μ) ≤
      stabilizerEntropy (localAction U V ψ)

theorem main : H1 → H2 →
    type_of% @OMA.S_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro nA nB r
  by_cases hc : nA % 2 = 0
  · exact @h1 nA nB r hc
  · exact @h2 nA nB r hc

end OMA.R_computational_basis_optimality_for_nonlocal_stabilizer_renyi_p_0006_R1
