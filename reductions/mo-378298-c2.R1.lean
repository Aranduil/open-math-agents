import OMAStatements.S_mo_378298_c2

-- Reduction mo-378298-c2.R1 of How far ahead do we have to look after $p_n$ to be sure we find another prime $q$ such that $(p_n+q)/2$ is also prime?
-- Credit: @adavidzh

namespace OMA.R_mo_378298_c2_R1
open OMA.S_mo_378298_c2

/-- First half. -/
def H1 : Prop :=
  ∃ (n₀ : ℕ), n₀ % 2 = 0 ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ U n ∧ ((p n + p (n + k)) / 2).Prime

/-- Second half. -/
def H2 : Prop :=
  ∃ (n₀ : ℕ), n₀ % 2 ≠ 0 ∧ ∀ n : ℕ, n₀ ≤ n →
    ∃ k : ℕ, 1 ≤ k ∧ (k : ℝ) ≤ U n ∧ ((p n + p (n + k)) / 2).Prime

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_378298_c2.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨n₀, _hc, hrest⟩
  exact ⟨n₀, hrest⟩

end OMA.R_mo_378298_c2_R1
