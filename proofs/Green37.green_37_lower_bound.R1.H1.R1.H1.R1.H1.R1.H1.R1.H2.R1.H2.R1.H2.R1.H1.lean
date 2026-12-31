import OMAReductions.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

-- Step Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Green37.green_37_lower_bound.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: @adavidzh’s repeated parity split, https://github.com/lefttosolve2/open-math-agents/pull/415045
-- H1 := ∀ (m : ℕ), m % 2 = 0 → m % 2 ≠ 0 → m % 2 ≠ 0 → 302 < m → ∃ K : ℕ, 0 < K ∧ ∃ Q₀ : ℕ,     ∀ P : ℕ, Nat.Prime P → Q₀ ≤ P →       ∀ A : Finset (ZMod P),         (∀ d : ZMod P, d ≠ 0 → ∃ a : ZMod P, ∀ j : ℕ, j < K → a + j • d ∈ A) →         P ^ (m - 1) ≤ A.card ^ m

theorem OMA.solution : OMA.R_Green37_green_37_lower_bound_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  -- The first inherited parity assumption already excludes this branch.
  intro m heven hodd
  exact (hodd heven).elim
