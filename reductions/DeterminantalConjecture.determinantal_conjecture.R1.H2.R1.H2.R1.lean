import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

-- Reduction DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H2.R1 of step DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H2
-- Credit: @adavidzh

open scoped BigOperators

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H2_R1

open OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1

/-- First half. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Nonempty n → 5 ≤ Fintype.card n →
    ∀ U : unitary (Matrix n n ℂ), ∃ k : n,
      let w (σ : Equiv.Perm n) :=
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
      ∀ a b : n → ℂ,
        let p (σ : Equiv.Perm n) := ∏ i ∈ Finset.univ.erase k, (a i + b (σ i))
        ∃ σ : Equiv.Perm n, (∑ τ, w τ • p τ).re ≤ (p σ).re

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], ¬ Nonempty n → 5 ≤ Fintype.card n →
    ∀ U : unitary (Matrix n n ℂ), ∃ k : n,
      let w (σ : Equiv.Perm n) :=
        (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
      ∀ a b : n → ℂ,
        let p (σ : Equiv.Perm n) := ∏ i ∈ Finset.univ.erase k, (a i + b (σ i))
        ∃ σ : Equiv.Perm n, (∑ τ, w τ • p τ).re ≤ (p σ).re

theorem main : H1 → H2 →
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n _inst1 _inst2
  by_cases hc : Nonempty n
  · exact @h1 n _inst1 _inst2 hc
  · exact @h2 n _inst1 _inst2 hc

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H2_R1
