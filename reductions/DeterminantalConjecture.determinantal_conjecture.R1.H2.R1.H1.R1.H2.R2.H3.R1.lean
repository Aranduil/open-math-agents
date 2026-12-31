import OMAReductions.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2

-- Reduction DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R2.H3.R1 of step DeterminantalConjecture.determinantal_conjecture.R1.H2.R1.H1.R1.H2.R2.H3
-- Credit: @adavidzh

open scoped BigOperators

namespace OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1

open OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1
open OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], Nonempty n → Fintype.card n = 4 →
    ∀ U : unitary (Matrix n n ℂ), (∀ i j, (U.val i j).im = 0) →
    ∀ (s : Equiv.Perm n) (a b : n → ℂ),
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    (∀ σ, p σ ≤ p s) → 7 ≤ (Finset.univ.filter (fun σ => p σ = p s)).card →
      (∑ σ, w σ * p σ) ≤ p s

/-- Second half. -/
def H2 : Prop :=
  ∀ (n : Type) [Fintype n] [DecidableEq n], ¬ Nonempty n → Fintype.card n = 4 →
    ∀ U : unitary (Matrix n n ℂ), (∀ i j, (U.val i j).im = 0) →
    ∀ (s : Equiv.Perm n) (a b : n → ℂ),
    let w (σ : Equiv.Perm n) :=
      (((Equiv.Perm.sign σ : ℤ) : ℂ) * (∏ i, U.val i (σ i)) * (star U.val).det).re
    let p (σ : Equiv.Perm n) := (∏ i, (a i + b (σ i))).re
    (∀ σ, p σ ≤ p s) → 7 ≤ (Finset.univ.filter (fun σ => p σ = p s)).card →
      (∑ σ, w σ * p σ) ≤ p s

theorem main : H1 → H2 →
    OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2.H3 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro n _inst1 _inst2
  by_cases hc : Nonempty n
  · exact @h1 n _inst1 _inst2 hc
  · exact @h2 n _inst1 _inst2 hc

end OMA.R_DeterminantalConjecture_determinantal_conjecture_R1_H2_R1_H1_R1_H2_R2_H3_R1
