import OMAStatements.S_mo_296636

-- Reduction mo-296636.R1 of Explicit description of zeros of some cusp forms of weight 2 on $\Gamma_0(p)$
-- Credit: @adavidzh

namespace OMA.R_mo_296636_R1
open OMA.S_mo_296636
open scoped Quaternion TensorProduct

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ℚ), p % 2 = 0 → a < 0 → b < 0 →
      (∀ (q : ℕ) [Fact q.Prime], SplitAt a b q ↔ q ≠ p) →
      ∀ O : Subring (Quat a b), IsOrder O →
      (∀ O' : Subring (Quat a b), IsOrder O' → O ≤ O' → O' = O) →
      ∀ f ∈ thetaSpace O, f ≠ 0 → IsFrickeCusp p f →
      (∀ g ∈ thetaSpace O, g ≠ 0 → IsFrickeCusp p g → g.order ≤ f.order) →
      ∀ τ : ℂ, 0 < τ.im → evaluate f τ = 0 →
        ∃ A B C : ℤ, A ≠ 0 ∧ (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (a b : ℚ), p % 2 ≠ 0 → a < 0 → b < 0 →
      (∀ (q : ℕ) [Fact q.Prime], SplitAt a b q ↔ q ≠ p) →
      ∀ O : Subring (Quat a b), IsOrder O →
      (∀ O' : Subring (Quat a b), IsOrder O' → O ≤ O' → O' = O) →
      ∀ f ∈ thetaSpace O, f ≠ 0 → IsFrickeCusp p f →
      (∀ g ∈ thetaSpace O, g ≠ 0 → IsFrickeCusp p g → g.order ≤ f.order) →
      ∀ τ : ℂ, 0 < τ.im → evaluate f τ = 0 →
        ∃ A B C : ℤ, A ≠ 0 ∧ (A : ℂ) * τ ^ 2 + (B : ℂ) * τ + (C : ℂ) = 0

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_296636.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p _inst1 a b
  by_cases hc : p % 2 = 0
  · exact @h1 p _inst1 a b hc
  · exact @h2 p _inst1 a b hc

end OMA.R_mo_296636_R1
