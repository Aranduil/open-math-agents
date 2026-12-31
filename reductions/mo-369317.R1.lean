import OMAStatements.S_mo_369317

-- Reduction mo-369317.R1 of Is there an algorithm to determine if there exists a dominant map between two curves?
-- Credit: @adavidzh

namespace OMA.R_mo_369317_R1
open OMA.S_mo_369317

/-- First half. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 2 = 0 → ∃ dec : List ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ × List ℕ) → Bool,
      Computable dec ∧
      ∀ (g : List ℕ) (c₁ c₂ : List (ℕ × ℕ × List ℕ)) (θ : AlgebraicClosure (ZMod p)),
        Irreducible (decodePoly p g) → Polynomial.aeval θ (decodePoly p g) = 0 →
        Irreducible (decodeCurve p θ c₁) → Irreducible (decodeCurve p θ c₂) →
        (dec (g, c₁, c₂) = true ↔
          Nonempty (FunField (AlgebraicClosure (ZMod p)) (decodeCurve p θ c₂) →ₐ[AlgebraicClosure (ZMod p)]
            FunField (AlgebraicClosure (ZMod p)) (decodeCurve p θ c₁)))

/-- Second half. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], p % 2 ≠ 0 → ∃ dec : List ℕ × List (ℕ × ℕ × List ℕ) × List (ℕ × ℕ × List ℕ) → Bool,
      Computable dec ∧
      ∀ (g : List ℕ) (c₁ c₂ : List (ℕ × ℕ × List ℕ)) (θ : AlgebraicClosure (ZMod p)),
        Irreducible (decodePoly p g) → Polynomial.aeval θ (decodePoly p g) = 0 →
        Irreducible (decodeCurve p θ c₁) → Irreducible (decodeCurve p θ c₂) →
        (dec (g, c₁, c₂) = true ↔
          Nonempty (FunField (AlgebraicClosure (ZMod p)) (decodeCurve p θ c₂) →ₐ[AlgebraicClosure (ZMod p)]
            FunField (AlgebraicClosure (ZMod p)) (decodeCurve p θ c₁)))

theorem main : H1 → H2 →
    type_of% @OMA.S_mo_369317.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro p _inst1
  by_cases hc : p % 2 = 0
  · exact @h1 p _inst1 hc
  · exact @h2 p _inst1 hc

end OMA.R_mo_369317_R1
