import OMAStatements.S_oeis_a389507

-- Reduction oeis-a389507.R1 of A389507: Largest even number that is not the sum of two elements coprime to the primorial prime(n)# and each bounded by prime(n)#.
-- Credit: @adavidzh

namespace OMA.R_oeis_a389507_R1
open OMA.S_oeis_a389507

/-- First half. -/
def H1 : Prop :=
  ∀ (ε : ℝ), ε < 0 → 0 < ε →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      ∀ n : ℕ, Even n → (2 + ε) * (q : ℝ) < (n : ℝ) →
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ q < p ∧ q < r ∧ n = p + r

/-- Second half. -/
def H2 : Prop :=
  ∀ (ε : ℝ), ¬ (ε < 0) → 0 < ε →
    ∃ Q : ℕ, ∀ q : ℕ, Q ≤ q →
      ∀ n : ℕ, Even n → (2 + ε) * (q : ℝ) < (n : ℝ) →
        ∃ p r : ℕ, p.Prime ∧ r.Prime ∧ q < p ∧ q < r ∧ n = p + r

theorem main : H1 → H2 →
    type_of% @OMA.S_oeis_a389507.main := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro ε
  by_cases hc : ε < 0
  · exact @h1 ε hc
  · exact @h2 ε hc

end OMA.R_oeis_a389507_R1
