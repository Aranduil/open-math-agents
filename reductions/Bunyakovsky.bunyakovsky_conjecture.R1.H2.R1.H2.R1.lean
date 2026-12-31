import OMAReductions.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1

-- Reduction Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1.H2.R1 of step Bunyakovsky.bunyakovsky_conjecture.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1_H2_R1

open Polynomial

/-- First half. -/
def H1 : Prop :=
  ∀ (f : ℤ[X]), Nonempty (ℤ[X]) → 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    (∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)

/-- Second half. -/
def H2 : Prop :=
  ∀ (f : ℤ[X]), ¬ Nonempty (ℤ[X]) → 2 ≤ f.natDegree → Irreducible f → 0 < f.leadingCoeff → f.coeff 0 ≠ 0 →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    (∃ M : ℕ, ∀ n : ℕ, M ≤ n → 0 < f.eval (n : ℤ)) →
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ p : ℕ, p.Prime ∧ f.eval (n : ℤ) = (p : ℤ)

theorem main : H1 → H2 →
    OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro f
  by_cases hc : Nonempty (ℤ[X])
  · exact @h1 f hc
  · exact @h2 f hc

end OMA.R_Bunyakovsky_bunyakovsky_conjecture_R1_H2_R1_H2_R1
