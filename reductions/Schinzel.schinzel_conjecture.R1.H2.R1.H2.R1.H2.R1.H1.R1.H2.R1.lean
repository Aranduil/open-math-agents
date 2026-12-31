import OMAReductions.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1

-- Reduction Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2.R1 of step Schinzel.schinzel_conjecture.R1.H2.R1.H2.R1.H2.R1.H1.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1

open Polynomial Finset Filter
open scoped Classical

/-- First half. -/
def H1 : Prop :=
  ∀ (fs : Finset ℤ[X]), fs.Nonempty → 10 < fs.card → ∀ (D : ℕ),
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ f.natDegree ≤ D ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card → ∀ c : ℕ, ∃ᶠ j : ℕ in atTop,
      c * 2 ^ ((2 * D + 2) * j) < ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
        ∀ f ∈ fs, ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ f.eval (n : ℤ) = (p : ℤ) ^ k).card

/-- Second half. -/
def H2 : Prop :=
  ∀ (fs : Finset ℤ[X]), ¬ fs.Nonempty → 10 < fs.card → ∀ (D : ℕ),
    (∀ f ∈ fs, 1 ≤ f.natDegree ∧ f.natDegree ≤ D ∧ Irreducible f ∧ 0 < f.leadingCoeff) →
    (∀ p : ℕ, p.Prime → ∃ r : ℕ, r < p ∧ ∀ f ∈ fs, ¬ (p : ℤ) ∣ f.eval (r : ℤ)) →
    2 ≤ fs.card → ∀ c : ℕ, ∃ᶠ j : ℕ in atTop,
      c * 2 ^ ((2 * D + 2) * j) < ((Ioc (2 ^ ((2 * D + 3) * j) / 2)
        (2 ^ ((2 * D + 3) * j))).filter fun (n : ℕ) =>
        ∀ f ∈ fs, ∃ p k : ℕ, p.Prime ∧ 0 < k ∧ f.eval (n : ℤ) = (p : ℤ) ^ k).card

theorem main : H1 → H2 →
    OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro fs
  by_cases hc : fs.Nonempty
  · exact @h1 fs hc
  · exact @h2 fs hc

end OMA.R_Schinzel_schinzel_conjecture_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
