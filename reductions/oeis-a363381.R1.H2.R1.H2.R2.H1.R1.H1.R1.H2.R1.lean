import OMAReductions.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1

/-!
Refine H2 at p = 300.
-/

namespace OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1

open OMA.S_oeis_a363381 Finset Polynomial
open Matrix

def H1 : Prop :=
  ∀ p : ℕ, 150 < p → p ≤ 300 → p ≤ 300 → p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (p:ℤ) ≤ (a.1-b.1) + (c.2-d.2)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p ≤ 300 → p.Prime → Odd p → ∀ P : Finset Cell, IsPattern p P →
    (∀ a ∈ P, ∀ b ∈ P, a.1-b.1 < (p:ℤ)-1 ∧ a.2-b.2 < (p:ℤ)-1) →
    ∃ a ∈ P, ∃ b ∈ P, ∃ c ∈ P, ∃ d ∈ P,
      (p:ℤ) ≤ (a.1-b.1) + (c.2-d.2)

theorem main : H1 → H2 → OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1.H2 := by
  intro h1 h2 p hlo
  by_cases h : p ≤ 300
  · exact h1 p hlo h
  · exact h2 p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a363381_R1_H2_R1_H2_R2_H1_R1_H1_R1_H2_R1
