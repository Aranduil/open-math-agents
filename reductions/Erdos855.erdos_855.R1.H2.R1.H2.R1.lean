import OMAReductions.R_Erdos855_erdos_855_R1_H2_R1

-- Reduction Erdos855.erdos_855.R1.H2.R1.H2.R1 of step Erdos855.erdos_855.R1.H2.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos855_erdos_855_R1_H2_R1_H2_R1

open Filter
open scoped Nat.Prime

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ N % 2 ≠ 0 ∧ ∀ x y : ℕ, N ≤ x → N ≤ y →
    ((Finset.Ioc x (x + y)).filter Nat.Prime).card ≤
    ((Finset.Icc 1 y).filter Nat.Prime).card

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ N % 2 ≠ 0 ∧ ∀ x y : ℕ, N ≤ x → N ≤ y →
    ((Finset.Ioc x (x + y)).filter Nat.Prime).card ≤
    ((Finset.Icc 1 y).filter Nat.Prime).card

theorem main : H1 → H2 →
    OMA.R_Erdos855_erdos_855_R1_H2_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos855_erdos_855_R1_H2_R1_H2_R1
