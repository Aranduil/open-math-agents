import OMAReductions.R_Erdos855_erdos_855_R2_H2_R2_H3_R1

-- Reduction Erdos855.erdos_855.R2.H2.R2.H3.R1.H2.R1 of step Erdos855.erdos_855.R2.H2.R2.H3.R1.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos855_erdos_855_R2_H2_R2_H3_R1_H2_R1

open Finset Filter
open scoped Nat.Prime
open OMA.R_Erdos855_erdos_855_R2_H2_R2

/-- First half. -/
def H1 : Prop :=
  ∃ (N : ℕ), N % 2 = 0 ∧ N % 2 ≠ 0 ∧ ∀ x y : ℕ, N ≤ y →
    (y+1)^3 ≤ x+y →
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card - π y ≤
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card

/-- Second half. -/
def H2 : Prop :=
  ∃ (N : ℕ), N % 2 ≠ 0 ∧ N % 2 ≠ 0 ∧ ∀ x y : ℕ, N ≤ y →
    (y+1)^3 ≤ x+y →
    ((Icc 1 y).filter fun a => (x % primorial y + a).Coprime (primorial y)).card - π y ≤
    ((Ioc y (x+y).sqrt).filter fun p =>
      p.Prime ∧ (x/p+1)*p ≤ x+y ∧ p ≤ (x/p+1).minFac).card

theorem main : H1 → H2 →
    OMA.R_Erdos855_erdos_855_R2_H2_R2_H3_R1.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  rcases h1 with ⟨N, _hc, hrest⟩
  exact ⟨N, hrest⟩

end OMA.R_Erdos855_erdos_855_R2_H2_R2_H3_R1_H2_R1
