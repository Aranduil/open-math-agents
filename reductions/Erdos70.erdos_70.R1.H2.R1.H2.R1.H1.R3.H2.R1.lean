import OMAReductions.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H1_R3

-- Reduction Erdos70.erdos_70.R1.H2.R1.H2.R1.H1.R3.H2.R1 of step Erdos70.erdos_70.R1.H2.R1.H2.R1.H1.R3.H2
-- Credit: @adavidzh


namespace OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H1_R3_H2_R1

open Filter
open Finset
open Ordinal
open Cardinal

/-- First half. -/
def H1 : Prop :=
  ∀ (β : Ordinal.{0}) (k : ℕ), Nonempty (Ordinal.{0}) → k % 5 ≠ 0 → β.card ≤ ℵ₀ → 3 ≤ k → Even k →
    ∀ (r : ℝ → ℝ → ℝ → Prop),
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)) →
      (¬ ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r) →
      (∀ f : ℝ ↪o ℝ, ∃ s : Set ℝ, s ⊆ Set.range f ∧ Cardinal.mk s = k ∧
        s.Triplewise (fun x y z => ¬ r x y z)) →
      ∃ s : Set ℝ, Cardinal.mk s = ↑(k + 1) ∧ s.Triplewise (fun x y z => ¬ r x y z)

/-- Second half. -/
def H2 : Prop :=
  ∀ (β : Ordinal.{0}) (k : ℕ), ¬ Nonempty (Ordinal.{0}) → k % 5 ≠ 0 → β.card ≤ ℵ₀ → 3 ≤ k → Even k →
    ∀ (r : ℝ → ℝ → ℝ → Prop),
      (∀ x y z, x ≠ y → y ≠ z → x ≠ z →
        (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)) →
      (¬ ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r) →
      (∀ f : ℝ ↪o ℝ, ∃ s : Set ℝ, s ⊆ Set.range f ∧ Cardinal.mk s = k ∧
        s.Triplewise (fun x y z => ¬ r x y z)) →
      ∃ s : Set ℝ, Cardinal.mk s = ↑(k + 1) ∧ s.Triplewise (fun x y z => ¬ r x y z)

theorem main : H1 → H2 →
    OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H1_R3.H2 := by
  intro h1 h2
  dsimp only [H1, H2] at h1 h2
  intro β k
  by_cases hc : Nonempty (Ordinal.{0})
  · exact @h1 β k hc
  · exact @h2 β k hc

end OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H1_R3_H2_R1
