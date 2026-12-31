import OMAReductions.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H2_R2_H2_R1

-- Step Erdos70.erdos_70.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2: hypothesis H2 of reduction Erdos70.erdos_70.R1.H2.R1.H2.R1.H2.R2.H2.R1
-- Credit: @doncan-orozco
-- H2 := ∀ (β : Ordinal.{0}) (k : ℕ), ¬ Nonempty (Ordinal.{0}) → k % 4 ≠ 0 → β.card ≤ ℵ₀ → 3 ≤ k → Odd k →     ∀ (r : ℝ → ℝ → ℝ → Prop),       (∀ x y z, x ≠ y → y ≠ z → x ≠ z →         (r x y z ↔ r y x z) ∧ (r x y z ↔ r x z y)) →       (¬ ∃ e : β.ToType ↪o ℝ, (Set.range e).Triplewise r) →       (∀ f : ℝ ↪o ℝ, ∃ s : Set ℝ, s ⊆ Set.range f ∧ Cardinal.mk s = k ∧         s.Triplewise (fun x y z => ¬ r x y z)) →       ∃ s : Set ℝ, Cardinal.mk s = ↑(k + 1) ∧ s.Triplewise (fun x y z => ¬ r x y z)

theorem OMA.solution : OMA.R_Erdos70_erdos_70_R1_H2_R1_H2_R1_H2_R2_H2_R1.H2 := by
  intro β k hn
  exact absurd ⟨β⟩ hn

