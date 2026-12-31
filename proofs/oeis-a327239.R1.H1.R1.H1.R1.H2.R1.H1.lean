-- Credit: @dynamicwebpaige

import OMAReductions.R_oeis_a327239_R1_H1_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_oeis_a327239_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro f hf L m
  let g : ℕ → ℝ := fun i => (∑ j ∈ Finset.range L, f (i + j)) ^ 2
  have hshift :
      (∑ i ∈ Finset.range m, g i) + ∑ i ∈ Finset.range L, g (m + i) =
      (∑ i ∈ Finset.range L, g i) + ∑ i ∈ Finset.range m, g (i + L) := by
    rw [← Finset.sum_range_add, Nat.add_comm m L, Finset.sum_range_add]
    simp only [Nat.add_comm L]
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range L, g i :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hterm : ∀ i, g i ≤ (L : ℝ) ^ 2 := fun i => by
    have hlo : -(L : ℝ) ≤ ∑ j ∈ Finset.range L, f (i + j) := by
      simpa using Finset.sum_le_sum (s := Finset.range L) fun j _ => (hf (i + j)).1
    have hhi : ∑ j ∈ Finset.range L, f (i + j) ≤ (L : ℝ) := by
      simpa using Finset.sum_le_sum (s := Finset.range L) fun j _ => (hf (i + j)).2
    dsimp only [g]
    nlinarith [mul_nonneg (sub_nonneg.mpr hhi) (sub_nonneg.mpr hlo)]
  have htail : ∑ i ∈ Finset.range L, g (m + i) ≤ (L : ℝ) ^ 3 := by
    calc
      ∑ i ∈ Finset.range L, g (m + i)
          ≤ ∑ _i ∈ Finset.range L, (L : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => hterm (m + i)
      _ = (L : ℝ) ^ 3 := by
            simp [pow_succ, mul_comm]
  change (∑ i ∈ Finset.range m, g (i + L)) ≤ (∑ i ∈ Finset.range m, g i) + (L : ℝ) ^ 3
  linarith
