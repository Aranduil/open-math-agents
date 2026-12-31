import OMAReductions.R_mo_161287_R3_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1

theorem OMA.solution : OMA.R_mo_161287_R3_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro D inst e v f _ mp L A rg F g o W z hz hcan hlo hhi
  have h5 := hcan 5 (by omega)
  let d : ℕ → ℕ := fun i => min (Function.minimalPeriod (⇑f) (e ((⇑f)^[i] z)) - 5) 4
  have hd : ∀ i, d i ≤ 4 := fun i => Nat.min_le_right _ _
  have hper : ∀ k, (⇑f)^[k + 7] z = (⇑f)^[k] z := fun k => by
    rw [Function.iterate_add_apply, ← hz, Function.iterate_minimalPeriod]
  have hd7 : ∀ k, d (k + 7) = d k := fun k => by
    simp only [d, hper]
  have hW6 : W 6 z = 3125 * d 0 + 625 * d 1 + 125 * d 2 + 25 * d 3 + 5 * d 4 + d 5 := by
    simp only [W, mp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change 5 ^ 5 * d 0 + 5 ^ 4 * d 1 + 5 ^ 3 * d 2 + 5 ^ 2 * d 3 + 5 ^ 1 * d 4 + 5 ^ 0 * d 5 = _
    omega
  have hW7 : W 7 z = 15625 * d 0 + 3125 * d 1 + 625 * d 2 + 125 * d 3 + 25 * d 4 + 5 * d 5 + d 6 := by
    simp only [W, mp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    change 5 ^ 6 * d 0 + 5 ^ 5 * d 1 + 5 ^ 4 * d 2 + 5 ^ 3 * d 3 + 5 ^ 2 * d 4 + 5 ^ 1 * d 5 + 5 ^ 0 * d 6 = _
    omega
  have hW7r : W 7 ((⇑f)^[5] z) = 15625 * d 5 + 3125 * d 6 + 625 * d 0 + 125 * d 1 + 25 * d 2 + 5 * d 3 + d 4 := by
    simp only [W, mp, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, ← Function.iterate_add_apply]
    change 5 ^ 6 * d 5 + 5 ^ 5 * d 6 + 5 ^ 4 * d (0 + 7) + 5 ^ 3 * d (1 + 7) + 5 ^ 2 * d (2 + 7) + 5 ^ 1 * d (3 + 7) + 5 ^ 0 * d (4 + 7) = _
    rw [hd7 0, hd7 1, hd7 2, hd7 3, hd7 4]
    omega
  have h0 := hd 0; have h1 := hd 1; have h2 := hd 2
  have h3 := hd 3; have h4 := hd 4; have h5' := hd 5; have h6 := hd 6
  omega
