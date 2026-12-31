import OMAReductions.R_mse_1726236_c2_R1

open OMA.S_mse_1726236_c2

private lemma factor_ge_one {p : ℕ} (hp : p.Prime) : 1 ≤ (1 - 1 / (p : ℝ))⁻¹ := by
  have hp_ge2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    linarith
  have hle1 : 1 - 1 / (p : ℝ) ≤ 1 := by
    have : 0 ≤ 1 / (p : ℝ) := by positivity
    linarith
  exact one_le_inv_iff₀.mpr ⟨hpos, hle1⟩

theorem OMA.solution : OMA.R_mse_1726236_c2_R1.H2 := by
  intro x y hxy
  unfold mertensProduct
  have hsub : (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime ⊆
      (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨lt_of_lt_of_le hp.1 (Nat.add_le_add_right (Nat.floor_mono hxy) 1), hp.2⟩
  have hsplit : (∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) =
      (∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime \
        (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) *
      (∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹) := by
    rw [Finset.prod_sdiff hsub]
  rw [hsplit]
  have h1 : 1 ≤ ∏ p ∈ (Finset.range (⌊y⌋₊ + 1)).filter Nat.Prime \
      (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ :=
    Finset.one_le_prod fun p hp => factor_ge_one (Finset.mem_filter.mp (Finset.mem_sdiff.mp hp).1).2
  have h2 : 0 ≤ ∏ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 - 1 / (p : ℝ))⁻¹ :=
    le_trans zero_le_one (Finset.one_le_prod fun p hp => factor_ge_one (Finset.mem_filter.mp hp).2)
  nlinarith
