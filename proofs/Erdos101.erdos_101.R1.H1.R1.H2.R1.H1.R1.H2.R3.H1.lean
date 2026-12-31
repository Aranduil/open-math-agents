import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3

-- Step Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3.H1: hypothesis H1 of reduction Erdos101.erdos_101.R1.H1.R1.H2.R1.H1.R3
-- Credit: @gitcommit90
-- H1 := ∀ τ : ℝ, 0 < τ →     ∀ S T : Finset ℝ², T ⊆ S →     ∀ F : MvPolynomial (Fin 2) ℝ,       τ * S.card ≤ T.card →       (∀ p ∈ T, ∃ A : Finset (AffineSubspace ℝ ℝ²), τ * S.card ≤ A.card ∧         ∀ L ∈ A, p ∈ L ∧ L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           2 ≤ (S.filter (fun x => x ∈ L ∧ eval (fun i => x i) F = 0)).card) →       ∃ I : Finset (ℝ² × AffineSubspace ℝ ℝ²),         τ ^ 2 * (S.card : ℝ) ^ 2 ≤ I.card ∧         ∀ e ∈ I, e.1 ∈ T ∧ e.1 ∈ e.2 ∧ e.2 ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧           2 ≤ (S.filter (fun x => x ∈ e.2 ∧ eval (fun i => x i) F = 0)).card

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H2_R1_H1_R1_H2_R3.H1 := by
  classical
  intro τ hτ S T _ F hT h
  choose! A hA using h
  refine ⟨(T.sigma A).map (Equiv.sigmaEquivProd _ _).toEmbedding, ?_, fun e he => ?_⟩
  · rw [Finset.card_map, Finset.card_sigma, Nat.cast_sum]
    calc τ ^ 2 * (S.card : ℝ) ^ 2 = τ * S.card * (τ * S.card) := by ring
      _ ≤ T.card * (τ * S.card) := by gcongr
      _ = T.card • (τ * S.card) := (nsmul_eq_mul _ _).symm
      _ ≤ _ := Finset.card_nsmul_le_sum _ _ _ fun p hp => (hA p hp).1
  · obtain ⟨⟨p, L⟩, hx, rfl⟩ := Finset.mem_map.1 he
    obtain ⟨hp, hL⟩ := Finset.mem_sigma.1 hx
    exact ⟨hp, (hA p hp).2 L hL⟩
