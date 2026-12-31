import OMAReductions.R_Erdos25_erdos_25_R2

-- Step Erdos25.erdos_25.R2.H1: hypothesis H1 of reduction Erdos25.erdos_25.R2
-- Credit: @Stewasev

theorem OMA.solution : OMA.R_Erdos25_erdos_25_R2.H1 := by
  intro seq_n seq_a h0 _hmono
  refine ⟨0, ?_⟩
  unfold Set.HasLogDensity
  classical
  refine tendsto_const_nhds.congr fun n => ?_
  symm
  refine Finset.sum_eq_zero fun k hk => ?_
  have hmem : ∀ i, (k : ℤ) < seq_n i ∨ ¬((k : ℤ) ≡ seq_a i [ZMOD seq_n i]) :=
    (Finset.mem_filter.mp hk).2
  have h0' := hmem 0
  rw [h0] at h0'
  have hmod : ((k : ℤ) ≡ seq_a 0 [ZMOD (1 : ℕ)]) := by
    simp [Int.ModEq]
  have hlt : (k : ℤ) < (1 : ℕ) := h0'.resolve_right (not_not.mpr hmod)
  have hk0 : k = 0 := by omega
  simp [hk0]
