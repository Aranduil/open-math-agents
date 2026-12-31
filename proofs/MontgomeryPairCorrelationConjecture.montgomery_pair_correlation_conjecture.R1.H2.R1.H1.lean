import OMAReductions.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1

-- Credit: @Oceanswave

/-!
# Proof of `MontgomeryPairCorrelationConjecture.montgomery_pair_correlation_conjecture.R1.H2.R1.H1`

Disjoint-slice superadditivity of `zetaPairCorrelationCount`: fibrewise over each ordinate `γ`, the
zero sets for the spacing intervals `[a, r]` and `{b}` are disjoint subsets of the one for `[a, b]`.
-/

open OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1 in
theorem OMA.solution :
    OMA.R_MontgomeryPairCorrelationConjecture_montgomery_pair_correlation_conjecture_R1_H2_R1.H1 := by
  intro T a r b hT har hrb
  have hlog := Real.log_pos hT
  have h : 2 * Real.pi * r / Real.log T < 2 * Real.pi * b / Real.log T := by gcongr
  unfold MontgomeryPairCorrelationConjecture.zetaPairCorrelationCount
  rw [← finsum_mem_add_distrib' (finite_mul_ordinate_support T _)
    (finite_mul_ordinate_support T _)]
  simp only [← mul_add]
  refine finsum_ordinate_le fun γ _ ↦ ?_
  have hB (u v : ℝ) : Bornology.IsBounded {s : ℂ | s.re = 1 / 2 ∧ s.im ∈ Set.Ioc 0 T ∧
      u ≤ s.im - γ ∧ s.im - γ ≤ v} :=
    (criticalStrip_isBounded T).subset fun s hs ↦ ⟨hs.1, hs.2.1⟩
  rw [← zeroCountOn_riemannZeta_union_inter (hB _ _) (hB _ _),
    Set.disjoint_iff_inter_eq_empty.1 (Set.disjoint_left.2 fun s hs ht ↦
      (hs.2.2.2.trans_lt h).not_ge ht.2.2.1), Complex.zeroCountOn_empty, add_zero]
  refine zeroCountOn_riemannZeta_mono (Set.union_subset ?_ ?_) (hB _ _)
  · exact fun s hs ↦ ⟨hs.1, hs.2.1, hs.2.2.1, hs.2.2.2.trans h.le⟩
  · exact fun s hs ↦ ⟨hs.1, hs.2.1, le_trans (by gcongr; linarith) hs.2.2.1, hs.2.2.2⟩
