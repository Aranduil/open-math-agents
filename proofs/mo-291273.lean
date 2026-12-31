import OMAStatements.S_mo_291273

open OMA.S_mo_291273 Matrix Finset in
theorem OMA.solution : type_of% @OMA.S_mo_291273.main := by
  intro ι _ _ P π hP hr hπ _ hs K
  have c k (f : ι → ℝ) : energy π (P ^ k *ᵥ f) ≤ energy π f := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← mulVec_mulVec]
      generalize P ^ k *ᵥ f = g at *
      have d i := even_two.convexOn_pow.map_sum_le (λ j _ ↦ hP i j) (hr i) (λ j _ ↦ Set.mem_univ (g j))
      refine (sum_le_sum (s := univ) λ i _ ↦ mul_le_mul_of_nonneg_left (d i) (hπ i).le).trans (Eq.trans_le ?_ ih)
      simp only [smul_eq_mul, mul_sum]
      rw [sum_comm]
      simp [energy, ← mul_assoc, ← sum_mul, hs]
  have b k : 0 ≤ gapRatio P π k ∧ gapRatio P π k ≤ 1 / (k + 1) := by
    let s := rayleighValues P π (k + 1)
    have : sSup s ≤ 1 := Real.sSup_le (by
      rintro a (rfl | ⟨f, -, h, rfl⟩)
      · simp
      · exact h ▸ c _ f) zero_le_one
    have := Real.sSup_nonneg' (s := s) ⟨0, .inl rfl, le_rfl⟩
    unfold gapRatio
    unfold s at *
    constructor <;> bound
  have r : BddAbove (Set.range (gapRatio P π)) :=
    ⟨1, by rintro _ ⟨k,rfl⟩; exact (b k).2.trans (by bound)⟩
  have t : 0 ≤ truncatedGap P π K := Real.sSup_nonneg' ⟨0, .inl rfl, le_rfl⟩
  have l := (b 0).1.trans (le_ciSup r 0)
  refine ⟨Real.sSup_le ?_ l, ciSup_le λ k ↦ ?_⟩
  · rintro a (rfl | ⟨k, -, rfl⟩)
    · exact l
    · exact le_ciSup r k
  · obtain h | h := lt_or_ge k K
    · exact le_add_of_le_of_nonneg (le_csSup ((r.insert 0).mono (by grind)) (.inr ⟨k,h,rfl⟩)) (by positivity)
    · linarith [b k, Nat.one_div_le_one_div (α := ℝ) h]
