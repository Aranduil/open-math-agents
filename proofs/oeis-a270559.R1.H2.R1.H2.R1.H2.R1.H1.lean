import OMAReductions.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1

-- Step oeis-a270559.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a270559.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons

private theorem descentNorm (n : ℕ) :
    ∀ k t : ℤ, k = n → 0 < k → k ∣ t^2 + 2 →
      ∃ a b : ℤ, k = a^2 + 2*b^2 ∧ k ∣ a - t*b := by
  refine Nat.strong_induction_on n ?_
  intro n ih k t hkn hk ht
  by_cases h1 : k = 1
  · rw [h1]
    exact ⟨1, 0, by norm_num, one_dvd _⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨r, ⟨q,hq⟩, hl, hu⟩ :
      ∃ r : ℤ, k ∣ t - r ∧ -k ≤ 2*r ∧ 2*r ≤ k := by
    have hm := Int.emod_nonneg t (ne_of_gt hk)
    have hn := Int.emod_lt_of_pos t hk
    have he := Int.emod_add_mul_ediv t k
    by_cases hh : 2*(t%k) ≤ k
    · exact ⟨t%k, ⟨t/k, by omega⟩, by omega, hh⟩
    · exact ⟨t%k-k, ⟨t/k+1, by rw [mul_add, mul_one]; omega⟩, by omega, by omega⟩
  obtain ⟨m,hm⟩ : k ∣ r^2 + 2 := by
    obtain ⟨w,hw⟩ := ht
    exact ⟨w-q*(t+r), by linear_combination hw - (t+r)*hq⟩
  have hm0 : 0 < m := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hk.le h, sq_nonneg r]
  have hmk : m < k := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_left h hk.le, sq_nonneg (k-2),
      mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl)]
  obtain ⟨c,d,hc,b,hb⟩ := ih m.toNat (by omega) m r (by omega) hm0 ⟨k, by rw [hm, mul_comm]⟩
  have hD : m*b^2 + 2*r*b*d + k*d^2 = 1 := by
    apply mul_left_cancel₀ (ne_of_gt hm0)
    rw [show c = m*b+r*d by omega] at hc
    linear_combination -hc - d^2 * hm
  refine ⟨r*b+k*d, b, ?_, d-q*b, ?_⟩
  · linear_combination -k*hD - b^2*hm
  · linear_combination -b*hq

theorem OMA.solution : OMA.R_oeis_a270559_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro k t hk ht
  obtain ⟨a,b,hab,q,hq⟩ := descentNorm k.toNat k t (by omega) hk ht
  obtain ⟨s,hs⟩ := ht
  exact ⟨a,b,hab,Or.inr ⟨t*q+s*b, by linear_combination t*hq + b*hs⟩⟩
