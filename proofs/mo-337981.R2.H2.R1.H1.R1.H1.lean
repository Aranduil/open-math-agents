import OMAReductions.R_mo_337981_R2_H2_R1_H1_R1

/-
Split the reciprocal sum at K. The first part is at most K. Cauchy
and a telescoping estimate bound the square of the tail by the cardinality
divided by K. Combining the two bounds gives the cubic cutoff.
-/

open Finset

namespace ReciprocalCount

private theorem tail_sq (T : Finset ℕ) {k : ℕ} (hk : 0 < k)
    (hT : ∀ d ∈ T, k < d) :
    (∑ d ∈ T, ((d : ℚ)⁻¹)^2) ≤ (k : ℚ)⁻¹ := by
  induction T using Finset.strongInductionOn generalizing k with
  | _ T ih =>
    rcases T.eq_empty_or_nonempty with he | hn
    · simp [he]
    let m := T.min' hn
    have hm : m ∈ T := T.min'_mem hn
    have hkm := hT m hm
    have hm0 : 0 < m := hk.trans hkm
    have hrest := ih (T.erase m) (erase_ssubset hm) hm0
      (fun _ h => T.min'_lt_of_mem_erase_min' hn h)
    have hk' : (0 : ℚ) < k := by exact_mod_cast hk
    have hm' : (0 : ℚ) < m := by exact_mod_cast hm0
    have hkm' : (k : ℚ) + 1 ≤ m := by exact_mod_cast hkm
    rw [← add_sum_erase T _ hm]
    refine (add_le_add le_rfl hrest).trans ?_
    field_simp
    nlinarith

theorem bound (D : Finset ℕ) (K : ℕ) (hD : ∀ d ∈ D, 0 < d) (hK : 0 < K)
    (h : 4 * (D.card : ℚ) ≤ K * (∑ d ∈ D, (d : ℚ)⁻¹)^2) :
    D.card ≤ K^3 := by
  let S := D.filter (fun d => d ≤ K)
  let T := D \ S
  let W := fun U : Finset ℕ => ∑ d ∈ U, (d : ℚ)⁻¹
  have hs : S ⊆ D := filter_subset _ _
  have ht : T ⊆ D := sdiff_subset
  have hsK : S ⊆ Icc 1 K := by
    intro d hd
    exact mem_Icc.mpr ⟨hD d (hs hd), (mem_filter.mp hd).2⟩
  have hsC : S.card ≤ K := by simpa using card_le_card hsK
  have hT : ∀ d ∈ T, K < d := by
    intro d hd
    exact lt_of_not_ge (fun he => (mem_sdiff.mp hd).2 (mem_filter.mpr ⟨ht hd,he⟩))
  have hsW : W S ≤ K := calc
    _ ≤ ∑ _d ∈ S, (1 : ℚ) := sum_le_sum (fun d hd =>
      inv_le_one_of_one_le₀ (by exact_mod_cast hD d (hs hd)))
    _ ≤ _ := by simpa using (show (S.card : ℚ) ≤ K by exact_mod_cast hsC)
  have hsW0 : 0 ≤ W S := by unfold W; positivity
  have hs2 := pow_le_pow_left₀ hsW0 hsW 2
  have ht2 : (W T)^2 ≤ (D.card : ℚ) * (K : ℚ)⁻¹ := calc
    _ ≤ (T.card : ℚ) * ∑ d ∈ T, ((d : ℚ)⁻¹)^2 := by
      simpa [W] using sum_mul_sq_le_sq_mul_sq T (fun _ => (1 : ℚ)) (fun d => (d : ℚ)⁻¹)
    _ ≤ _ := mul_le_mul (by exact_mod_cast card_le_card ht) (tail_sq T hK hT)
      (by positivity) (by positivity)
  have hK' : (0 : ℚ) < K := by exact_mod_cast hK
  have htail : (K : ℚ) * (W T)^2 ≤ D.card := by
    refine (mul_le_mul_of_nonneg_left ht2 hK'.le).trans_eq ?_
    field_simp
  have hw : W T + W S = W D := sum_sdiff hs
  change 4 * (D.card : ℚ) ≤ K * W D ^ 2 at h
  rw [← hw] at h
  have hc : (D.card : ℚ) ≤ (K : ℚ)^3 := by
    linarith only [h, htail, mul_le_mul_of_nonneg_left hs2 hK'.le,
      mul_nonneg hK'.le (sq_nonneg (W T - W S))]
  exact_mod_cast hc

end ReciprocalCount

theorem OMA.solution : OMA.R_mo_337981_R2_H2_R1_H1_R1.H1 := by
  exact ReciprocalCount.bound
