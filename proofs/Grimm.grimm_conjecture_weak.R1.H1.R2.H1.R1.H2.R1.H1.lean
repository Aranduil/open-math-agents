import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H1_R1_H2_R1

/-! The interval hits 420, hence either 419 or 421. -/

-- Step Grimm.grimm_conjecture_weak.R1.H1.R2.H1.R1.H2.R1.H1: hypothesis H1 of reduction Grimm.grimm_conjecture_weak.R1.H1.R2.H1.R1.H2.R1
-- Credit: @Cameron-Lyons
-- Credit: @benfavre
theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R2_H1_R1_H2_R1.H1 := by
  intro n k a b c d _ _ _ ⟨j,h⟩ f
  have g : k ≤ 9 := d.trans ((Nat.log_mono_right b).trans (by decide))
  have l : (Finset.Ico 1 k).lcm id ∣ 840 := by interval_cases k <;> decide
  obtain ⟨w,e⟩ := h.trans l
  have t : n+j = 420 := by
    have : w ≤ 2 := by
      have := Nat.mul_le_mul_right w (show 300 ≤ n+j by omega)
      omega
    interval_cases w <;> omega
  let p := if n = 420 then 421 else 419
  have hp : Nat.Prime p ∧ n ≤ p ∧ p < n+k := by
    unfold p
    split <;> exact ⟨by norm_num, by omega, by omega⟩
  exact ((f ⟨p-n, by omega⟩).2 (by simpa [Nat.add_sub_of_le hp.2.1] using hp.1)).elim
