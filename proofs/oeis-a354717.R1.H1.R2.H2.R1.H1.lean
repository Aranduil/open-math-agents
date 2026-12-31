import OMAReductions.R_oeis_a354717_R1_H1_R2_H2_R1

-- Credit: @ordinarybob
-- Source: https://oeis.org/A354717

theorem OMA.solution : OMA.R_oeis_a354717_R1_H1_R2_H2_R1.H1 := by
  intro a ha m
  let T1 : Finset ℕ := (Finset.range (20 * m)).image (fun q => 6 * q + 1)
  let T2 : Finset ℕ := (Finset.range (20 * m)).image (fun q => 6 * q + 5)
  have hmaps : ∀ i ∈ (Finset.range (120 * m)).filter
      (fun i => a i ≤ 120 * m ∧ ¬ 2 ∣ a i ∧ ¬ 3 ∣ a i), a i ∈ T1 ∪ T2 := by
    intro i hi
    obtain ⟨_, hle, h2, h3⟩ := Finset.mem_filter.mp hi
    have h2' : a i % 2 ≠ 0 := fun h => h2 (Nat.dvd_of_mod_eq_zero h)
    have h3' : a i % 3 ≠ 0 := fun h => h3 (Nat.dvd_of_mod_eq_zero h)
    have hq : a i / 6 < 20 * m := by omega
    rw [Finset.mem_union]
    rcases show a i = 6 * (a i / 6) + 1 ∨ a i = 6 * (a i / 6) + 5 by omega with h | h
    · left
      exact Finset.mem_image.mpr ⟨a i / 6, Finset.mem_range.mpr hq, h.symm⟩
    · right
      exact Finset.mem_image.mpr ⟨a i / 6, Finset.mem_range.mpr hq, h.symm⟩
  have hle_card : ((Finset.range (120 * m)).filter
      (fun i => a i ≤ 120 * m ∧ ¬ 2 ∣ a i ∧ ¬ 3 ∣ a i)).card ≤ (T1 ∪ T2).card :=
    Finset.card_le_card_of_injOn a hmaps (fun _ _ _ _ h => ha h)
  have hT : (T1 ∪ T2).card ≤ 40 * m := by
    have h1 : T1.card ≤ 20 * m :=
      Finset.card_image_le.trans (by simp)
    have h2 : T2.card ≤ 20 * m :=
      Finset.card_image_le.trans (by simp)
    have hu := Finset.card_union_le T1 T2
    omega
  exact hle_card.trans hT
