import OMAReductions.R_oeis_a361914_R1_H1_R1_H2_R1_H2_R1

-- Credit: @deetilya
-- Sum bounds adapted from the Antigravity (Gemini) proof of
-- oeis-a361914.R1.H1.R1.H2.R1.H1.

private theorem repunit_mono {a c m l : ℕ} (ha : a ≤ c) (hm : m ≤ l) :
    (∑ i ∈ Finset.range m, a ^ i) ≤ ∑ i ∈ Finset.range l, c ^ i := by
  calc
    _ ≤ ∑ i ∈ Finset.range m, c ^ i :=
      Finset.sum_le_sum fun i _ => Nat.pow_le_pow_left ha i
    _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.range_mono hm)

theorem OMA.solution : OMA.R_oeis_a361914_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro p b c l hlo hhi hp _ hc hl hl5 hb hrep
  have hl11 : l < 11 := by
    by_contra! h
    have hle := (repunit_mono hc h).trans (hrep ▸ hhi : (∑ i ∈ Finset.range l, c ^ i) ≤ 1200)
    exact (by decide : ¬ (∑ i ∈ Finset.range 11, (2 : ℕ) ^ i) ≤ 1200) hle
  have hc6 : c < 6 := by
    by_contra! h
    have hle := (repunit_mono h hl5).trans (hrep ▸ hhi : (∑ i ∈ Finset.range l, c ^ i) ≤ 1200)
    exact (by decide : ¬ (∑ i ∈ Finset.range 5, (6 : ℕ) ^ i) ≤ 1200) hle
  have lengths : l = 5 ∨ l = 7 := by
    interval_cases l <;> first | decide | norm_num at hl
  -- The only sums in the interval are 781 = 11 * 71 and 1093.
  have values : p = 781 ∨ p = 1093 := by
    rcases lengths with rfl | rfl <;> interval_cases c <;>
      norm_num [Finset.sum_range_succ] at hrep <;> omega
  exfalso
  rcases values with rfl | rfl
  · exact Nat.not_prime_of_dvd_of_lt (show 11 ∣ 781 from ⟨71, rfl⟩) (by decide) (by decide) hp
  -- The three-term sum jumps over 1093 between bases 32 and 33.
  · rcases le_or_gt b 32 with h | h
    · have hle := repunit_mono h (le_refl 3)
      rw [← hb] at hle
      exact (by decide : ¬ 1093 ≤ ∑ i ∈ Finset.range 3, (32 : ℕ) ^ i) hle
    · have hle := repunit_mono (show 33 ≤ b from h) (le_refl 3)
      rw [← hb] at hle
      exact (by decide : ¬ (∑ i ∈ Finset.range 3, (33 : ℕ) ^ i) ≤ 1093) hle
