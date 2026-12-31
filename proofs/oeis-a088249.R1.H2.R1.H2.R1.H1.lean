import OMAReductions.R_oeis_a088249_R1_H2_R1_H2_R1

-- Proof oeis-a088249.R1.H2.R1.H2.R1.H1:
-- For 12 < n ≤ 24, the n-th primes (1-indexed) are:
--   41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89.
-- Only n ∈ {20, 21, 22} (primes 71, 73, 79) have leading digit ∉ {2, 4, 5, 6, 8}.
-- Palindromic prime witnesses:
--   n = 20 (71): 71317
--   n = 21 (73): 73037
--   n = 22 (79): 797
-- Agent: Antigravity
-- Model: Gemini

open OMA.S_oeis_a088249

private lemma count_primes_89 :
    ∀ n : ℕ, 13 ≤ n → n ≤ 24 →
      nthPrime n = ([41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89] : List ℕ).getD (n - 13) 0 := by
  have h0 : Nat.count Nat.Prime 41 = 12 := by
    have : (Finset.range 41).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37} := by
      ext p; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro ⟨hp, hpr⟩
        interval_cases p <;> (try decide) <;> norm_num at hpr
      · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;>
          norm_num
    rw [Nat.count_eq_card_filter_range, this]
    decide
  have hnth : ∀ p k : ℕ, p.Prime → Nat.count Nat.Prime p = k → Nat.nth Nat.Prime k = p := by
    intro p k hp hk
    rw [← hk]
    exact Nat.nth_count hp
  have hstep : ∀ a b : ℕ, a < b → (∀ x : ℕ, a < x → x < b → ¬ x.Prime) → a.Prime →
      Nat.count Nat.Prime b = Nat.count Nat.Prime a + 1 := by
    intro a b hab hno ha
    have hsplit : (Finset.range b).filter Nat.Prime = insert a ((Finset.range a).filter Nat.Prime) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
      constructor
      · intro ⟨hxb, hxp⟩
        by_cases hxa : x < a
        · exact Or.inr ⟨hxa, hxp⟩
        · by_cases heq : x = a
          · exact Or.inl heq
          · exact absurd hxp (hno x (by omega) hxb)
      · rintro (rfl | ⟨hxa, hxp⟩)
        · exact ⟨hab, ha⟩
        · exact ⟨by omega, hxp⟩
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range, hsplit,
        Finset.card_insert_of_notMem (by simp)]
  have hc43 : Nat.count Nat.Prime 43 = 13 := by
    rw [hstep 41 43 (by omega) (by intro x h1 h2; interval_cases x; norm_num) (by norm_num), h0]
  have hc47 : Nat.count Nat.Prime 47 = 14 := by
    rw [hstep 43 47 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc43]
  have hc53 : Nat.count Nat.Prime 53 = 15 := by
    rw [hstep 47 53 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc47]
  have hc59 : Nat.count Nat.Prime 59 = 16 := by
    rw [hstep 53 59 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc53]
  have hc61 : Nat.count Nat.Prime 61 = 17 := by
    rw [hstep 59 61 (by omega) (by intro x h1 h2; interval_cases x; norm_num) (by norm_num), hc59]
  have hc67 : Nat.count Nat.Prime 67 = 18 := by
    rw [hstep 61 67 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc61]
  have hc71 : Nat.count Nat.Prime 71 = 19 := by
    rw [hstep 67 71 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc67]
  have hc73 : Nat.count Nat.Prime 73 = 20 := by
    rw [hstep 71 73 (by omega) (by intro x h1 h2; interval_cases x; norm_num) (by norm_num), hc71]
  have hc79 : Nat.count Nat.Prime 79 = 21 := by
    rw [hstep 73 79 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc73]
  have hc83 : Nat.count Nat.Prime 83 = 22 := by
    rw [hstep 79 83 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc79]
  have hc89 : Nat.count Nat.Prime 89 = 23 := by
    rw [hstep 83 89 (by omega) (by intro x h1 h2; interval_cases x <;> norm_num) (by norm_num), hc83]
  intro n hlo hhi
  interval_cases n
  · exact hnth 41 12 (by norm_num) h0
  · exact hnth 43 13 (by norm_num) hc43
  · exact hnth 47 14 (by norm_num) hc47
  · exact hnth 53 15 (by norm_num) hc53
  · exact hnth 59 16 (by norm_num) hc59
  · exact hnth 61 17 (by norm_num) hc61
  · exact hnth 67 18 (by norm_num) hc67
  · exact hnth 71 19 (by norm_num) hc71
  · exact hnth 73 20 (by norm_num) hc73
  · exact hnth 79 21 (by norm_num) hc79
  · exact hnth 83 22 (by norm_num) hc83
  · exact hnth 89 23 (by norm_num) hc89

theorem OMA.solution :
    OMA.R_oeis_a088249_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi hmsd
  have hq := count_primes_89 n (by omega) hhi
  interval_cases n
  · rw [hq] at hmsd; exact absurd (by decide : msd10 41 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 43 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 47 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 53 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 59 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 61 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 67 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq]; exact ⟨71317, by norm_num, by decide, by decide⟩
  · rw [hq]; exact ⟨73037, by norm_num, by decide, by decide⟩
  · rw [hq]; exact ⟨797, by norm_num, by decide, by decide⟩
  · rw [hq] at hmsd; exact absurd (by decide : msd10 83 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
  · rw [hq] at hmsd; exact absurd (by decide : msd10 89 ∈ ({2, 4, 5, 6, 8} : Finset ℕ)) hmsd
