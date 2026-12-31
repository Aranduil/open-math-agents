import OMAReductions.R_oeis_a246452_R1_H2_R1_H2_R2_H1_R1_H2_R1

-- Credit: @vavo

open OMA.S_oeis_a246452 Finset

private lemma passes (z D : ℕ) (h : (z^2+1).Prime) :
    ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1 := by
  intro q hp hb hd
  have hq := hp.two_le
  have hz : z ≤ z^2 + 1 := by nlinarith
  rcases (Nat.dvd_prime h).mp hd with h | h <;> omega

set_option maxHeartbeats 22000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H1_R1_H2_R1.H1 := by
  classical
  intro m lo hi hm hr
  unfold InA at hm
  · have eq : m = 10 * (m / 10) + 0 := by omega
    generalize m / 10 = k at eq
    subst m
    have ha : 111 ≤ k := by omega
    have hb : k ≤ 220 := by omega
    interval_cases k
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {16, 74, 130, 180, 204, 210}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {4, 6, 10, 26, 54, 56}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {26, 36, 54, 66, 116, 130, 150}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {14, 16, 116, 134, 146, 150, 184}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 6, 14, 26, 74, 110, 146}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {16, 20, 24, 26, 66, 94, 130}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 26, 36, 56, 74, 176, 204}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 16, 36, 56, 90, 94, 116, 120}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {4, 10, 14, 26, 54, 66, 126, 130}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 14, 20, 24, 36, 54, 56, 90}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {6, 10, 20, 24, 66, 74, 90, 116}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 20, 26, 40, 54, 66, 84, 94}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 26, 56, 90, 94, 110, 116, 120}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 6, 14, 20, 24, 66, 110, 130}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {4, 10, 14, 16, 24, 56, 120, 124}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {24, 26, 54, 74, 84, 90, 94, 116, 146}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {6, 16, 20, 74, 84, 90, 94, 110, 156}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {14, 16, 24, 26, 36, 40, 56, 84, 120}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {6, 16, 24, 54, 74, 90, 116, 126, 130}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {26, 56, 66, 84, 94, 134, 150, 176, 206, 210}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 36, 66, 94, 124, 160, 176, 184, 206, 280}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 54, 134, 170, 184, 206, 210, 230, 256}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {16, 26, 40, 94, 116, 120, 126, 210, 224, 236}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 26, 36, 126, 130, 146, 184, 204, 236, 256}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 56, 90, 116, 124, 146, 150, 156, 184, 204}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 6, 94, 110, 120, 146, 176, 180, 204, 270}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {6, 10, 14, 16, 40, 110, 120, 130, 156, 206}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 16, 20, 24, 26, 120, 130, 206, 224, 306}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {16, 24, 84, 110, 130, 156, 180, 256, 260}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {6, 16, 24, 26, 54, 74, 90, 110, 116}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 14, 24, 26, 36, 40, 56, 66, 94}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
