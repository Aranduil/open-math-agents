import OMAReductions.R_oeis_a246452_R1_H2_R1_H2_R2_H1_R1

-- Credit: @vavo

open OMA.S_oeis_a246452 Finset

private lemma passes (z D : ℕ) (h : (z^2+1).Prime) :
    ∀ q : ℕ, q.Prime → (q + q ≤ z ∨ q + D < z) → ¬ q ∣ z^2 + 1 := by
  intro q hp hb hd
  have hq := hp.two_le
  have hz : z ≤ z^2 + 1 := by nlinarith
  rcases (Nat.dvd_prime h).mp hd with h | h <;> omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
theorem OMA.solution : OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H1_R1.H1 := by
  classical
  intro m lo hi hm hr
  unfold InA at hm
  · have eq : m = 10 * (m / 10) + 0 := by omega
    generalize m / 10 = k at eq
    subst m
    have ha : 56 ≤ k := by omega
    have hb : k ≤ 110 := by omega
    interval_cases k
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {14, 26, 74, 126}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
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
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {6, 26, 36, 110, 124}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {4, 10, 16, 36, 54}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {4, 10, 14, 20, 26}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {24, 26, 36, 40, 54}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 36, 54, 116, 156}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 56, 74, 116}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {16, 20, 40, 66, 84}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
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
    · let X : Finset ℕ := {110, 120, 146, 156, 160, 170}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {26, 74, 110, 126, 130, 150}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 20, 84, 94, 126, 130}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 14, 56, 94, 156, 160}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 24, 40, 66, 146}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {4, 14, 20, 40, 90, 124}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 14, 24, 40, 54, 134}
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
    · let X : Finset ℕ := {6, 24, 74, 90, 120, 146, 150}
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
    · let X : Finset ℕ := {6, 24, 56, 74, 94, 110}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {4, 10, 16, 66, 84, 110}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 14, 20, 26, 94, 120}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
