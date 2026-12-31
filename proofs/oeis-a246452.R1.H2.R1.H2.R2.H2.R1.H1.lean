import OMAReductions.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1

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
theorem OMA.solution : OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1.H1 := by
  classical
  intro m lo hi hm hr
  unfold InA at hm
  rcases hr with hr | hr
  · have eq : m = 10 * (m / 10) + 4 := by omega
    generalize m / 10 = k at eq
    subst m
    have ha : 55 ≤ k := by omega
    have hb : k ≤ 109 := by omega
    interval_cases k
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {40, 110, 120, 270}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 120, 130, 150}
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
    · let X : Finset ℕ := {40, 90, 160, 170}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 170, 180, 260}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 110, 180, 210}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 40, 90, 130, 210}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {110, 120, 160, 230, 240}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 120, 130, 170}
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
    · let X : Finset ℕ := {90, 110, 120, 130, 170}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 110, 130, 150, 240}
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
    · let X : Finset ℕ := {150, 160, 210, 230, 270, 280}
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
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {240, 300, 350, 420, 690, 740, 780}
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
    · let X : Finset ℕ := {270, 340, 350, 400, 420, 470}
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
    · let X : Finset ℕ := {40, 90, 230, 420, 440, 780}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
  · have eq : m = 10 * (m / 10) + 6 := by omega
    generalize m / 10 = k at eq
    subst m
    have ha : 55 ≤ k := by omega
    have hb : k ≤ 109 := by omega
    interval_cases k
    · let X : Finset ℕ := {20, 90, 120, 150}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 40, 110, 170}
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
    · let X : Finset ℕ := {170, 230, 240, 250}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 90, 110, 150}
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
    · let X : Finset ℕ := {40, 110, 130, 150, 250}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 120, 160, 230, 260}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 160, 180, 250, 280}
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
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 130, 170, 180, 240, 260}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 110, 130, 180, 250, 270}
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
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {90, 210, 260, 270, 350, 440}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {110, 120, 240, 250, 300, 400}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 120, 130, 230, 250}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 150, 250, 270, 280, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 40, 160, 170, 270, 300, 340}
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
    · let X : Finset ℕ := {90, 130, 210, 340, 350, 400}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 130, 160, 240, 250, 350}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {110, 130, 150, 160, 270, 280}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
