import OMAReductions.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1_H2_R1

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
theorem OMA.solution : OMA.R_oeis_a246452_R1_H2_R1_H2_R2_H2_R1_H2_R1.H1 := by
  classical
  intro m lo hi hm hr
  unfold InA at hm
  rcases hr with hr | hr
  · have eq : m = 10 * (m / 10) + 4 := by omega
    generalize m / 10 = k at eq
    subst m
    have ha : 110 ≤ k := by omega
    have hb : k ≤ 219 := by omega
    interval_cases k
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 260, 340, 420, 470, 490}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 90, 280, 430, 440, 470}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 170, 470, 700, 860, 890}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 90, 130, 180, 400}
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
    · let X : Finset ℕ := {120, 150, 240, 570, 700, 780, 860}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {90, 130, 150, 180, 270, 490, 570}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 110, 120, 150, 170, 240, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 40, 130, 170, 260, 680, 930}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 150, 180, 230, 270, 680, 690}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {40, 110, 170, 180, 210, 230, 260}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 130, 230, 250, 280, 700, 740}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 40, 120, 150, 210, 250, 270}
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
    · let X : Finset ℕ := {40, 110, 120, 160, 250, 260, 340, 430}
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
    · let X : Finset ℕ := {120, 170, 180, 250, 350, 400, 440, 490}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 110, 130, 150, 180, 210, 230, 260}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 90, 130, 150, 170, 210, 230, 250}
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
    · let X : Finset ℕ := {40, 130, 170, 210, 240, 250, 270, 420}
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
    · let X : Finset ℕ := {90, 110, 120, 180, 240, 260, 300, 340, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 150, 210, 250, 270, 350, 400, 470, 780}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 90, 130, 150, 160, 260, 280, 300}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 160, 170, 230, 270, 340, 350, 420}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 110, 150, 170, 180, 240, 280, 300}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 40, 120, 160, 180, 250, 440, 680}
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
    · let X : Finset ℕ := {90, 110, 120, 130, 160, 210, 250, 270, 280}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 110, 120, 130, 170, 260, 280, 350, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 110, 120, 130, 150, 180, 230, 270}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {40, 150, 160, 170, 180, 210, 260, 300, 430, 470}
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
    · let X : Finset ℕ := {90, 110, 210, 230, 240, 270, 490, 570, 700, 740}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 110, 120, 210, 230, 240, 250, 280, 400, 570}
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
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {170, 180, 280, 300, 350, 400, 440, 470, 570, 690}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 90, 150, 180, 300, 470, 680, 700, 920, 1210}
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
    · let X : Finset ℕ := {150, 210, 240, 250, 260, 350, 420, 470, 680, 740, 760}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 90, 160, 170, 230, 260, 270, 280, 400}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 90, 170, 180, 240, 270, 280, 400, 420}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 40, 110, 180, 250, 280, 300, 400}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 110, 120, 260, 300, 400, 420, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 40, 120, 130, 210, 270, 300, 420}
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
    · let X : Finset ℕ := {90, 120, 180, 260, 270, 470, 490, 760, 780}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 90, 110, 120, 210, 280, 350, 400, 490}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
  · have eq : m = 10 * (m / 10) + 6 := by omega
    generalize m / 10 = k at eq
    subst m
    have ha : 110 ≤ k := by omega
    have hb : k ≤ 219 := by omega
    interval_cases k
    · let X : Finset ℕ := {10, 40, 120, 160, 170, 280}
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
    · let X : Finset ℕ := {40, 110, 160, 180, 210, 240}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 90, 120, 170, 210, 250}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 110, 210, 230, 240, 270}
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
    · let X : Finset ℕ := {90, 150, 180, 210, 260, 280, 300}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 130, 170, 180, 210, 240, 340}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {130, 150, 160, 210, 240, 270, 340}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 160, 170, 210, 250, 280}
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
    · let X : Finset ℕ := {90, 120, 210, 260, 270, 300, 400}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 130, 230, 270, 280, 340, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {40, 90, 130, 160, 230, 250, 260, 300}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 110, 170, 240, 260, 270, 350}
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
    · let X : Finset ℕ := {40, 90, 150, 180, 210, 280, 300, 350}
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
    · let X : Finset ℕ := {90, 130, 170, 180, 230, 240, 270, 300}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 150, 180, 240, 250, 280, 400, 490}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 110, 150, 160, 250, 260, 420}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 120, 160, 170, 210, 260, 270}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 40, 130, 170, 180, 210, 270}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {40, 160, 210, 240, 250, 300, 340, 440, 470}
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
    · let X : Finset ℕ := {90, 110, 120, 130, 260, 270, 300, 400, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 110, 120, 130, 230, 270, 280, 440, 700}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {40, 130, 150, 160, 170, 260, 300, 340, 350}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 120, 150, 160, 170, 180, 280, 420, 430}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 40, 170, 180, 210, 300, 340, 350, 440}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 90, 150, 180, 210, 350, 400, 490, 700}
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
    · let X : Finset ℕ := {130, 230, 240, 250, 260, 270, 400, 440, 570, 750}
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
    · let X : Finset ℕ := {110, 120, 160, 260, 300, 420, 470, 570, 700, 780}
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
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {90, 150, 210, 230, 250, 280, 350, 400, 420, 690}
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
    · let X : Finset ℕ := {40, 130, 240, 250, 270, 420, 430, 440, 690, 700, 760}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {20, 150, 210, 260, 270, 340, 350, 440, 470, 570, 750}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {90, 180, 240, 300, 340, 440, 470, 490, 680}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · exact absurd hm (by norm_num)
    · exact absurd hm (by norm_num)
    · let X : Finset ℕ := {120, 210, 270, 350, 400, 470, 680, 780, 910}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 40, 90, 130, 280, 340, 420, 680, 690}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 230, 340, 350, 420, 430, 490, 690}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 90, 110, 150, 240, 300, 350, 400}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 40, 120, 160, 250, 440, 570, 750}
      refine lt_of_lt_of_le (b := X.card) (by decide) (Finset.card_le_card ?_)
      intro x hx
      simp only [X, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      all_goals
        apply mem_filter.mpr
        exact ⟨by decide, by decide, passes _ _ (by norm_num), passes _ _ (by norm_num)⟩
    · let X : Finset ℕ := {10, 20, 40, 110, 130, 170, 260, 400, 420}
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
