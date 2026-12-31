import OMAReductions.R_oeis_a324250_R1_H1_R1_H2_R1

def markoffList := [(1, 1, 1), (1, 1, 2), (1, 2, 5), (1, 5, 13), (1, 13, 34),
  (1, 34, 89), (1, 89, 233), (2, 5, 29), (2, 29, 169), (5, 13, 194), (5, 29, 433)]

/-- The list is closed under both Vieta jumps that keep the largest entry at most 600. -/
lemma markoff_step : ∀ t ∈ markoffList,
    (3 * t.2.1 * t.2.2 - t.1 ≤ 600 → (t.2.1, t.2.2, 3 * t.2.1 * t.2.2 - t.1) ∈ markoffList) ∧
    (3 * t.1 * t.2.2 - t.2.1 ≤ 600 → (t.1, t.2.2, 3 * t.1 * t.2.2 - t.2.1) ∈ markoffList) := by
  decide

/-- Every ordered Markoff triple with largest entry at most 600 is in the list (Vieta descent). -/
lemma markoff_classify {c a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c) (hc : c ≤ 600)
    (heq : a ^ 2 + b ^ 2 + c ^ 2 = 3 * a * b * c) : (a, b, c) ∈ markoffList := by
  rcases hbc.eq_or_lt with rfl | hblt
  · obtain rfl := OMA.R_oeis_a324250_R1.two_eq a ha b (by omega) (by linarith)
    obtain rfl : a = 1 := by omega
    decide
  · obtain ⟨z, hz⟩ := Nat.exists_eq_add_of_le (show c ≤ 3 * a * b by nlinarith)
    have hcz : c * z = a ^ 2 + b ^ 2 := by nlinarith
    have hzle : z ≤ b := by nlinarith
    have hzeq : a ^ 2 + b ^ 2 + z ^ 2 = 3 * a * b * z := by rw [hz, ← hcz]; ring
    have hc' : 3 * a * b - z = c := by omega
    rcases le_total z a with h | h
    · exact hc' ▸ (markoff_step _ (markoff_classify (by nlinarith) h hab (by omega) (by linarith))).1 (by dsimp; omega)
    · exact hc' ▸ (markoff_step _ (markoff_classify ha h hzle (by omega) (by linarith))).2 (by dsimp; omega)
termination_by c

theorem OMA.solution : OMA.R_oeis_a324250_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi _ _ heven p _ ⟨hp1, hp12, hp2m, hF⟩ _
  unfold OMA.S_oeis_a324250.F at hF
  exact absurd hlo ((by decide : ∀ t ∈ markoffList, Even t.2.2 → ¬ 300 < t.2.2) _
    (markoff_classify hp1 hp12.le hp2m.le hhi (by zify; linarith)) heven)
