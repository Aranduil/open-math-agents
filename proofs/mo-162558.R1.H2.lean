import OMAReductions.R_mo_162558_R1

theorem OMA.solution : OMA.R_mo_162558_R1.H2 := by
  intro N b
  let S : Set (ℕ × ℕ × ℕ) :=
    (Finset.range (N + 1) ×ˢ (Finset.range (N + 1) ×ˢ Finset.range (N + 1)) : Finset _)
  have hS : S.Finite := Finset.finite_toSet _
  refine hS.subset ?_
  rintro ⟨p, q₁, q₂⟩ ⟨hp, hq₁, hq₂, heq, _hb⟩
  have hp_lt : p < N + 1 := by omega
  have hq₂_pos : 1 ≤ q₂ := by
    rcases hq₂ with h | rfl
    · exact h.one_le
    · norm_num
  have hq₁_pos : 1 ≤ q₁ := hq₁.one_le
  have hq₁_le : q₁ ≤ q₁ * q₂ := Nat.le_mul_of_pos_right q₁ hq₂_pos
  have hq₂_le : q₂ ≤ q₁ * q₂ := Nat.le_mul_of_pos_left q₂ hq₁_pos
  have hq₁_lt : q₁ < N + 1 := by omega
  have hq₂_lt : q₂ < N + 1 := by omega
  simp [S, hp_lt, hq₁_lt, hq₂_lt]
