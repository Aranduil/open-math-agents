import OMAStatements.S_mo_278070

open OMA.S_mo_278070

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_278070.main) := by
  classical
  intro H
  let φ : Set ℕ → ENNReal := fun S => if S.Nonempty then 1 else 0
  have hm (S T : Set ℕ) (h : S ⊆ T) : φ S ≤ φ T := by
    by_cases hs : S.Nonempty
    · have ht : T.Nonempty := hs.mono h
      simp [φ, hs, ht]
    · simp [φ, hs]
  have hu (S T : Set ℕ) : φ (S ∪ T) ≤ φ S + φ T := by
    by_cases hs : S.Nonempty <;> by_cases ht : T.Nonempty <;>
      simp [φ, Set.union_nonempty, hs, ht]
  have hc (S : Set ℕ) : φ S = ⨆ n : ℕ, φ (S ∩ Set.Iic n) := by
    apply le_antisymm
    · by_cases hs : S.Nonempty
      · obtain ⟨x, hx⟩ := hs
        have hh : (S ∩ Set.Iic x).Nonempty := ⟨x, hx, Set.mem_Iic.mpr le_rfl⟩
        calc
          φ S = φ (S ∩ Set.Iic x) := by simp [φ, hh, show S.Nonempty from ⟨x, hx⟩]
          _ ≤ ⨆ n : ℕ, φ (S ∩ Set.Iic n) := le_iSup (fun n : ℕ => φ (S ∩ Set.Iic n)) x
      · simp [φ, hs]
    · exact iSup_le fun n => hm _ _ Set.inter_subset_left
  have ha : ∀ n : ℕ, ((Set.univ : Set ℕ) \ Set.Iic n).Nonempty := by
    intro n
    exact ⟨n + 1, trivial, by simp⟩
  have ht : tailNorm φ Set.univ = 1 := by
    simp [tailNorm, φ, ha]
  have hU : φ Set.univ = 1 := by simp [φ]
  obtain ⟨B, _, hp, hl⟩ := H φ (by simp [φ]) hm hu hc Set.univ
    (by rw [ht]; exact zero_lt_one) (by rw [ht, hU]) (by rw [hU]; exact ENNReal.one_lt_top)
  by_cases h : ∀ n : ℕ, (B \ Set.Iic n).Nonempty
  · have he : tailNorm φ B = 1 := by simp [tailNorm, φ, h]
    rw [he, ht] at hl
    exact (lt_irrefl _ hl)
  · push_neg at h
    obtain ⟨n, hn⟩ := h
    have hh : tailNorm φ B ≤ φ (B \ Set.Iic n) := iInf_le _ n
    have hz : φ (B \ Set.Iic n) = 0 := by simp [φ, hn]
    rw [hz] at hh
    exact (not_lt_of_ge hh) hp
