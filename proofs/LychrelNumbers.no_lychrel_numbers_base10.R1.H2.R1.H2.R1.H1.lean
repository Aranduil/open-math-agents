import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1

-- Step LychrelNumbers.no_lychrel_numbers_base10.R1.H2.R1.H2.R1.H1: every n in (196, 496] outside the
-- 887 merge reaches a palindrome within 23 Lychrel steps, checked by the kernel in three chunks of 100.

open LychrelNumbers

private theorem aux0 : ∀ i, i < 100 → (i + 197 ≠ 887 → lychrelStep (i + 197) ≠ 887 →
    ∃ k, k < 24 ∧ rev10 (lychrelStep^[k] (i + 197)) = lychrelStep^[k] (i + 197)) := by
  decide +kernel

private theorem aux1 : ∀ i, i < 100 → (i + 297 ≠ 887 → lychrelStep (i + 297) ≠ 887 →
    ∃ k, k < 24 ∧ rev10 (lychrelStep^[k] (i + 297)) = lychrelStep^[k] (i + 297)) := by
  decide +kernel

private theorem aux2 : ∀ i, i < 100 → (i + 397 ≠ 887 → lychrelStep (i + 397) ≠ 887 →
    ∃ k, k < 24 ∧ rev10 (lychrelStep^[k] (i + 397)) = lychrelStep^[k] (i + 397)) := by
  decide +kernel

theorem OMA.solution : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R1_H2_R1_H2_R1.H1 := by
  intro n h1 h2 h3 h4
  by_cases c0 : n ≤ 296
  · have e : n - 197 + 197 = n := by omega
    have := aux0 (n - 197) (by omega)
    rw [e] at this
    obtain ⟨k, -, hk⟩ := this h3 h4
    exact ⟨k, hk⟩
  by_cases c1 : n ≤ 396
  · have e : n - 297 + 297 = n := by omega
    have := aux1 (n - 297) (by omega)
    rw [e] at this
    obtain ⟨k, -, hk⟩ := this h3 h4
    exact ⟨k, hk⟩
  have e : n - 397 + 397 = n := by omega
  have := aux2 (n - 397) (by omega)
  rw [e] at this
  obtain ⟨k, -, hk⟩ := this h3 h4
  exact ⟨k, hk⟩
