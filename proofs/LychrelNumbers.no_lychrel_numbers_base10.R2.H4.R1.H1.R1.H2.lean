import OMAReductions.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1

-- Credit: @yi908478-oss
-- R2.H4.R1.H1.R1.H2. Use the standard reverse-and-add map of Formal Conjectures.
-- Compare the bounded check for a different band in PR #367140.
-- Among these 45 multiples of 11, two map to excluded values and 8580
-- merges immediately with the smaller multiple 1947. The remaining
-- 42 starts reach a palindrome within 21 steps, including step zero.

open LychrelNumbers

private theorem band : ∀ i : ℕ, i < 45 →
    let n := 11 * (745 + i)
    lychrelStep n ≠ 13783 → lychrelStep n ≠ 17787 → n ≠ 8580 →
    ∃ k, k < 22 ∧ rev10 (lychrelStep^[k] n) = lychrelStep^[k] n := by
  decide +kernel

theorem OMA.solution : OMA.R_LychrelNumbers_no_lychrel_numbers_base10_R2_H4_R1_H1_R1.H2 := by
  intro n hlo hhi hdiv _ _ _ _ ha hb hmin
  have hc : n ≠ 8580 := by
    rintro rfl
    exact (hmin 1947 (by decide) (by decide) (by decide)).2 (by decide +kernel)
  obtain ⟨d, hd⟩ := hdiv
  have he : 11 * (745 + (d - 745)) = n := by omega
  have h := band (d - 745) (by omega)
  rw [he] at h
  obtain ⟨k, _, hk⟩ := h ha hb hc
  exact ⟨k, hk⟩
