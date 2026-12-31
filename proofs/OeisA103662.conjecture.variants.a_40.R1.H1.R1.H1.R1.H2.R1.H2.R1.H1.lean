import OMAReductions.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1_H2_R1

-- Credit: @qwe75983 with OpenAI Codex
-- Source: reductions/OeisA103662.conjecture.variants.a_40.R1.H1.R1.lean (initial_witness)

/-
For every k from 1024 through 1200, a zero occurs among the last
73 decimal digits of 2^(40*k). Positivity excludes leading zeros.
-/

open OMA.R_OeisA103662_conjecture_variants_a_40_R1 (zero_mem_digits_of_div_mod_zero)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
private lemma suffix_witness :
    ∀ t : Fin 177, ∃ i : Fin 73,
      0 < (2 : ℕ) ^ (40 * (1024 + t.val)) / 10 ^ i.val ∧
      ((2 : ℕ) ^ (40 * (1024 + t.val)) / 10 ^ i.val) % 10 = 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_OeisA103662_conjecture_variants_a_40_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro k _ _ hhi hlo _ _ _ _ _
  let t : Fin 177 := ⟨k - 1024, by omega⟩
  have ht : 1024 + t.val = k := Nat.add_sub_of_le hlo
  obtain ⟨i, hpos, hdigit⟩ := suffix_witness t
  rw [ht] at hpos hdigit
  exact zero_mem_digits_of_div_mod_zero hpos hdigit
