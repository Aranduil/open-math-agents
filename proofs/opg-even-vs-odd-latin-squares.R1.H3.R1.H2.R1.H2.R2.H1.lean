import OMAReductions.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2
import Mathlib

-- Credit: @benfavre
-- Source: https://lefttosolve.com/r/175640

-- Before the condition on the odd part of m+1, there are five possibilities.
set_option maxRecDepth 4096 in
private lemma candidates : ∀ m ∈ List.range 601, 300 < m → m % 2 = 1 →
    ¬ m.Prime → ¬ (m+2).Prime → (IsPrimePow m ∨ IsPrimePow (m+2)) →
    m = 343 ∨ m = 361 ∨ m = 341 ∨ m = 527 ∨ m = 529 := by
  decide +kernel

theorem OMA.solution : OMA.R_opg_even_vs_odd_latin_squares_R1_H3_R1_H2_R1_H2_R2.H1 := by
  intro m lo hi he hp hq hnf hpow
  have ev := Nat.even_iff.mp he
  rcases candidates m (List.mem_range.mpr (by omega)) lo (by omega) hp hq hpow with rfl | rfl | h
  · exact (hnf ⟨3, 43, by decide⟩).elim
  · exact (hnf ⟨1, 181, by norm_num, by norm_num, by decide, by norm_num⟩).elim
  · exact h
