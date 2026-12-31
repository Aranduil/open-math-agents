import OMAReductions.R_OeisA219791_conjecture_1_R1_H1_R1
import Mathlib

theorem w {n} (x : ℕ) (h : 1 ≤ x ∧ x ≤ n / 2 ∧ Nat.Prime ((x * (n - x)) ^ 2 + 1)) :
    0 < OeisA219791.a n :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h.1, h.2.1⟩, h.2.2⟩⟩

set_option maxRecDepth 200000 in
theorem OMA.solution : OMA.R_OeisA219791_conjecture_1_R1_H1_R1.H1 := by
  intro n _ _ _ _ _ _
  interval_cases n <;> first | omega | (apply w 1; norm_num; done) | (apply w 2; norm_num; done) | (apply w 4; norm_num; done) | (apply w 6; norm_num; done) | (apply w 7; norm_num; done) | (apply w 8; norm_num; done) | (apply w 10; norm_num; done) | (apply w 11; norm_num; done) | (apply w 14; norm_num; done) | (apply w 20; norm_num; done) | (apply w 22; norm_num; done) | (apply w 25; norm_num; done) | (apply w 30; norm_num; done) | (apply w 36; norm_num; done) | (apply w 39; norm_num; done) | (apply w 40; norm_num; done) | (apply w 50; norm_num; done) | (apply w 70; norm_num; done) | (apply w 100; norm_num; done)
