import OMAReductions.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1_H1_R1

-- Credit: @s618392
-- Vacuous: 10 ^ 60 < n ≤ 300 is impossible.

theorem OMA.solution : OMA.R_arxiv_2511_19744_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro n h1 h2 h3
  exfalso
  have h : (300 : ℕ) < 10 ^ 60 := by norm_num
  omega
