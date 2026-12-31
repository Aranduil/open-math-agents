import OMAReductions.R_arxiv_1906_02538_R1_H4_R1_H1_R1

theorem OMA.solution : OMA.R_arxiv_1906_02538_R1_H4_R1_H1_R1.H2 := by
  intro p l a b c hp _ hmem _
  have hle : ∀ t ∈ OMA.S_arxiv_1906_02538.table, t.1 ≤ 101 := by decide
  have h101 := hle _ hmem
  omega
