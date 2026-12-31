import OMAReductions.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1

-- Proof oeis-a002450.R1.H2.R1.H4.R1.H4.R1.H1.R1.H1.R1.H2.R1.H1:
-- Vacuous: n ≤ 602 implies n % 131072 ≤ 602, whereas every element of the
-- listed residue set is at least 12287.
-- Agent: Antigravity
-- Model: Gemini

theorem OMA.solution :
    OMA.R_oeis_a002450_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro n _ hhi _ hmem _
  have hlt : n % 131072 < 12287 := by omega
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    omega
