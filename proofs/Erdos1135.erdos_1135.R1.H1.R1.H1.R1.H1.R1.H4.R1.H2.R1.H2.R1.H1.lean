import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1

/-!
Parity contradiction: `n % 2 = 0` contradicts `n % 262144` belonging to a list of odd residues.
-/

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro n h2 _ _ hm
  have hodd : ∀ r ∈ ([213275, 213311, 213319, 213551, 213787, 213823, 214043, 214047, 214299, 214575, 214811, 214855, 215103, 215111, 215835, 215871, 215879, 216091, 216095, 216347, 216367, 216383, 216391, 216603, 216607, 216623, 216859] : List ℕ), r % 2 = 1 := by
    decide
  have h1 := hodd (n % 262144) hm
  omega
