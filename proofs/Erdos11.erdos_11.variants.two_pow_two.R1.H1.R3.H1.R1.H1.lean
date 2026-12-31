import OMAReductions.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1

set_option maxHeartbeats 0 in
private theorem tbl : ∀ n : Fin 301, n.val % 8 = 1 → 1 < n.val →
    ∃ e : Fin 9, 2 ^ e.val < n.val ∧ Squarefree (n.val - 2 ^ e.val) := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos11_erdos_11_variants_two_pow_two_R1_H1_R3_H1_R1.H1 := by
  intro n h1 h2 h3 _
  obtain ⟨e, he, hs⟩ := tbl ⟨n, by omega⟩ h2 h3
  have he2 : 2 ^ e.val < n := he
  exact ⟨n - 2 ^ e.val, e.val, hs, by omega⟩
