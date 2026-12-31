import OMAReductions.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1
-- Credit: @thatoneguy006
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1135.erdos_1135.R1.H1.R1.H3.R1.H1.R1.H2.R1.H2.R1.lean
-- The modulus exceeds the upper endpoint, so we can filter the list directly.
private def residues : List ℕ :=
  [65759, 65983, 66203, 66207, 66239, 66463, 66495, 67007, 67227, 67279, 67487, 67495, 67743, 67751, 67999, 68047, 68251, 68287, 68543, 68767, 68799, 69055, 69275, 69311, 69327, 69535, 82079, 82087, 82143, 82587, 82623, 82879, 83103, 83359, 83391, 83407, 83611, 83615, 83663, 84127, 84135, 84383, 84415, 84927, 85151, 85183, 85199, 85407, 85439, 85659, 85671, 85695, 85711, 85919, 85927, 85951, 98463, 98527, 98971, 98975, 99007, 99231, 99263, 99487, 99743, 99775, 99995, 99999, 100047, 100255, 100263, 100511, 101311, 101535, 101543, 101567, 101583, 101791, 101823, 101839, 102043, 102303, 114855, 114911, 115135, 115355, 115359, 115391, 115615, 115647, 115871, 116127, 116159, 116431, 116895, 116903, 117151, 117183, 117403, 117439, 117671, 117695, 117919, 118175, 118207, 118427, 118431, 118463, 118479, 118687, 131231, 131239, 131295, 131519, 131739, 131743, 131775, 131999]

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
private theorem checked :
    residues.filter (fun x => decide (x ≤ 602)) = [] := by
  decide +kernel

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hi _ h
  rw [Nat.mod_eq_of_lt (by omega : n < 262144)] at h
  have hmem : n ∈ residues.filter (fun x => decide (x ≤ 602)) :=
    List.mem_filter.mpr ⟨h, decide_eq_true hi⟩
  rw [checked] at hmem
  exact False.elim (List.not_mem_nil hmem)
