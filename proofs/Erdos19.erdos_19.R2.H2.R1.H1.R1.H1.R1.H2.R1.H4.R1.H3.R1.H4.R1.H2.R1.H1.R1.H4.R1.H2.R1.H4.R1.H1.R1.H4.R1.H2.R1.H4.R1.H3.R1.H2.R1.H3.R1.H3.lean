import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1

/-! Finite cells Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H2.R1.H3.R1.H3: one kernel call for each cell. -/

open private B13Diff.cm01_diff from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

private lemma cell0 : B13Diff.cm01_diff 2 1 1 2 = false := by decide +kernel
private lemma cell1 : B13Diff.cm01_diff 2 4 0 2 = false := by decide +kernel
private lemma cell2 : B13Diff.cm01_diff 2 4 1 1 = false := by decide +kernel
private lemma cell3 : B13Diff.cm01_diff 2 4 2 1 = false := by decide +kernel
private lemma cell4 : B13Diff.cm01_diff 2 5 1 2 = false := by decide +kernel
private lemma cell5 : B13Diff.cm01_diff 2 16 0 1 = false := by decide +kernel
private lemma cell6 : B13Diff.cm01_diff 2 16 2 0 = false := by decide +kernel
private lemma cell7 : B13Diff.cm01_diff 2 20 0 2 = false := by decide +kernel
private lemma cell8 : B13Diff.cm01_diff 4 8 2 0 = false := by decide +kernel
private lemma cell9 : B13Diff.cm01_diff 4 8 2 2 = false := by decide +kernel
private lemma cell10 : B13Diff.cm01_diff 4 16 1 0 = false := by decide +kernel
private lemma cell11 : B13Diff.cm01_diff 4 16 2 0 = false := by decide +kernel
private lemma cell12 : B13Diff.cm01_diff 4 17 1 2 = false := by decide +kernel
private lemma cell13 : B13Diff.cm01_diff 4 20 2 0 = false := by decide +kernel
private lemma cell14 : B13Diff.cm01_diff 4 21 1 1 = false := by decide +kernel
private lemma cell15 : B13Diff.cm01_diff 4 24 1 0 = false := by decide +kernel
private lemma cell16 : B13Diff.cm01_diff 4 25 0 1 = false := by decide +kernel
private lemma cell17 : B13Diff.cm01_diff 4 25 2 0 = false := by decide +kernel
private lemma cell18 : B13Diff.cm01_diff 4 25 2 2 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H2_R1_H3_R1.H3 :=
  List.forall_mem_cons.mpr ⟨cell0,
  List.forall_mem_cons.mpr ⟨cell1,
  List.forall_mem_cons.mpr ⟨cell2,
  List.forall_mem_cons.mpr ⟨cell3,
  List.forall_mem_cons.mpr ⟨cell4,
  List.forall_mem_cons.mpr ⟨cell5,
  List.forall_mem_cons.mpr ⟨cell6,
  List.forall_mem_cons.mpr ⟨cell7,
  List.forall_mem_cons.mpr ⟨cell8,
  List.forall_mem_cons.mpr ⟨cell9,
  List.forall_mem_cons.mpr ⟨cell10,
  List.forall_mem_cons.mpr ⟨cell11,
  List.forall_mem_cons.mpr ⟨cell12,
  List.forall_mem_cons.mpr ⟨cell13,
  List.forall_mem_cons.mpr ⟨cell14,
  List.forall_mem_cons.mpr ⟨cell15,
  List.forall_mem_cons.mpr ⟨cell16,
  List.forall_mem_cons.mpr ⟨cell17,
  List.forall_mem_cons.mpr ⟨cell18,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
