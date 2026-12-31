import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1

/-! Finite cells Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H4.R1.H2.R1.H4.R1.H3.R1.H3.R1.H4: one kernel call for each cell. -/

open private B13Diff.cm01_diff from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1

private lemma cell0 : B13Diff.cm01_diff 0 0 1 2 = false := by decide +kernel
private lemma cell1 : B13Diff.cm01_diff 0 0 2 0 = false := by decide +kernel
private lemma cell2 : B13Diff.cm01_diff 0 1 0 1 = false := by decide +kernel
private lemma cell3 : B13Diff.cm01_diff 0 4 0 0 = false := by decide +kernel
private lemma cell4 : B13Diff.cm01_diff 0 4 0 1 = false := by decide +kernel
private lemma cell5 : B13Diff.cm01_diff 0 4 0 2 = false := by decide +kernel
private lemma cell6 : B13Diff.cm01_diff 0 4 2 2 = false := by decide +kernel
private lemma cell7 : B13Diff.cm01_diff 0 5 2 0 = false := by decide +kernel
private lemma cell8 : B13Diff.cm01_diff 0 5 2 1 = false := by decide +kernel
private lemma cell9 : B13Diff.cm01_diff 0 5 2 2 = false := by decide +kernel
private lemma cell10 : B13Diff.cm01_diff 0 16 0 0 = false := by decide +kernel
private lemma cell11 : B13Diff.cm01_diff 0 16 0 2 = false := by decide +kernel
private lemma cell12 : B13Diff.cm01_diff 0 16 2 1 = false := by decide +kernel
private lemma cell13 : B13Diff.cm01_diff 0 17 2 0 = false := by decide +kernel
private lemma cell14 : B13Diff.cm01_diff 0 17 2 1 = false := by decide +kernel
private lemma cell15 : B13Diff.cm01_diff 0 20 0 0 = false := by decide +kernel
private lemma cell16 : B13Diff.cm01_diff 0 20 1 1 = false := by decide +kernel
private lemma cell17 : B13Diff.cm01_diff 0 20 1 2 = false := by decide +kernel
private lemma cell18 : B13Diff.cm01_diff 0 21 2 0 = false := by decide +kernel
private lemma cell19 : B13Diff.cm01_diff 6 5 1 0 = false := by decide +kernel
private lemma cell20 : B13Diff.cm01_diff 6 9 0 1 = false := by decide +kernel
private lemma cell21 : B13Diff.cm01_diff 6 9 1 1 = false := by decide +kernel
private lemma cell22 : B13Diff.cm01_diff 6 17 0 0 = false := by decide +kernel
private lemma cell23 : B13Diff.cm01_diff 6 17 0 2 = false := by decide +kernel
private lemma cell24 : B13Diff.cm01_diff 6 17 1 2 = false := by decide +kernel
private lemma cell25 : B13Diff.cm01_diff 6 20 1 1 = false := by decide +kernel
private lemma cell26 : B13Diff.cm01_diff 6 20 2 1 = false := by decide +kernel
private lemma cell27 : B13Diff.cm01_diff 6 21 0 0 = false := by decide +kernel
private lemma cell28 : B13Diff.cm01_diff 6 21 1 0 = false := by decide +kernel
private lemma cell29 : B13Diff.cm01_diff 6 24 1 0 = false := by decide +kernel
private lemma cell30 : B13Diff.cm01_diff 6 24 2 2 = false := by decide +kernel
private lemma cell31 : B13Diff.cm01_diff 6 25 0 0 = false := by decide +kernel
private lemma cell32 : B13Diff.cm01_diff 6 25 0 2 = false := by decide +kernel
private lemma cell33 : B13Diff.cm01_diff 6 25 1 0 = false := by decide +kernel
private lemma cell34 : B13Diff.cm01_diff 6 25 2 1 = false := by decide +kernel
private lemma cell35 : B13Diff.cm01_diff 16 5 2 1 = false := by decide +kernel
private lemma cell36 : B13Diff.cm01_diff 16 16 1 0 = false := by decide +kernel
private lemma cell37 : B13Diff.cm01_diff 16 16 2 1 = false := by decide +kernel
private lemma cell38 : B13Diff.cm01_diff 16 17 0 2 = false := by decide +kernel
private lemma cell39 : B13Diff.cm01_diff 16 17 2 0 = false := by decide +kernel
private lemma cell40 : B13Diff.cm01_diff 16 20 0 1 = false := by decide +kernel
private lemma cell41 : B13Diff.cm01_diff 16 20 1 2 = false := by decide +kernel
private lemma cell42 : B13Diff.cm01_diff 16 21 0 0 = false := by decide +kernel
private lemma cell43 : B13Diff.cm01_diff 16 21 1 1 = false := by decide +kernel
private lemma cell44 : B13Diff.cm01_diff 16 21 2 2 = false := by decide +kernel
private lemma cell45 : B13Diff.cm01_diff 18 17 1 0 = false := by decide +kernel
private lemma cell46 : B13Diff.cm01_diff 18 17 2 1 = false := by decide +kernel
private lemma cell47 : B13Diff.cm01_diff 18 20 0 2 = false := by decide +kernel
private lemma cell48 : B13Diff.cm01_diff 18 20 2 0 = false := by decide +kernel
private lemma cell49 : B13Diff.cm01_diff 18 21 0 1 = false := by decide +kernel
private lemma cell50 : B13Diff.cm01_diff 18 21 1 2 = false := by decide +kernel
private lemma cell51 : B13Diff.cm01_diff 20 24 0 0 = false := by decide +kernel
private lemma cell52 : B13Diff.cm01_diff 20 24 0 1 = false := by decide +kernel
private lemma cell53 : B13Diff.cm01_diff 20 24 1 2 = false := by decide +kernel
private lemma cell54 : B13Diff.cm01_diff 20 25 0 0 = false := by decide +kernel
private lemma cell55 : B13Diff.cm01_diff 20 25 1 1 = false := by decide +kernel
private lemma cell56 : B13Diff.cm01_diff 20 25 2 2 = false := by decide +kernel
private lemma cell57 : B13Diff.cm01_diff 22 25 1 0 = false := by decide +kernel
private lemma cell58 : B13Diff.cm01_diff 22 25 2 1 = false := by decide +kernel

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H3_R1.H4 :=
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
  List.forall_mem_cons.mpr ⟨cell19,
  List.forall_mem_cons.mpr ⟨cell20,
  List.forall_mem_cons.mpr ⟨cell21,
  List.forall_mem_cons.mpr ⟨cell22,
  List.forall_mem_cons.mpr ⟨cell23,
  List.forall_mem_cons.mpr ⟨cell24,
  List.forall_mem_cons.mpr ⟨cell25,
  List.forall_mem_cons.mpr ⟨cell26,
  List.forall_mem_cons.mpr ⟨cell27,
  List.forall_mem_cons.mpr ⟨cell28,
  List.forall_mem_cons.mpr ⟨cell29,
  List.forall_mem_cons.mpr ⟨cell30,
  List.forall_mem_cons.mpr ⟨cell31,
  List.forall_mem_cons.mpr ⟨cell32,
  List.forall_mem_cons.mpr ⟨cell33,
  List.forall_mem_cons.mpr ⟨cell34,
  List.forall_mem_cons.mpr ⟨cell35,
  List.forall_mem_cons.mpr ⟨cell36,
  List.forall_mem_cons.mpr ⟨cell37,
  List.forall_mem_cons.mpr ⟨cell38,
  List.forall_mem_cons.mpr ⟨cell39,
  List.forall_mem_cons.mpr ⟨cell40,
  List.forall_mem_cons.mpr ⟨cell41,
  List.forall_mem_cons.mpr ⟨cell42,
  List.forall_mem_cons.mpr ⟨cell43,
  List.forall_mem_cons.mpr ⟨cell44,
  List.forall_mem_cons.mpr ⟨cell45,
  List.forall_mem_cons.mpr ⟨cell46,
  List.forall_mem_cons.mpr ⟨cell47,
  List.forall_mem_cons.mpr ⟨cell48,
  List.forall_mem_cons.mpr ⟨cell49,
  List.forall_mem_cons.mpr ⟨cell50,
  List.forall_mem_cons.mpr ⟨cell51,
  List.forall_mem_cons.mpr ⟨cell52,
  List.forall_mem_cons.mpr ⟨cell53,
  List.forall_mem_cons.mpr ⟨cell54,
  List.forall_mem_cons.mpr ⟨cell55,
  List.forall_mem_cons.mpr ⟨cell56,
  List.forall_mem_cons.mpr ⟨cell57,
  List.forall_mem_cons.mpr ⟨cell58,
  List.forall_mem_nil _⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
