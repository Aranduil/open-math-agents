import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1
/-! Proof of H3.R1.H2: canonical triple cover check. -/
open private TriplesOk checkM0Triples
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1

namespace Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H2_Proof
open A0E0Decide

private theorem mt_0 : checkM0Triples 0 = true := by decide +kernel
private theorem mt_1 : checkM0Triples 1 = true := by decide +kernel
private theorem mt_2 : checkM0Triples 2 = true := by decide +kernel
private theorem mt_3 : checkM0Triples 3 = true := by decide +kernel
private theorem mt_4 : checkM0Triples 4 = true := by decide +kernel
private theorem mt_5 : checkM0Triples 5 = true := by decide +kernel
private theorem mt_6 : checkM0Triples 6 = true := by decide +kernel
private theorem mt_7 : checkM0Triples 7 = true := by decide +kernel
private theorem mt_8 : checkM0Triples 8 = true := by decide +kernel
private theorem mt_9 : checkM0Triples 9 = true := by decide +kernel
private theorem mt_10 : checkM0Triples 10 = true := by decide +kernel
private theorem mt_11 : checkM0Triples 11 = true := by decide +kernel
private theorem mt_12 : checkM0Triples 12 = true := by decide +kernel
private theorem mt_13 : checkM0Triples 13 = true := by decide +kernel
private theorem mt_14 : checkM0Triples 14 = true := by decide +kernel
private theorem mt_15 : checkM0Triples 15 = true := by decide +kernel
private theorem mt_16 : checkM0Triples 16 = true := by decide +kernel
private theorem mt_17 : checkM0Triples 17 = true := by decide +kernel
private theorem mt_18 : checkM0Triples 18 = true := by decide +kernel
private theorem mt_19 : checkM0Triples 19 = true := by decide +kernel
private theorem mt_20 : checkM0Triples 20 = true := by decide +kernel
private theorem mt_21 : checkM0Triples 21 = true := by decide +kernel
private theorem mt_22 : checkM0Triples 22 = true := by decide +kernel
private theorem mt_23 : checkM0Triples 23 = true := by decide +kernel
private theorem mt_24 : checkM0Triples 24 = true := by decide +kernel
private theorem mt_25 : checkM0Triples 25 = true := by decide +kernel
private theorem mt_26 : checkM0Triples 26 = true := by decide +kernel
private theorem mt_27 : checkM0Triples 27 = true := by decide +kernel
private theorem mt_28 : checkM0Triples 28 = true := by decide +kernel
private theorem mt_29 : checkM0Triples 29 = true := by decide +kernel
private theorem mt_30 : checkM0Triples 30 = true := by decide +kernel
private theorem mt_31 : checkM0Triples 31 = true := by decide +kernel

theorem ok : TriplesOk := by
  unfold TriplesOk
  rw [List.all_eq_true]; intro m0 hm0
  have hlt := List.mem_range.mp hm0
  interval_cases m0
  · exact mt_0
  · exact mt_1
  · exact mt_2
  · exact mt_3
  · exact mt_4
  · exact mt_5
  · exact mt_6
  · exact mt_7
  · exact mt_8
  · exact mt_9
  · exact mt_10
  · exact mt_11
  · exact mt_12
  · exact mt_13
  · exact mt_14
  · exact mt_15
  · exact mt_16
  · exact mt_17
  · exact mt_18
  · exact mt_19
  · exact mt_20
  · exact mt_21
  · exact mt_22
  · exact mt_23
  · exact mt_24
  · exact mt_25
  · exact mt_26
  · exact mt_27
  · exact mt_28
  · exact mt_29
  · exact mt_30
  · exact mt_31

end Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H2_Proof

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := Erdos19.erdos_19.R2.H2.R1.H1.R1.H1.R1.H2.R1.H4.R1.H3.R1.H4.R1.H2.R1.H1.R1.H4.R1.H2.R1.H4.R1.H1.R1.H2.R1.H1.R1_H3_R1_H2_Proof.ok
