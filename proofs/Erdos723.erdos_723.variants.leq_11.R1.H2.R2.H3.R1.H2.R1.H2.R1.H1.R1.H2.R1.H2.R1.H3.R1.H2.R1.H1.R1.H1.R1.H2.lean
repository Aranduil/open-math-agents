import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro i hlo hhi
  by_cases h67 : i < 74
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 67) (n := 7) ?_ (by omega) h67
    decide +kernel
  by_cases h74 : i < 81
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 74) (n := 7) ?_ (by omega) h74
    decide +kernel
  by_cases h81 : i < 88
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 81) (n := 7) ?_ (by omega) h81
    decide +kernel
  by_cases h88 : i < 95
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 88) (n := 7) ?_ (by omega) h88
    decide +kernel
  by_cases h95 : i < 102
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 95) (n := 7) ?_ (by omega) h95
    decide +kernel
  by_cases h102 : i < 109
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 102) (n := 7) ?_ (by omega) h102
    decide +kernel
  by_cases h109 : i < 116
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 109) (n := 7) ?_ (by omega) h109
    decide +kernel
  by_cases h116 : i < 123
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 116) (n := 7) ?_ (by omega) h116
    decide +kernel
  by_cases h123 : i < 130
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 123) (n := 7) ?_ (by omega) h123
    decide +kernel
  refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 130) (n := 5) ?_ (by omega) hhi
  decide +kernel
