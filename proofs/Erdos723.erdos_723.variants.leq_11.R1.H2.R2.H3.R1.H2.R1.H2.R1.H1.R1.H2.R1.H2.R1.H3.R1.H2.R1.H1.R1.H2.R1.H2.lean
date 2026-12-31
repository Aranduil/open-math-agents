import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro i hlo hhi
  by_cases h48 : i < 55
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 48) (n := 7) ?_ (by omega) h48
    decide +kernel
  by_cases h55 : i < 62
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 55) (n := 7) ?_ (by omega) h55
    decide +kernel
  by_cases h62 : i < 69
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 62) (n := 7) ?_ (by omega) h62
    decide +kernel
  by_cases h69 : i < 76
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 69) (n := 7) ?_ (by omega) h69
    decide +kernel
  by_cases h76 : i < 83
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 76) (n := 7) ?_ (by omega) h76
    decide +kernel
  by_cases h83 : i < 90
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 83) (n := 7) ?_ (by omega) h83
    decide +kernel
  refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.rangeGood (a := 90) (n := 6) ?_ (by omega) hhi
  decide +kernel
