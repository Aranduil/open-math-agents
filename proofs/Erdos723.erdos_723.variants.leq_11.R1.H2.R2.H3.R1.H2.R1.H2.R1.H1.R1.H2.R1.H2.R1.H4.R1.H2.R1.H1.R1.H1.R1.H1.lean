import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
  intro i hi
  by_cases h0 : i < 7
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 0) (n := 7) ?_ (by omega) h0
    decide +kernel
  by_cases h7 : i < 14
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 7) (n := 7) ?_ (by omega) h7
    decide +kernel
  by_cases h14 : i < 21
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 14) (n := 7) ?_ (by omega) h14
    decide +kernel
  by_cases h21 : i < 28
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 21) (n := 7) ?_ (by omega) h21
    decide +kernel
  by_cases h28 : i < 35
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 28) (n := 7) ?_ (by omega) h28
    decide +kernel
  by_cases h35 : i < 42
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 35) (n := 7) ?_ (by omega) h35
    decide +kernel
  by_cases h42 : i < 49
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 42) (n := 7) ?_ (by omega) h42
    decide +kernel
  by_cases h49 : i < 56
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 49) (n := 7) ?_ (by omega) h49
    decide +kernel
  by_cases h56 : i < 63
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 56) (n := 7) ?_ (by omega) h56
    decide +kernel
  by_cases h63 : i < 70
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 63) (n := 7) ?_ (by omega) h63
    decide +kernel
  by_cases h70 : i < 77
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 70) (n := 7) ?_ (by omega) h70
    decide +kernel
  by_cases h77 : i < 84
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 77) (n := 7) ?_ (by omega) h77
    decide +kernel
  by_cases h84 : i < 91
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 84) (n := 7) ?_ (by omega) h84
    decide +kernel
  by_cases h91 : i < 98
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 91) (n := 7) ?_ (by omega) h91
    decide +kernel
  by_cases h98 : i < 105
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 98) (n := 7) ?_ (by omega) h98
    decide +kernel
  by_cases h105 : i < 112
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 105) (n := 7) ?_ (by omega) h105
    decide +kernel
  by_cases h112 : i < 119
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 112) (n := 7) ?_ (by omega) h112
    decide +kernel
  by_cases h119 : i < 126
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 119) (n := 7) ?_ (by omega) h119
    decide +kernel
  by_cases h126 : i < 133
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 126) (n := 7) ?_ (by omega) h126
    decide +kernel
  by_cases h133 : i < 140
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 133) (n := 7) ?_ (by omega) h133
    decide +kernel
  by_cases h140 : i < 147
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 140) (n := 7) ?_ (by omega) h140
    decide +kernel
  by_cases h147 : i < 154
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 147) (n := 7) ?_ (by omega) h147
    decide +kernel
  by_cases h154 : i < 161
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 154) (n := 7) ?_ (by omega) h154
    decide +kernel
  by_cases h161 : i < 168
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 161) (n := 7) ?_ (by omega) h161
    decide +kernel
  by_cases h168 : i < 175
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 168) (n := 7) ?_ (by omega) h168
    decide +kernel
  by_cases h175 : i < 182
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 175) (n := 7) ?_ (by omega) h175
    decide +kernel
  by_cases h182 : i < 189
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 182) (n := 7) ?_ (by omega) h182
    decide +kernel
  by_cases h189 : i < 196
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 189) (n := 7) ?_ (by omega) h189
    decide +kernel
  by_cases h196 : i < 203
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 196) (n := 7) ?_ (by omega) h196
    decide +kernel
  by_cases h203 : i < 210
  · refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 203) (n := 7) ?_ (by omega) h203
    decide +kernel
  refine OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.rangeGood (a := 210) (n := 7) ?_ (by omega) hi
  decide +kernel
