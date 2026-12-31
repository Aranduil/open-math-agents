import OMAReductions.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1_H1_R1

-- Step wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H3.R1.H1.R1.H1: hypothesis H1 of reduction wp-hodge-conjecture.R3.H2.R1.H3.R2.H1.R1.H1.R1.H3.R1.H1.R1
-- Credit: @s618392
-- The reduction file already proves H1 as `glue`.

theorem OMA.solution : OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1_H1_R1.H1 :=
  OMA.R_wp_hodge_conjecture_R3_H2_R1_H3_R2_H1_R1_H1_R1_H3_R1_H1_R1.glue
