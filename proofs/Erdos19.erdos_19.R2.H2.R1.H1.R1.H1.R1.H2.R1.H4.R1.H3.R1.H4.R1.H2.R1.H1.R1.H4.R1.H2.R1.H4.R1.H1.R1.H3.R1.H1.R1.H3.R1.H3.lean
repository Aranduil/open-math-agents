import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1

open private checkM2NyO1F4 checkM2NyO1 checkM2FastO1 G3
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1

namespace SubA1Leaf_H3
open SubA1Decide

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk0 :
    (checkM2NyO1 8 1 0 0 = false) ∧
    (checkM2NyO1 8 1 0 5 = false) ∧
    (checkM2NyO1 8 1 0 6 = false) ∧
    (checkM2NyO1 8 1 1 0 = false) ∧
    (checkM2NyO1 8 2 1 0 = false) ∧
    (checkM2NyO1 8 2 0 0 = false) ∧
    (checkM2NyO1 8 2 0 5 = false) ∧
    (checkM2NyO1 8 2 0 6 = false) ∧
    (checkM2NyO1F4 8 1 0 2 false false false false = false) ∧
    (checkM2NyO1F4 8 1 0 2 true false false false = false) ∧
    (checkM2NyO1F4 8 1 0 2 false true false false = false) ∧
    (checkM2NyO1F4 8 1 0 2 true true false false = false) ∧
    (checkM2NyO1F4 8 1 0 2 false false true false = false) ∧
    (checkM2NyO1F4 8 1 0 2 true false true false = false) ∧
    (checkM2NyO1F4 8 1 0 2 false true true false = false) ∧
    (checkM2NyO1F4 8 1 0 2 true true true false = false) ∧
    (checkM2NyO1F4 8 1 0 2 false false false true = false) ∧
    (checkM2NyO1F4 8 1 0 2 true false false true = false) ∧
    (checkM2NyO1F4 8 1 0 2 false true false true = false) ∧
    (checkM2NyO1F4 8 1 0 2 true true false true = false) ∧
    (checkM2NyO1F4 8 1 0 2 false false true true = false) ∧
    (checkM2NyO1F4 8 1 0 2 true false true true = false) ∧
    (checkM2NyO1F4 8 1 0 2 false true true true = false) ∧
    (checkM2NyO1F4 8 1 0 2 true true true true = false) ∧
    (checkM2NyO1F4 8 1 0 3 false false false false = false) ∧
    (checkM2NyO1F4 8 1 0 3 true false false false = false) ∧
    (checkM2NyO1F4 8 1 0 3 false true false false = false) ∧
    (checkM2NyO1F4 8 1 0 3 true true false false = false) ∧
    (checkM2NyO1F4 8 1 0 3 false false true false = false) ∧
    (checkM2NyO1F4 8 1 0 3 true false true false = false) ∧
    (checkM2NyO1F4 8 1 0 3 false true true false = false) ∧
    (checkM2NyO1F4 8 1 0 3 true true true false = false) ∧
    (checkM2NyO1F4 8 1 0 3 false false false true = false) ∧
    (checkM2NyO1F4 8 1 0 3 true false false true = false) ∧
    (checkM2NyO1F4 8 1 0 3 false true false true = false) ∧
    (checkM2NyO1F4 8 1 0 3 true true false true = false) ∧
    (checkM2NyO1F4 8 1 0 3 false false true true = false) ∧
    (checkM2NyO1F4 8 1 0 3 true false true true = false) ∧
    (checkM2NyO1F4 8 1 0 3 false true true true = false) ∧
    (checkM2NyO1F4 8 1 0 3 true true true true = false) ∧
    (checkM2NyO1F4 8 1 0 4 false false false false = false) ∧
    (checkM2NyO1F4 8 1 0 4 true false false false = false) ∧
    (checkM2NyO1F4 8 1 0 4 false true false false = false) ∧
    (checkM2NyO1F4 8 1 0 4 true true false false = false) ∧
    (checkM2NyO1F4 8 1 0 4 false false true false = false) ∧
    (checkM2NyO1F4 8 1 0 4 true false true false = false) ∧
    (checkM2NyO1F4 8 1 0 4 false true true false = false) ∧
    (checkM2NyO1F4 8 1 0 4 true true true false = false) ∧
    (checkM2NyO1F4 8 1 0 4 false false false true = false) ∧
    (checkM2NyO1F4 8 1 0 4 true false false true = false) ∧
    (checkM2NyO1F4 8 1 0 4 false true false true = false) ∧
    (checkM2NyO1F4 8 1 0 4 true true false true = false) ∧
    (checkM2NyO1F4 8 1 0 4 false false true true = false) ∧
    (checkM2NyO1F4 8 1 0 4 true false true true = false) ∧
    (checkM2NyO1F4 8 1 0 4 false true true true = false) ∧
    (checkM2NyO1F4 8 1 0 4 true true true true = false) ∧
    (checkM2NyO1F4 8 2 0 2 false false false false = false) ∧
    (checkM2NyO1F4 8 2 0 2 true false false false = false) ∧
    (checkM2NyO1F4 8 2 0 2 false true false false = false) ∧
    (checkM2NyO1F4 8 2 0 2 true true false false = false) ∧
    (checkM2NyO1F4 8 2 0 2 false false true false = false) ∧
    (checkM2NyO1F4 8 2 0 2 true false true false = false) ∧
    (checkM2NyO1F4 8 2 0 2 false true true false = false) ∧
    (checkM2NyO1F4 8 2 0 2 true true true false = false) ∧
    (checkM2NyO1F4 8 2 0 2 false false false true = false) ∧
    (checkM2NyO1F4 8 2 0 2 true false false true = false) ∧
    (checkM2NyO1F4 8 2 0 2 false true false true = false) ∧
    (checkM2NyO1F4 8 2 0 2 true true false true = false) ∧
    (checkM2NyO1F4 8 2 0 2 false false true true = false) ∧
    (checkM2NyO1F4 8 2 0 2 true false true true = false) ∧
    (checkM2NyO1F4 8 2 0 2 false true true true = false) ∧
    (checkM2NyO1F4 8 2 0 2 true true true true = false) ∧
    (checkM2NyO1F4 8 2 0 3 false false false false = false) ∧
    (checkM2NyO1F4 8 2 0 3 true false false false = false) ∧
    (checkM2NyO1F4 8 2 0 3 false true false false = false) ∧
    (checkM2NyO1F4 8 2 0 3 true true false false = false) ∧
    (checkM2NyO1F4 8 2 0 3 false false true false = false) ∧
    (checkM2NyO1F4 8 2 0 3 true false true false = false) ∧
    (checkM2NyO1F4 8 2 0 3 false true true false = false) ∧
    (checkM2NyO1F4 8 2 0 3 true true true false = false) ∧
    (checkM2NyO1F4 8 2 0 3 false false false true = false) ∧
    (checkM2NyO1F4 8 2 0 3 true false false true = false) ∧
    (checkM2NyO1F4 8 2 0 3 false true false true = false) ∧
    (checkM2NyO1F4 8 2 0 3 true true false true = false) ∧
    (checkM2NyO1F4 8 2 0 3 false false true true = false) ∧
    (checkM2NyO1F4 8 2 0 3 true false true true = false) ∧
    (checkM2NyO1F4 8 2 0 3 false true true true = false) ∧
    (checkM2NyO1F4 8 2 0 3 true true true true = false) ∧
    (checkM2NyO1F4 8 2 0 4 false false false false = false) ∧
    (checkM2NyO1F4 8 2 0 4 true false false false = false) ∧
    (checkM2NyO1F4 8 2 0 4 false true false false = false) ∧
    (checkM2NyO1F4 8 2 0 4 true true false false = false) ∧
    (checkM2NyO1F4 8 2 0 4 false false true false = false) ∧
    (checkM2NyO1F4 8 2 0 4 true false true false = false) ∧
    (checkM2NyO1F4 8 2 0 4 false true true false = false) ∧
    (checkM2NyO1F4 8 2 0 4 true true true false = false) ∧
    (checkM2NyO1F4 8 2 0 4 false false false true = false) ∧
    (checkM2NyO1F4 8 2 0 4 true false false true = false) ∧
    (checkM2NyO1F4 8 2 0 4 false true false true = false) ∧
    (checkM2NyO1F4 8 2 0 4 true true false true = false) ∧
    (checkM2NyO1F4 8 2 0 4 false false true true = false) ∧
    (checkM2NyO1F4 8 2 0 4 true false true true = false) ∧
    (checkM2NyO1F4 8 2 0 4 false true true true = false) ∧
    (checkM2NyO1F4 8 2 0 4 true true true true = false) := by
  have k_8_1_0_0 : checkM2NyO1 8 1 0 0 = false := by decide +kernel
  have k_8_1_0_5 : checkM2NyO1 8 1 0 5 = false := by decide +kernel
  have k_8_1_0_6 : checkM2NyO1 8 1 0 6 = false := by decide +kernel
  have k_8_1_1_0 : checkM2NyO1 8 1 1 0 = false := by decide +kernel
  have k_8_2_1_0 : checkM2NyO1 8 2 1 0 = false := by decide +kernel
  have k_8_2_0_0 : checkM2NyO1 8 2 0 0 = false := by decide +kernel
  have k_8_2_0_5 : checkM2NyO1 8 2 0 5 = false := by decide +kernel
  have k_8_2_0_6 : checkM2NyO1 8 2 0 6 = false := by decide +kernel
  have k_8_1_0_2_0 : checkM2NyO1F4 8 1 0 2 false false false false = false := by decide +kernel
  have k_8_1_0_2_1 : checkM2NyO1F4 8 1 0 2 true false false false = false := by decide +kernel
  have k_8_1_0_2_2 : checkM2NyO1F4 8 1 0 2 false true false false = false := by decide +kernel
  have k_8_1_0_2_3 : checkM2NyO1F4 8 1 0 2 true true false false = false := by decide +kernel
  have k_8_1_0_2_4 : checkM2NyO1F4 8 1 0 2 false false true false = false := by decide +kernel
  have k_8_1_0_2_5 : checkM2NyO1F4 8 1 0 2 true false true false = false := by decide +kernel
  have k_8_1_0_2_6 : checkM2NyO1F4 8 1 0 2 false true true false = false := by decide +kernel
  have k_8_1_0_2_7 : checkM2NyO1F4 8 1 0 2 true true true false = false := by decide +kernel
  have k_8_1_0_2_8 : checkM2NyO1F4 8 1 0 2 false false false true = false := by decide +kernel
  have k_8_1_0_2_9 : checkM2NyO1F4 8 1 0 2 true false false true = false := by decide +kernel
  have k_8_1_0_2_10 : checkM2NyO1F4 8 1 0 2 false true false true = false := by decide +kernel
  have k_8_1_0_2_11 : checkM2NyO1F4 8 1 0 2 true true false true = false := by decide +kernel
  have k_8_1_0_2_12 : checkM2NyO1F4 8 1 0 2 false false true true = false := by decide +kernel
  have k_8_1_0_2_13 : checkM2NyO1F4 8 1 0 2 true false true true = false := by decide +kernel
  have k_8_1_0_2_14 : checkM2NyO1F4 8 1 0 2 false true true true = false := by decide +kernel
  have k_8_1_0_2_15 : checkM2NyO1F4 8 1 0 2 true true true true = false := by decide +kernel
  have k_8_1_0_3_0 : checkM2NyO1F4 8 1 0 3 false false false false = false := by decide +kernel
  have k_8_1_0_3_1 : checkM2NyO1F4 8 1 0 3 true false false false = false := by decide +kernel
  have k_8_1_0_3_2 : checkM2NyO1F4 8 1 0 3 false true false false = false := by decide +kernel
  have k_8_1_0_3_3 : checkM2NyO1F4 8 1 0 3 true true false false = false := by decide +kernel
  have k_8_1_0_3_4 : checkM2NyO1F4 8 1 0 3 false false true false = false := by decide +kernel
  have k_8_1_0_3_5 : checkM2NyO1F4 8 1 0 3 true false true false = false := by decide +kernel
  have k_8_1_0_3_6 : checkM2NyO1F4 8 1 0 3 false true true false = false := by decide +kernel
  have k_8_1_0_3_7 : checkM2NyO1F4 8 1 0 3 true true true false = false := by decide +kernel
  have k_8_1_0_3_8 : checkM2NyO1F4 8 1 0 3 false false false true = false := by decide +kernel
  have k_8_1_0_3_9 : checkM2NyO1F4 8 1 0 3 true false false true = false := by decide +kernel
  have k_8_1_0_3_10 : checkM2NyO1F4 8 1 0 3 false true false true = false := by decide +kernel
  have k_8_1_0_3_11 : checkM2NyO1F4 8 1 0 3 true true false true = false := by decide +kernel
  have k_8_1_0_3_12 : checkM2NyO1F4 8 1 0 3 false false true true = false := by decide +kernel
  have k_8_1_0_3_13 : checkM2NyO1F4 8 1 0 3 true false true true = false := by decide +kernel
  have k_8_1_0_3_14 : checkM2NyO1F4 8 1 0 3 false true true true = false := by decide +kernel
  have k_8_1_0_3_15 : checkM2NyO1F4 8 1 0 3 true true true true = false := by decide +kernel
  have k_8_1_0_4_0 : checkM2NyO1F4 8 1 0 4 false false false false = false := by decide +kernel
  have k_8_1_0_4_1 : checkM2NyO1F4 8 1 0 4 true false false false = false := by decide +kernel
  have k_8_1_0_4_2 : checkM2NyO1F4 8 1 0 4 false true false false = false := by decide +kernel
  have k_8_1_0_4_3 : checkM2NyO1F4 8 1 0 4 true true false false = false := by decide +kernel
  have k_8_1_0_4_4 : checkM2NyO1F4 8 1 0 4 false false true false = false := by decide +kernel
  have k_8_1_0_4_5 : checkM2NyO1F4 8 1 0 4 true false true false = false := by decide +kernel
  have k_8_1_0_4_6 : checkM2NyO1F4 8 1 0 4 false true true false = false := by decide +kernel
  have k_8_1_0_4_7 : checkM2NyO1F4 8 1 0 4 true true true false = false := by decide +kernel
  have k_8_1_0_4_8 : checkM2NyO1F4 8 1 0 4 false false false true = false := by decide +kernel
  have k_8_1_0_4_9 : checkM2NyO1F4 8 1 0 4 true false false true = false := by decide +kernel
  have k_8_1_0_4_10 : checkM2NyO1F4 8 1 0 4 false true false true = false := by decide +kernel
  have k_8_1_0_4_11 : checkM2NyO1F4 8 1 0 4 true true false true = false := by decide +kernel
  have k_8_1_0_4_12 : checkM2NyO1F4 8 1 0 4 false false true true = false := by decide +kernel
  have k_8_1_0_4_13 : checkM2NyO1F4 8 1 0 4 true false true true = false := by decide +kernel
  have k_8_1_0_4_14 : checkM2NyO1F4 8 1 0 4 false true true true = false := by decide +kernel
  have k_8_1_0_4_15 : checkM2NyO1F4 8 1 0 4 true true true true = false := by decide +kernel
  have k_8_2_0_2_0 : checkM2NyO1F4 8 2 0 2 false false false false = false := by decide +kernel
  have k_8_2_0_2_1 : checkM2NyO1F4 8 2 0 2 true false false false = false := by decide +kernel
  have k_8_2_0_2_2 : checkM2NyO1F4 8 2 0 2 false true false false = false := by decide +kernel
  have k_8_2_0_2_3 : checkM2NyO1F4 8 2 0 2 true true false false = false := by decide +kernel
  have k_8_2_0_2_4 : checkM2NyO1F4 8 2 0 2 false false true false = false := by decide +kernel
  have k_8_2_0_2_5 : checkM2NyO1F4 8 2 0 2 true false true false = false := by decide +kernel
  have k_8_2_0_2_6 : checkM2NyO1F4 8 2 0 2 false true true false = false := by decide +kernel
  have k_8_2_0_2_7 : checkM2NyO1F4 8 2 0 2 true true true false = false := by decide +kernel
  have k_8_2_0_2_8 : checkM2NyO1F4 8 2 0 2 false false false true = false := by decide +kernel
  have k_8_2_0_2_9 : checkM2NyO1F4 8 2 0 2 true false false true = false := by decide +kernel
  have k_8_2_0_2_10 : checkM2NyO1F4 8 2 0 2 false true false true = false := by decide +kernel
  have k_8_2_0_2_11 : checkM2NyO1F4 8 2 0 2 true true false true = false := by decide +kernel
  have k_8_2_0_2_12 : checkM2NyO1F4 8 2 0 2 false false true true = false := by decide +kernel
  have k_8_2_0_2_13 : checkM2NyO1F4 8 2 0 2 true false true true = false := by decide +kernel
  have k_8_2_0_2_14 : checkM2NyO1F4 8 2 0 2 false true true true = false := by decide +kernel
  have k_8_2_0_2_15 : checkM2NyO1F4 8 2 0 2 true true true true = false := by decide +kernel
  have k_8_2_0_3_0 : checkM2NyO1F4 8 2 0 3 false false false false = false := by decide +kernel
  have k_8_2_0_3_1 : checkM2NyO1F4 8 2 0 3 true false false false = false := by decide +kernel
  have k_8_2_0_3_2 : checkM2NyO1F4 8 2 0 3 false true false false = false := by decide +kernel
  have k_8_2_0_3_3 : checkM2NyO1F4 8 2 0 3 true true false false = false := by decide +kernel
  have k_8_2_0_3_4 : checkM2NyO1F4 8 2 0 3 false false true false = false := by decide +kernel
  have k_8_2_0_3_5 : checkM2NyO1F4 8 2 0 3 true false true false = false := by decide +kernel
  have k_8_2_0_3_6 : checkM2NyO1F4 8 2 0 3 false true true false = false := by decide +kernel
  have k_8_2_0_3_7 : checkM2NyO1F4 8 2 0 3 true true true false = false := by decide +kernel
  have k_8_2_0_3_8 : checkM2NyO1F4 8 2 0 3 false false false true = false := by decide +kernel
  have k_8_2_0_3_9 : checkM2NyO1F4 8 2 0 3 true false false true = false := by decide +kernel
  have k_8_2_0_3_10 : checkM2NyO1F4 8 2 0 3 false true false true = false := by decide +kernel
  have k_8_2_0_3_11 : checkM2NyO1F4 8 2 0 3 true true false true = false := by decide +kernel
  have k_8_2_0_3_12 : checkM2NyO1F4 8 2 0 3 false false true true = false := by decide +kernel
  have k_8_2_0_3_13 : checkM2NyO1F4 8 2 0 3 true false true true = false := by decide +kernel
  have k_8_2_0_3_14 : checkM2NyO1F4 8 2 0 3 false true true true = false := by decide +kernel
  have k_8_2_0_3_15 : checkM2NyO1F4 8 2 0 3 true true true true = false := by decide +kernel
  have k_8_2_0_4_0 : checkM2NyO1F4 8 2 0 4 false false false false = false := by decide +kernel
  have k_8_2_0_4_1 : checkM2NyO1F4 8 2 0 4 true false false false = false := by decide +kernel
  have k_8_2_0_4_2 : checkM2NyO1F4 8 2 0 4 false true false false = false := by decide +kernel
  have k_8_2_0_4_3 : checkM2NyO1F4 8 2 0 4 true true false false = false := by decide +kernel
  have k_8_2_0_4_4 : checkM2NyO1F4 8 2 0 4 false false true false = false := by decide +kernel
  have k_8_2_0_4_5 : checkM2NyO1F4 8 2 0 4 true false true false = false := by decide +kernel
  have k_8_2_0_4_6 : checkM2NyO1F4 8 2 0 4 false true true false = false := by decide +kernel
  have k_8_2_0_4_7 : checkM2NyO1F4 8 2 0 4 true true true false = false := by decide +kernel
  have k_8_2_0_4_8 : checkM2NyO1F4 8 2 0 4 false false false true = false := by decide +kernel
  have k_8_2_0_4_9 : checkM2NyO1F4 8 2 0 4 true false false true = false := by decide +kernel
  have k_8_2_0_4_10 : checkM2NyO1F4 8 2 0 4 false true false true = false := by decide +kernel
  have k_8_2_0_4_11 : checkM2NyO1F4 8 2 0 4 true true false true = false := by decide +kernel
  have k_8_2_0_4_12 : checkM2NyO1F4 8 2 0 4 false false true true = false := by decide +kernel
  have k_8_2_0_4_13 : checkM2NyO1F4 8 2 0 4 true false true true = false := by decide +kernel
  have k_8_2_0_4_14 : checkM2NyO1F4 8 2 0 4 false true true true = false := by decide +kernel
  have k_8_2_0_4_15 : checkM2NyO1F4 8 2 0 4 true true true true = false := by decide +kernel
  exact ⟨k_8_1_0_0, k_8_1_0_5, k_8_1_0_6, k_8_1_1_0, k_8_2_1_0, k_8_2_0_0, k_8_2_0_5, k_8_2_0_6, k_8_1_0_2_0, k_8_1_0_2_1, k_8_1_0_2_2, k_8_1_0_2_3, k_8_1_0_2_4, k_8_1_0_2_5, k_8_1_0_2_6, k_8_1_0_2_7, k_8_1_0_2_8, k_8_1_0_2_9, k_8_1_0_2_10, k_8_1_0_2_11, k_8_1_0_2_12, k_8_1_0_2_13, k_8_1_0_2_14, k_8_1_0_2_15, k_8_1_0_3_0, k_8_1_0_3_1, k_8_1_0_3_2, k_8_1_0_3_3, k_8_1_0_3_4, k_8_1_0_3_5, k_8_1_0_3_6, k_8_1_0_3_7, k_8_1_0_3_8, k_8_1_0_3_9, k_8_1_0_3_10, k_8_1_0_3_11, k_8_1_0_3_12, k_8_1_0_3_13, k_8_1_0_3_14, k_8_1_0_3_15, k_8_1_0_4_0, k_8_1_0_4_1, k_8_1_0_4_2, k_8_1_0_4_3, k_8_1_0_4_4, k_8_1_0_4_5, k_8_1_0_4_6, k_8_1_0_4_7, k_8_1_0_4_8, k_8_1_0_4_9, k_8_1_0_4_10, k_8_1_0_4_11, k_8_1_0_4_12, k_8_1_0_4_13, k_8_1_0_4_14, k_8_1_0_4_15, k_8_2_0_2_0, k_8_2_0_2_1, k_8_2_0_2_2, k_8_2_0_2_3, k_8_2_0_2_4, k_8_2_0_2_5, k_8_2_0_2_6, k_8_2_0_2_7, k_8_2_0_2_8, k_8_2_0_2_9, k_8_2_0_2_10, k_8_2_0_2_11, k_8_2_0_2_12, k_8_2_0_2_13, k_8_2_0_2_14, k_8_2_0_2_15, k_8_2_0_3_0, k_8_2_0_3_1, k_8_2_0_3_2, k_8_2_0_3_3, k_8_2_0_3_4, k_8_2_0_3_5, k_8_2_0_3_6, k_8_2_0_3_7, k_8_2_0_3_8, k_8_2_0_3_9, k_8_2_0_3_10, k_8_2_0_3_11, k_8_2_0_3_12, k_8_2_0_3_13, k_8_2_0_3_14, k_8_2_0_3_15, k_8_2_0_4_0, k_8_2_0_4_1, k_8_2_0_4_2, k_8_2_0_4_3, k_8_2_0_4_4, k_8_2_0_4_5, k_8_2_0_4_6, k_8_2_0_4_7, k_8_2_0_4_8, k_8_2_0_4_9, k_8_2_0_4_10, k_8_2_0_4_11, k_8_2_0_4_12, k_8_2_0_4_13, k_8_2_0_4_14, k_8_2_0_4_15⟩

private theorem k_8_1_0_0 : checkM2NyO1 8 1 0 0 = false := seqChk0.1
private theorem k_8_1_0_5 : checkM2NyO1 8 1 0 5 = false := seqChk0.2.1
private theorem k_8_1_0_6 : checkM2NyO1 8 1 0 6 = false := seqChk0.2.2.1
private theorem k_8_1_1_0 : checkM2NyO1 8 1 1 0 = false := seqChk0.2.2.2.1
private theorem k_8_2_1_0 : checkM2NyO1 8 2 1 0 = false := seqChk0.2.2.2.2.1
private theorem k_8_2_0_0 : checkM2NyO1 8 2 0 0 = false := seqChk0.2.2.2.2.2.1
private theorem k_8_2_0_5 : checkM2NyO1 8 2 0 5 = false := seqChk0.2.2.2.2.2.2.1
private theorem k_8_2_0_6 : checkM2NyO1 8 2 0 6 = false := seqChk0.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_0 : checkM2NyO1F4 8 1 0 2 false false false false = false := seqChk0.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_1 : checkM2NyO1F4 8 1 0 2 true false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_2 : checkM2NyO1F4 8 1 0 2 false true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_3 : checkM2NyO1F4 8 1 0 2 true true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_4 : checkM2NyO1F4 8 1 0 2 false false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_5 : checkM2NyO1F4 8 1 0 2 true false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_6 : checkM2NyO1F4 8 1 0 2 false true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_7 : checkM2NyO1F4 8 1 0 2 true true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_8 : checkM2NyO1F4 8 1 0 2 false false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_9 : checkM2NyO1F4 8 1 0 2 true false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_10 : checkM2NyO1F4 8 1 0 2 false true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_11 : checkM2NyO1F4 8 1 0 2 true true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_12 : checkM2NyO1F4 8 1 0 2 false false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_13 : checkM2NyO1F4 8 1 0 2 true false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_14 : checkM2NyO1F4 8 1 0 2 false true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_2_15 : checkM2NyO1F4 8 1 0 2 true true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_0 : checkM2NyO1F4 8 1 0 3 false false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_1 : checkM2NyO1F4 8 1 0 3 true false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_2 : checkM2NyO1F4 8 1 0 3 false true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_3 : checkM2NyO1F4 8 1 0 3 true true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_4 : checkM2NyO1F4 8 1 0 3 false false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_5 : checkM2NyO1F4 8 1 0 3 true false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_6 : checkM2NyO1F4 8 1 0 3 false true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_7 : checkM2NyO1F4 8 1 0 3 true true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_8 : checkM2NyO1F4 8 1 0 3 false false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_9 : checkM2NyO1F4 8 1 0 3 true false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_10 : checkM2NyO1F4 8 1 0 3 false true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_11 : checkM2NyO1F4 8 1 0 3 true true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_12 : checkM2NyO1F4 8 1 0 3 false false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_13 : checkM2NyO1F4 8 1 0 3 true false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_14 : checkM2NyO1F4 8 1 0 3 false true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_3_15 : checkM2NyO1F4 8 1 0 3 true true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_0 : checkM2NyO1F4 8 1 0 4 false false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_1 : checkM2NyO1F4 8 1 0 4 true false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_2 : checkM2NyO1F4 8 1 0 4 false true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_3 : checkM2NyO1F4 8 1 0 4 true true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_4 : checkM2NyO1F4 8 1 0 4 false false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_5 : checkM2NyO1F4 8 1 0 4 true false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_6 : checkM2NyO1F4 8 1 0 4 false true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_7 : checkM2NyO1F4 8 1 0 4 true true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_8 : checkM2NyO1F4 8 1 0 4 false false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_9 : checkM2NyO1F4 8 1 0 4 true false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_10 : checkM2NyO1F4 8 1 0 4 false true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_11 : checkM2NyO1F4 8 1 0 4 true true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_12 : checkM2NyO1F4 8 1 0 4 false false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_13 : checkM2NyO1F4 8 1 0 4 true false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_14 : checkM2NyO1F4 8 1 0 4 false true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_1_0_4_15 : checkM2NyO1F4 8 1 0 4 true true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_0 : checkM2NyO1F4 8 2 0 2 false false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_1 : checkM2NyO1F4 8 2 0 2 true false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_2 : checkM2NyO1F4 8 2 0 2 false true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_3 : checkM2NyO1F4 8 2 0 2 true true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_4 : checkM2NyO1F4 8 2 0 2 false false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_5 : checkM2NyO1F4 8 2 0 2 true false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_6 : checkM2NyO1F4 8 2 0 2 false true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_7 : checkM2NyO1F4 8 2 0 2 true true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_8 : checkM2NyO1F4 8 2 0 2 false false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_9 : checkM2NyO1F4 8 2 0 2 true false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_10 : checkM2NyO1F4 8 2 0 2 false true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_11 : checkM2NyO1F4 8 2 0 2 true true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_12 : checkM2NyO1F4 8 2 0 2 false false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_13 : checkM2NyO1F4 8 2 0 2 true false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_14 : checkM2NyO1F4 8 2 0 2 false true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_2_15 : checkM2NyO1F4 8 2 0 2 true true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_0 : checkM2NyO1F4 8 2 0 3 false false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_1 : checkM2NyO1F4 8 2 0 3 true false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_2 : checkM2NyO1F4 8 2 0 3 false true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_3 : checkM2NyO1F4 8 2 0 3 true true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_4 : checkM2NyO1F4 8 2 0 3 false false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_5 : checkM2NyO1F4 8 2 0 3 true false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_6 : checkM2NyO1F4 8 2 0 3 false true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_7 : checkM2NyO1F4 8 2 0 3 true true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_8 : checkM2NyO1F4 8 2 0 3 false false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_9 : checkM2NyO1F4 8 2 0 3 true false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_10 : checkM2NyO1F4 8 2 0 3 false true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_11 : checkM2NyO1F4 8 2 0 3 true true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_12 : checkM2NyO1F4 8 2 0 3 false false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_13 : checkM2NyO1F4 8 2 0 3 true false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_14 : checkM2NyO1F4 8 2 0 3 false true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_3_15 : checkM2NyO1F4 8 2 0 3 true true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_0 : checkM2NyO1F4 8 2 0 4 false false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_1 : checkM2NyO1F4 8 2 0 4 true false false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_2 : checkM2NyO1F4 8 2 0 4 false true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_3 : checkM2NyO1F4 8 2 0 4 true true false false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_4 : checkM2NyO1F4 8 2 0 4 false false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_5 : checkM2NyO1F4 8 2 0 4 true false true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_6 : checkM2NyO1F4 8 2 0 4 false true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_7 : checkM2NyO1F4 8 2 0 4 true true true false = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_8 : checkM2NyO1F4 8 2 0 4 false false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_9 : checkM2NyO1F4 8 2 0 4 true false false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_10 : checkM2NyO1F4 8 2 0 4 false true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_11 : checkM2NyO1F4 8 2 0 4 true true false true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_12 : checkM2NyO1F4 8 2 0 4 false false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_13 : checkM2NyO1F4 8 2 0 4 true false true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_14 : checkM2NyO1F4 8 2 0 4 false true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_8_2_0_4_15 : checkM2NyO1F4 8 2 0 4 true true true true = false := seqChk0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 0 in
private theorem seqChk1 :
    (checkM2NyO1 9 1 0 0 = false) ∧
    (checkM2NyO1 9 1 0 5 = false) ∧
    (checkM2NyO1 9 1 0 6 = false) ∧
    (checkM2NyO1 9 1 1 0 = false) ∧
    (checkM2NyO1 9 2 1 0 = false) ∧
    (checkM2NyO1 9 2 0 0 = false) ∧
    (checkM2NyO1 9 2 0 5 = false) ∧
    (checkM2NyO1 9 2 0 6 = false) ∧
    (checkM2NyO1F4 9 1 0 2 false false false false = false) ∧
    (checkM2NyO1F4 9 1 0 2 true false false false = false) ∧
    (checkM2NyO1F4 9 1 0 2 false true false false = false) ∧
    (checkM2NyO1F4 9 1 0 2 true true false false = false) ∧
    (checkM2NyO1F4 9 1 0 2 false false true false = false) ∧
    (checkM2NyO1F4 9 1 0 2 true false true false = false) ∧
    (checkM2NyO1F4 9 1 0 2 false true true false = false) ∧
    (checkM2NyO1F4 9 1 0 2 true true true false = false) ∧
    (checkM2NyO1F4 9 1 0 2 false false false true = false) ∧
    (checkM2NyO1F4 9 1 0 2 true false false true = false) ∧
    (checkM2NyO1F4 9 1 0 2 false true false true = false) ∧
    (checkM2NyO1F4 9 1 0 2 true true false true = false) ∧
    (checkM2NyO1F4 9 1 0 2 false false true true = false) ∧
    (checkM2NyO1F4 9 1 0 2 true false true true = false) ∧
    (checkM2NyO1F4 9 1 0 2 false true true true = false) ∧
    (checkM2NyO1F4 9 1 0 2 true true true true = false) ∧
    (checkM2NyO1F4 9 1 0 3 false false false false = false) ∧
    (checkM2NyO1F4 9 1 0 3 true false false false = false) ∧
    (checkM2NyO1F4 9 1 0 3 false true false false = false) ∧
    (checkM2NyO1F4 9 1 0 3 true true false false = false) ∧
    (checkM2NyO1F4 9 1 0 3 false false true false = false) ∧
    (checkM2NyO1F4 9 1 0 3 true false true false = false) ∧
    (checkM2NyO1F4 9 1 0 3 false true true false = false) ∧
    (checkM2NyO1F4 9 1 0 3 true true true false = false) ∧
    (checkM2NyO1F4 9 1 0 3 false false false true = false) ∧
    (checkM2NyO1F4 9 1 0 3 true false false true = false) ∧
    (checkM2NyO1F4 9 1 0 3 false true false true = false) ∧
    (checkM2NyO1F4 9 1 0 3 true true false true = false) ∧
    (checkM2NyO1F4 9 1 0 3 false false true true = false) ∧
    (checkM2NyO1F4 9 1 0 3 true false true true = false) ∧
    (checkM2NyO1F4 9 1 0 3 false true true true = false) ∧
    (checkM2NyO1F4 9 1 0 3 true true true true = false) ∧
    (checkM2NyO1F4 9 1 0 4 false false false false = false) ∧
    (checkM2NyO1F4 9 1 0 4 true false false false = false) ∧
    (checkM2NyO1F4 9 1 0 4 false true false false = false) ∧
    (checkM2NyO1F4 9 1 0 4 true true false false = false) ∧
    (checkM2NyO1F4 9 1 0 4 false false true false = false) ∧
    (checkM2NyO1F4 9 1 0 4 true false true false = false) ∧
    (checkM2NyO1F4 9 1 0 4 false true true false = false) ∧
    (checkM2NyO1F4 9 1 0 4 true true true false = false) ∧
    (checkM2NyO1F4 9 1 0 4 false false false true = false) ∧
    (checkM2NyO1F4 9 1 0 4 true false false true = false) ∧
    (checkM2NyO1F4 9 1 0 4 false true false true = false) ∧
    (checkM2NyO1F4 9 1 0 4 true true false true = false) ∧
    (checkM2NyO1F4 9 1 0 4 false false true true = false) ∧
    (checkM2NyO1F4 9 1 0 4 true false true true = false) ∧
    (checkM2NyO1F4 9 1 0 4 false true true true = false) ∧
    (checkM2NyO1F4 9 1 0 4 true true true true = false) ∧
    (checkM2NyO1F4 9 2 0 2 false false false false = false) ∧
    (checkM2NyO1F4 9 2 0 2 true false false false = false) ∧
    (checkM2NyO1F4 9 2 0 2 false true false false = false) ∧
    (checkM2NyO1F4 9 2 0 2 true true false false = false) ∧
    (checkM2NyO1F4 9 2 0 2 false false true false = false) ∧
    (checkM2NyO1F4 9 2 0 2 true false true false = false) ∧
    (checkM2NyO1F4 9 2 0 2 false true true false = false) ∧
    (checkM2NyO1F4 9 2 0 2 true true true false = false) ∧
    (checkM2NyO1F4 9 2 0 2 false false false true = false) ∧
    (checkM2NyO1F4 9 2 0 2 true false false true = false) ∧
    (checkM2NyO1F4 9 2 0 2 false true false true = false) ∧
    (checkM2NyO1F4 9 2 0 2 true true false true = false) ∧
    (checkM2NyO1F4 9 2 0 2 false false true true = false) ∧
    (checkM2NyO1F4 9 2 0 2 true false true true = false) ∧
    (checkM2NyO1F4 9 2 0 2 false true true true = false) ∧
    (checkM2NyO1F4 9 2 0 2 true true true true = false) ∧
    (checkM2NyO1F4 9 2 0 3 false false false false = false) ∧
    (checkM2NyO1F4 9 2 0 3 true false false false = false) ∧
    (checkM2NyO1F4 9 2 0 3 false true false false = false) ∧
    (checkM2NyO1F4 9 2 0 3 true true false false = false) ∧
    (checkM2NyO1F4 9 2 0 3 false false true false = false) ∧
    (checkM2NyO1F4 9 2 0 3 true false true false = false) ∧
    (checkM2NyO1F4 9 2 0 3 false true true false = false) ∧
    (checkM2NyO1F4 9 2 0 3 true true true false = false) ∧
    (checkM2NyO1F4 9 2 0 3 false false false true = false) ∧
    (checkM2NyO1F4 9 2 0 3 true false false true = false) ∧
    (checkM2NyO1F4 9 2 0 3 false true false true = false) ∧
    (checkM2NyO1F4 9 2 0 3 true true false true = false) ∧
    (checkM2NyO1F4 9 2 0 3 false false true true = false) ∧
    (checkM2NyO1F4 9 2 0 3 true false true true = false) ∧
    (checkM2NyO1F4 9 2 0 3 false true true true = false) ∧
    (checkM2NyO1F4 9 2 0 3 true true true true = false) ∧
    (checkM2NyO1F4 9 2 0 4 false false false false = false) ∧
    (checkM2NyO1F4 9 2 0 4 true false false false = false) ∧
    (checkM2NyO1F4 9 2 0 4 false true false false = false) ∧
    (checkM2NyO1F4 9 2 0 4 true true false false = false) ∧
    (checkM2NyO1F4 9 2 0 4 false false true false = false) ∧
    (checkM2NyO1F4 9 2 0 4 true false true false = false) ∧
    (checkM2NyO1F4 9 2 0 4 false true true false = false) ∧
    (checkM2NyO1F4 9 2 0 4 true true true false = false) ∧
    (checkM2NyO1F4 9 2 0 4 false false false true = false) ∧
    (checkM2NyO1F4 9 2 0 4 true false false true = false) ∧
    (checkM2NyO1F4 9 2 0 4 false true false true = false) ∧
    (checkM2NyO1F4 9 2 0 4 true true false true = false) ∧
    (checkM2NyO1F4 9 2 0 4 false false true true = false) ∧
    (checkM2NyO1F4 9 2 0 4 true false true true = false) ∧
    (checkM2NyO1F4 9 2 0 4 false true true true = false) ∧
    (checkM2NyO1F4 9 2 0 4 true true true true = false) := by
  have k_9_1_0_0 : checkM2NyO1 9 1 0 0 = false := by decide +kernel
  have k_9_1_0_5 : checkM2NyO1 9 1 0 5 = false := by decide +kernel
  have k_9_1_0_6 : checkM2NyO1 9 1 0 6 = false := by decide +kernel
  have k_9_1_1_0 : checkM2NyO1 9 1 1 0 = false := by decide +kernel
  have k_9_2_1_0 : checkM2NyO1 9 2 1 0 = false := by decide +kernel
  have k_9_2_0_0 : checkM2NyO1 9 2 0 0 = false := by decide +kernel
  have k_9_2_0_5 : checkM2NyO1 9 2 0 5 = false := by decide +kernel
  have k_9_2_0_6 : checkM2NyO1 9 2 0 6 = false := by decide +kernel
  have k_9_1_0_2_0 : checkM2NyO1F4 9 1 0 2 false false false false = false := by decide +kernel
  have k_9_1_0_2_1 : checkM2NyO1F4 9 1 0 2 true false false false = false := by decide +kernel
  have k_9_1_0_2_2 : checkM2NyO1F4 9 1 0 2 false true false false = false := by decide +kernel
  have k_9_1_0_2_3 : checkM2NyO1F4 9 1 0 2 true true false false = false := by decide +kernel
  have k_9_1_0_2_4 : checkM2NyO1F4 9 1 0 2 false false true false = false := by decide +kernel
  have k_9_1_0_2_5 : checkM2NyO1F4 9 1 0 2 true false true false = false := by decide +kernel
  have k_9_1_0_2_6 : checkM2NyO1F4 9 1 0 2 false true true false = false := by decide +kernel
  have k_9_1_0_2_7 : checkM2NyO1F4 9 1 0 2 true true true false = false := by decide +kernel
  have k_9_1_0_2_8 : checkM2NyO1F4 9 1 0 2 false false false true = false := by decide +kernel
  have k_9_1_0_2_9 : checkM2NyO1F4 9 1 0 2 true false false true = false := by decide +kernel
  have k_9_1_0_2_10 : checkM2NyO1F4 9 1 0 2 false true false true = false := by decide +kernel
  have k_9_1_0_2_11 : checkM2NyO1F4 9 1 0 2 true true false true = false := by decide +kernel
  have k_9_1_0_2_12 : checkM2NyO1F4 9 1 0 2 false false true true = false := by decide +kernel
  have k_9_1_0_2_13 : checkM2NyO1F4 9 1 0 2 true false true true = false := by decide +kernel
  have k_9_1_0_2_14 : checkM2NyO1F4 9 1 0 2 false true true true = false := by decide +kernel
  have k_9_1_0_2_15 : checkM2NyO1F4 9 1 0 2 true true true true = false := by decide +kernel
  have k_9_1_0_3_0 : checkM2NyO1F4 9 1 0 3 false false false false = false := by decide +kernel
  have k_9_1_0_3_1 : checkM2NyO1F4 9 1 0 3 true false false false = false := by decide +kernel
  have k_9_1_0_3_2 : checkM2NyO1F4 9 1 0 3 false true false false = false := by decide +kernel
  have k_9_1_0_3_3 : checkM2NyO1F4 9 1 0 3 true true false false = false := by decide +kernel
  have k_9_1_0_3_4 : checkM2NyO1F4 9 1 0 3 false false true false = false := by decide +kernel
  have k_9_1_0_3_5 : checkM2NyO1F4 9 1 0 3 true false true false = false := by decide +kernel
  have k_9_1_0_3_6 : checkM2NyO1F4 9 1 0 3 false true true false = false := by decide +kernel
  have k_9_1_0_3_7 : checkM2NyO1F4 9 1 0 3 true true true false = false := by decide +kernel
  have k_9_1_0_3_8 : checkM2NyO1F4 9 1 0 3 false false false true = false := by decide +kernel
  have k_9_1_0_3_9 : checkM2NyO1F4 9 1 0 3 true false false true = false := by decide +kernel
  have k_9_1_0_3_10 : checkM2NyO1F4 9 1 0 3 false true false true = false := by decide +kernel
  have k_9_1_0_3_11 : checkM2NyO1F4 9 1 0 3 true true false true = false := by decide +kernel
  have k_9_1_0_3_12 : checkM2NyO1F4 9 1 0 3 false false true true = false := by decide +kernel
  have k_9_1_0_3_13 : checkM2NyO1F4 9 1 0 3 true false true true = false := by decide +kernel
  have k_9_1_0_3_14 : checkM2NyO1F4 9 1 0 3 false true true true = false := by decide +kernel
  have k_9_1_0_3_15 : checkM2NyO1F4 9 1 0 3 true true true true = false := by decide +kernel
  have k_9_1_0_4_0 : checkM2NyO1F4 9 1 0 4 false false false false = false := by decide +kernel
  have k_9_1_0_4_1 : checkM2NyO1F4 9 1 0 4 true false false false = false := by decide +kernel
  have k_9_1_0_4_2 : checkM2NyO1F4 9 1 0 4 false true false false = false := by decide +kernel
  have k_9_1_0_4_3 : checkM2NyO1F4 9 1 0 4 true true false false = false := by decide +kernel
  have k_9_1_0_4_4 : checkM2NyO1F4 9 1 0 4 false false true false = false := by decide +kernel
  have k_9_1_0_4_5 : checkM2NyO1F4 9 1 0 4 true false true false = false := by decide +kernel
  have k_9_1_0_4_6 : checkM2NyO1F4 9 1 0 4 false true true false = false := by decide +kernel
  have k_9_1_0_4_7 : checkM2NyO1F4 9 1 0 4 true true true false = false := by decide +kernel
  have k_9_1_0_4_8 : checkM2NyO1F4 9 1 0 4 false false false true = false := by decide +kernel
  have k_9_1_0_4_9 : checkM2NyO1F4 9 1 0 4 true false false true = false := by decide +kernel
  have k_9_1_0_4_10 : checkM2NyO1F4 9 1 0 4 false true false true = false := by decide +kernel
  have k_9_1_0_4_11 : checkM2NyO1F4 9 1 0 4 true true false true = false := by decide +kernel
  have k_9_1_0_4_12 : checkM2NyO1F4 9 1 0 4 false false true true = false := by decide +kernel
  have k_9_1_0_4_13 : checkM2NyO1F4 9 1 0 4 true false true true = false := by decide +kernel
  have k_9_1_0_4_14 : checkM2NyO1F4 9 1 0 4 false true true true = false := by decide +kernel
  have k_9_1_0_4_15 : checkM2NyO1F4 9 1 0 4 true true true true = false := by decide +kernel
  have k_9_2_0_2_0 : checkM2NyO1F4 9 2 0 2 false false false false = false := by decide +kernel
  have k_9_2_0_2_1 : checkM2NyO1F4 9 2 0 2 true false false false = false := by decide +kernel
  have k_9_2_0_2_2 : checkM2NyO1F4 9 2 0 2 false true false false = false := by decide +kernel
  have k_9_2_0_2_3 : checkM2NyO1F4 9 2 0 2 true true false false = false := by decide +kernel
  have k_9_2_0_2_4 : checkM2NyO1F4 9 2 0 2 false false true false = false := by decide +kernel
  have k_9_2_0_2_5 : checkM2NyO1F4 9 2 0 2 true false true false = false := by decide +kernel
  have k_9_2_0_2_6 : checkM2NyO1F4 9 2 0 2 false true true false = false := by decide +kernel
  have k_9_2_0_2_7 : checkM2NyO1F4 9 2 0 2 true true true false = false := by decide +kernel
  have k_9_2_0_2_8 : checkM2NyO1F4 9 2 0 2 false false false true = false := by decide +kernel
  have k_9_2_0_2_9 : checkM2NyO1F4 9 2 0 2 true false false true = false := by decide +kernel
  have k_9_2_0_2_10 : checkM2NyO1F4 9 2 0 2 false true false true = false := by decide +kernel
  have k_9_2_0_2_11 : checkM2NyO1F4 9 2 0 2 true true false true = false := by decide +kernel
  have k_9_2_0_2_12 : checkM2NyO1F4 9 2 0 2 false false true true = false := by decide +kernel
  have k_9_2_0_2_13 : checkM2NyO1F4 9 2 0 2 true false true true = false := by decide +kernel
  have k_9_2_0_2_14 : checkM2NyO1F4 9 2 0 2 false true true true = false := by decide +kernel
  have k_9_2_0_2_15 : checkM2NyO1F4 9 2 0 2 true true true true = false := by decide +kernel
  have k_9_2_0_3_0 : checkM2NyO1F4 9 2 0 3 false false false false = false := by decide +kernel
  have k_9_2_0_3_1 : checkM2NyO1F4 9 2 0 3 true false false false = false := by decide +kernel
  have k_9_2_0_3_2 : checkM2NyO1F4 9 2 0 3 false true false false = false := by decide +kernel
  have k_9_2_0_3_3 : checkM2NyO1F4 9 2 0 3 true true false false = false := by decide +kernel
  have k_9_2_0_3_4 : checkM2NyO1F4 9 2 0 3 false false true false = false := by decide +kernel
  have k_9_2_0_3_5 : checkM2NyO1F4 9 2 0 3 true false true false = false := by decide +kernel
  have k_9_2_0_3_6 : checkM2NyO1F4 9 2 0 3 false true true false = false := by decide +kernel
  have k_9_2_0_3_7 : checkM2NyO1F4 9 2 0 3 true true true false = false := by decide +kernel
  have k_9_2_0_3_8 : checkM2NyO1F4 9 2 0 3 false false false true = false := by decide +kernel
  have k_9_2_0_3_9 : checkM2NyO1F4 9 2 0 3 true false false true = false := by decide +kernel
  have k_9_2_0_3_10 : checkM2NyO1F4 9 2 0 3 false true false true = false := by decide +kernel
  have k_9_2_0_3_11 : checkM2NyO1F4 9 2 0 3 true true false true = false := by decide +kernel
  have k_9_2_0_3_12 : checkM2NyO1F4 9 2 0 3 false false true true = false := by decide +kernel
  have k_9_2_0_3_13 : checkM2NyO1F4 9 2 0 3 true false true true = false := by decide +kernel
  have k_9_2_0_3_14 : checkM2NyO1F4 9 2 0 3 false true true true = false := by decide +kernel
  have k_9_2_0_3_15 : checkM2NyO1F4 9 2 0 3 true true true true = false := by decide +kernel
  have k_9_2_0_4_0 : checkM2NyO1F4 9 2 0 4 false false false false = false := by decide +kernel
  have k_9_2_0_4_1 : checkM2NyO1F4 9 2 0 4 true false false false = false := by decide +kernel
  have k_9_2_0_4_2 : checkM2NyO1F4 9 2 0 4 false true false false = false := by decide +kernel
  have k_9_2_0_4_3 : checkM2NyO1F4 9 2 0 4 true true false false = false := by decide +kernel
  have k_9_2_0_4_4 : checkM2NyO1F4 9 2 0 4 false false true false = false := by decide +kernel
  have k_9_2_0_4_5 : checkM2NyO1F4 9 2 0 4 true false true false = false := by decide +kernel
  have k_9_2_0_4_6 : checkM2NyO1F4 9 2 0 4 false true true false = false := by decide +kernel
  have k_9_2_0_4_7 : checkM2NyO1F4 9 2 0 4 true true true false = false := by decide +kernel
  have k_9_2_0_4_8 : checkM2NyO1F4 9 2 0 4 false false false true = false := by decide +kernel
  have k_9_2_0_4_9 : checkM2NyO1F4 9 2 0 4 true false false true = false := by decide +kernel
  have k_9_2_0_4_10 : checkM2NyO1F4 9 2 0 4 false true false true = false := by decide +kernel
  have k_9_2_0_4_11 : checkM2NyO1F4 9 2 0 4 true true false true = false := by decide +kernel
  have k_9_2_0_4_12 : checkM2NyO1F4 9 2 0 4 false false true true = false := by decide +kernel
  have k_9_2_0_4_13 : checkM2NyO1F4 9 2 0 4 true false true true = false := by decide +kernel
  have k_9_2_0_4_14 : checkM2NyO1F4 9 2 0 4 false true true true = false := by decide +kernel
  have k_9_2_0_4_15 : checkM2NyO1F4 9 2 0 4 true true true true = false := by decide +kernel
  exact ⟨k_9_1_0_0, k_9_1_0_5, k_9_1_0_6, k_9_1_1_0, k_9_2_1_0, k_9_2_0_0, k_9_2_0_5, k_9_2_0_6, k_9_1_0_2_0, k_9_1_0_2_1, k_9_1_0_2_2, k_9_1_0_2_3, k_9_1_0_2_4, k_9_1_0_2_5, k_9_1_0_2_6, k_9_1_0_2_7, k_9_1_0_2_8, k_9_1_0_2_9, k_9_1_0_2_10, k_9_1_0_2_11, k_9_1_0_2_12, k_9_1_0_2_13, k_9_1_0_2_14, k_9_1_0_2_15, k_9_1_0_3_0, k_9_1_0_3_1, k_9_1_0_3_2, k_9_1_0_3_3, k_9_1_0_3_4, k_9_1_0_3_5, k_9_1_0_3_6, k_9_1_0_3_7, k_9_1_0_3_8, k_9_1_0_3_9, k_9_1_0_3_10, k_9_1_0_3_11, k_9_1_0_3_12, k_9_1_0_3_13, k_9_1_0_3_14, k_9_1_0_3_15, k_9_1_0_4_0, k_9_1_0_4_1, k_9_1_0_4_2, k_9_1_0_4_3, k_9_1_0_4_4, k_9_1_0_4_5, k_9_1_0_4_6, k_9_1_0_4_7, k_9_1_0_4_8, k_9_1_0_4_9, k_9_1_0_4_10, k_9_1_0_4_11, k_9_1_0_4_12, k_9_1_0_4_13, k_9_1_0_4_14, k_9_1_0_4_15, k_9_2_0_2_0, k_9_2_0_2_1, k_9_2_0_2_2, k_9_2_0_2_3, k_9_2_0_2_4, k_9_2_0_2_5, k_9_2_0_2_6, k_9_2_0_2_7, k_9_2_0_2_8, k_9_2_0_2_9, k_9_2_0_2_10, k_9_2_0_2_11, k_9_2_0_2_12, k_9_2_0_2_13, k_9_2_0_2_14, k_9_2_0_2_15, k_9_2_0_3_0, k_9_2_0_3_1, k_9_2_0_3_2, k_9_2_0_3_3, k_9_2_0_3_4, k_9_2_0_3_5, k_9_2_0_3_6, k_9_2_0_3_7, k_9_2_0_3_8, k_9_2_0_3_9, k_9_2_0_3_10, k_9_2_0_3_11, k_9_2_0_3_12, k_9_2_0_3_13, k_9_2_0_3_14, k_9_2_0_3_15, k_9_2_0_4_0, k_9_2_0_4_1, k_9_2_0_4_2, k_9_2_0_4_3, k_9_2_0_4_4, k_9_2_0_4_5, k_9_2_0_4_6, k_9_2_0_4_7, k_9_2_0_4_8, k_9_2_0_4_9, k_9_2_0_4_10, k_9_2_0_4_11, k_9_2_0_4_12, k_9_2_0_4_13, k_9_2_0_4_14, k_9_2_0_4_15⟩

private theorem k_9_1_0_0 : checkM2NyO1 9 1 0 0 = false := seqChk1.1
private theorem k_9_1_0_5 : checkM2NyO1 9 1 0 5 = false := seqChk1.2.1
private theorem k_9_1_0_6 : checkM2NyO1 9 1 0 6 = false := seqChk1.2.2.1
private theorem k_9_1_1_0 : checkM2NyO1 9 1 1 0 = false := seqChk1.2.2.2.1
private theorem k_9_2_1_0 : checkM2NyO1 9 2 1 0 = false := seqChk1.2.2.2.2.1
private theorem k_9_2_0_0 : checkM2NyO1 9 2 0 0 = false := seqChk1.2.2.2.2.2.1
private theorem k_9_2_0_5 : checkM2NyO1 9 2 0 5 = false := seqChk1.2.2.2.2.2.2.1
private theorem k_9_2_0_6 : checkM2NyO1 9 2 0 6 = false := seqChk1.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_0 : checkM2NyO1F4 9 1 0 2 false false false false = false := seqChk1.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_1 : checkM2NyO1F4 9 1 0 2 true false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_2 : checkM2NyO1F4 9 1 0 2 false true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_3 : checkM2NyO1F4 9 1 0 2 true true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_4 : checkM2NyO1F4 9 1 0 2 false false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_5 : checkM2NyO1F4 9 1 0 2 true false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_6 : checkM2NyO1F4 9 1 0 2 false true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_7 : checkM2NyO1F4 9 1 0 2 true true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_8 : checkM2NyO1F4 9 1 0 2 false false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_9 : checkM2NyO1F4 9 1 0 2 true false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_10 : checkM2NyO1F4 9 1 0 2 false true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_11 : checkM2NyO1F4 9 1 0 2 true true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_12 : checkM2NyO1F4 9 1 0 2 false false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_13 : checkM2NyO1F4 9 1 0 2 true false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_14 : checkM2NyO1F4 9 1 0 2 false true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_2_15 : checkM2NyO1F4 9 1 0 2 true true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_0 : checkM2NyO1F4 9 1 0 3 false false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_1 : checkM2NyO1F4 9 1 0 3 true false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_2 : checkM2NyO1F4 9 1 0 3 false true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_3 : checkM2NyO1F4 9 1 0 3 true true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_4 : checkM2NyO1F4 9 1 0 3 false false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_5 : checkM2NyO1F4 9 1 0 3 true false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_6 : checkM2NyO1F4 9 1 0 3 false true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_7 : checkM2NyO1F4 9 1 0 3 true true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_8 : checkM2NyO1F4 9 1 0 3 false false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_9 : checkM2NyO1F4 9 1 0 3 true false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_10 : checkM2NyO1F4 9 1 0 3 false true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_11 : checkM2NyO1F4 9 1 0 3 true true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_12 : checkM2NyO1F4 9 1 0 3 false false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_13 : checkM2NyO1F4 9 1 0 3 true false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_14 : checkM2NyO1F4 9 1 0 3 false true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_3_15 : checkM2NyO1F4 9 1 0 3 true true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_0 : checkM2NyO1F4 9 1 0 4 false false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_1 : checkM2NyO1F4 9 1 0 4 true false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_2 : checkM2NyO1F4 9 1 0 4 false true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_3 : checkM2NyO1F4 9 1 0 4 true true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_4 : checkM2NyO1F4 9 1 0 4 false false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_5 : checkM2NyO1F4 9 1 0 4 true false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_6 : checkM2NyO1F4 9 1 0 4 false true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_7 : checkM2NyO1F4 9 1 0 4 true true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_8 : checkM2NyO1F4 9 1 0 4 false false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_9 : checkM2NyO1F4 9 1 0 4 true false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_10 : checkM2NyO1F4 9 1 0 4 false true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_11 : checkM2NyO1F4 9 1 0 4 true true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_12 : checkM2NyO1F4 9 1 0 4 false false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_13 : checkM2NyO1F4 9 1 0 4 true false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_14 : checkM2NyO1F4 9 1 0 4 false true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_1_0_4_15 : checkM2NyO1F4 9 1 0 4 true true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_0 : checkM2NyO1F4 9 2 0 2 false false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_1 : checkM2NyO1F4 9 2 0 2 true false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_2 : checkM2NyO1F4 9 2 0 2 false true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_3 : checkM2NyO1F4 9 2 0 2 true true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_4 : checkM2NyO1F4 9 2 0 2 false false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_5 : checkM2NyO1F4 9 2 0 2 true false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_6 : checkM2NyO1F4 9 2 0 2 false true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_7 : checkM2NyO1F4 9 2 0 2 true true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_8 : checkM2NyO1F4 9 2 0 2 false false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_9 : checkM2NyO1F4 9 2 0 2 true false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_10 : checkM2NyO1F4 9 2 0 2 false true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_11 : checkM2NyO1F4 9 2 0 2 true true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_12 : checkM2NyO1F4 9 2 0 2 false false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_13 : checkM2NyO1F4 9 2 0 2 true false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_14 : checkM2NyO1F4 9 2 0 2 false true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_2_15 : checkM2NyO1F4 9 2 0 2 true true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_0 : checkM2NyO1F4 9 2 0 3 false false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_1 : checkM2NyO1F4 9 2 0 3 true false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_2 : checkM2NyO1F4 9 2 0 3 false true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_3 : checkM2NyO1F4 9 2 0 3 true true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_4 : checkM2NyO1F4 9 2 0 3 false false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_5 : checkM2NyO1F4 9 2 0 3 true false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_6 : checkM2NyO1F4 9 2 0 3 false true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_7 : checkM2NyO1F4 9 2 0 3 true true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_8 : checkM2NyO1F4 9 2 0 3 false false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_9 : checkM2NyO1F4 9 2 0 3 true false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_10 : checkM2NyO1F4 9 2 0 3 false true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_11 : checkM2NyO1F4 9 2 0 3 true true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_12 : checkM2NyO1F4 9 2 0 3 false false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_13 : checkM2NyO1F4 9 2 0 3 true false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_14 : checkM2NyO1F4 9 2 0 3 false true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_3_15 : checkM2NyO1F4 9 2 0 3 true true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_0 : checkM2NyO1F4 9 2 0 4 false false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_1 : checkM2NyO1F4 9 2 0 4 true false false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_2 : checkM2NyO1F4 9 2 0 4 false true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_3 : checkM2NyO1F4 9 2 0 4 true true false false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_4 : checkM2NyO1F4 9 2 0 4 false false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_5 : checkM2NyO1F4 9 2 0 4 true false true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_6 : checkM2NyO1F4 9 2 0 4 false true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_7 : checkM2NyO1F4 9 2 0 4 true true true false = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_8 : checkM2NyO1F4 9 2 0 4 false false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_9 : checkM2NyO1F4 9 2 0 4 true false false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_10 : checkM2NyO1F4 9 2 0 4 false true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_11 : checkM2NyO1F4 9 2 0 4 true true false true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_12 : checkM2NyO1F4 9 2 0 4 false false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_13 : checkM2NyO1F4 9 2 0 4 true false true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_14 : checkM2NyO1F4 9 2 0 4 false true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem k_9_2_0_4_15 : checkM2NyO1F4 9 2 0 4 true true true true = false := seqChk1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

private theorem k_8_1_0_2 : checkM2NyO1 8 1 0 2 = false := by
  unfold checkM2NyO1; rw [k_8_1_0_2_0, k_8_1_0_2_1, k_8_1_0_2_2, k_8_1_0_2_3, k_8_1_0_2_4, k_8_1_0_2_5, k_8_1_0_2_6, k_8_1_0_2_7, k_8_1_0_2_8, k_8_1_0_2_9, k_8_1_0_2_10, k_8_1_0_2_11, k_8_1_0_2_12, k_8_1_0_2_13, k_8_1_0_2_14, k_8_1_0_2_15]; rfl
private theorem k_8_1_0_3 : checkM2NyO1 8 1 0 3 = false := by
  unfold checkM2NyO1; rw [k_8_1_0_3_0, k_8_1_0_3_1, k_8_1_0_3_2, k_8_1_0_3_3, k_8_1_0_3_4, k_8_1_0_3_5, k_8_1_0_3_6, k_8_1_0_3_7, k_8_1_0_3_8, k_8_1_0_3_9, k_8_1_0_3_10, k_8_1_0_3_11, k_8_1_0_3_12, k_8_1_0_3_13, k_8_1_0_3_14, k_8_1_0_3_15]; rfl
private theorem k_8_1_0_4 : checkM2NyO1 8 1 0 4 = false := by
  unfold checkM2NyO1; rw [k_8_1_0_4_0, k_8_1_0_4_1, k_8_1_0_4_2, k_8_1_0_4_3, k_8_1_0_4_4, k_8_1_0_4_5, k_8_1_0_4_6, k_8_1_0_4_7, k_8_1_0_4_8, k_8_1_0_4_9, k_8_1_0_4_10, k_8_1_0_4_11, k_8_1_0_4_12, k_8_1_0_4_13, k_8_1_0_4_14, k_8_1_0_4_15]; rfl
private theorem k_8_2_0_2 : checkM2NyO1 8 2 0 2 = false := by
  unfold checkM2NyO1; rw [k_8_2_0_2_0, k_8_2_0_2_1, k_8_2_0_2_2, k_8_2_0_2_3, k_8_2_0_2_4, k_8_2_0_2_5, k_8_2_0_2_6, k_8_2_0_2_7, k_8_2_0_2_8, k_8_2_0_2_9, k_8_2_0_2_10, k_8_2_0_2_11, k_8_2_0_2_12, k_8_2_0_2_13, k_8_2_0_2_14, k_8_2_0_2_15]; rfl
private theorem k_8_2_0_3 : checkM2NyO1 8 2 0 3 = false := by
  unfold checkM2NyO1; rw [k_8_2_0_3_0, k_8_2_0_3_1, k_8_2_0_3_2, k_8_2_0_3_3, k_8_2_0_3_4, k_8_2_0_3_5, k_8_2_0_3_6, k_8_2_0_3_7, k_8_2_0_3_8, k_8_2_0_3_9, k_8_2_0_3_10, k_8_2_0_3_11, k_8_2_0_3_12, k_8_2_0_3_13, k_8_2_0_3_14, k_8_2_0_3_15]; rfl
private theorem k_8_2_0_4 : checkM2NyO1 8 2 0 4 = false := by
  unfold checkM2NyO1; rw [k_8_2_0_4_0, k_8_2_0_4_1, k_8_2_0_4_2, k_8_2_0_4_3, k_8_2_0_4_4, k_8_2_0_4_5, k_8_2_0_4_6, k_8_2_0_4_7, k_8_2_0_4_8, k_8_2_0_4_9, k_8_2_0_4_10, k_8_2_0_4_11, k_8_2_0_4_12, k_8_2_0_4_13, k_8_2_0_4_14, k_8_2_0_4_15]; rfl
theorem m2_8_false : checkM2FastO1 8 = false := by
  unfold checkM2FastO1; rw [k_8_1_0_0, k_8_1_0_2, k_8_1_0_3, k_8_1_0_4, k_8_1_0_5, k_8_1_0_6, k_8_1_1_0, k_8_2_1_0, k_8_2_0_0, k_8_2_0_2, k_8_2_0_3, k_8_2_0_4, k_8_2_0_5, k_8_2_0_6]; rfl

private theorem k_9_1_0_2 : checkM2NyO1 9 1 0 2 = false := by
  unfold checkM2NyO1; rw [k_9_1_0_2_0, k_9_1_0_2_1, k_9_1_0_2_2, k_9_1_0_2_3, k_9_1_0_2_4, k_9_1_0_2_5, k_9_1_0_2_6, k_9_1_0_2_7, k_9_1_0_2_8, k_9_1_0_2_9, k_9_1_0_2_10, k_9_1_0_2_11, k_9_1_0_2_12, k_9_1_0_2_13, k_9_1_0_2_14, k_9_1_0_2_15]; rfl
private theorem k_9_1_0_3 : checkM2NyO1 9 1 0 3 = false := by
  unfold checkM2NyO1; rw [k_9_1_0_3_0, k_9_1_0_3_1, k_9_1_0_3_2, k_9_1_0_3_3, k_9_1_0_3_4, k_9_1_0_3_5, k_9_1_0_3_6, k_9_1_0_3_7, k_9_1_0_3_8, k_9_1_0_3_9, k_9_1_0_3_10, k_9_1_0_3_11, k_9_1_0_3_12, k_9_1_0_3_13, k_9_1_0_3_14, k_9_1_0_3_15]; rfl
private theorem k_9_1_0_4 : checkM2NyO1 9 1 0 4 = false := by
  unfold checkM2NyO1; rw [k_9_1_0_4_0, k_9_1_0_4_1, k_9_1_0_4_2, k_9_1_0_4_3, k_9_1_0_4_4, k_9_1_0_4_5, k_9_1_0_4_6, k_9_1_0_4_7, k_9_1_0_4_8, k_9_1_0_4_9, k_9_1_0_4_10, k_9_1_0_4_11, k_9_1_0_4_12, k_9_1_0_4_13, k_9_1_0_4_14, k_9_1_0_4_15]; rfl
private theorem k_9_2_0_2 : checkM2NyO1 9 2 0 2 = false := by
  unfold checkM2NyO1; rw [k_9_2_0_2_0, k_9_2_0_2_1, k_9_2_0_2_2, k_9_2_0_2_3, k_9_2_0_2_4, k_9_2_0_2_5, k_9_2_0_2_6, k_9_2_0_2_7, k_9_2_0_2_8, k_9_2_0_2_9, k_9_2_0_2_10, k_9_2_0_2_11, k_9_2_0_2_12, k_9_2_0_2_13, k_9_2_0_2_14, k_9_2_0_2_15]; rfl
private theorem k_9_2_0_3 : checkM2NyO1 9 2 0 3 = false := by
  unfold checkM2NyO1; rw [k_9_2_0_3_0, k_9_2_0_3_1, k_9_2_0_3_2, k_9_2_0_3_3, k_9_2_0_3_4, k_9_2_0_3_5, k_9_2_0_3_6, k_9_2_0_3_7, k_9_2_0_3_8, k_9_2_0_3_9, k_9_2_0_3_10, k_9_2_0_3_11, k_9_2_0_3_12, k_9_2_0_3_13, k_9_2_0_3_14, k_9_2_0_3_15]; rfl
private theorem k_9_2_0_4 : checkM2NyO1 9 2 0 4 = false := by
  unfold checkM2NyO1; rw [k_9_2_0_4_0, k_9_2_0_4_1, k_9_2_0_4_2, k_9_2_0_4_3, k_9_2_0_4_4, k_9_2_0_4_5, k_9_2_0_4_6, k_9_2_0_4_7, k_9_2_0_4_8, k_9_2_0_4_9, k_9_2_0_4_10, k_9_2_0_4_11, k_9_2_0_4_12, k_9_2_0_4_13, k_9_2_0_4_14, k_9_2_0_4_15]; rfl
theorem m2_9_false : checkM2FastO1 9 = false := by
  unfold checkM2FastO1; rw [k_9_1_0_0, k_9_1_0_2, k_9_1_0_3, k_9_1_0_4, k_9_1_0_5, k_9_1_0_6, k_9_1_1_0, k_9_2_1_0, k_9_2_0_0, k_9_2_0_2, k_9_2_0_3, k_9_2_0_4, k_9_2_0_5, k_9_2_0_6]; rfl

end SubA1Leaf_H3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H3_R1.H3 :=
  ⟨SubA1Leaf_H3.m2_8_false, SubA1Leaf_H3.m2_9_false⟩
