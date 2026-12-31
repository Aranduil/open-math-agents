import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxHeartbeats 0 in
private def c9_0 : checkFast 4 1 9 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_1 : checkFast 4 1 9 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c9_2 : checkFast 4 1 9 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_0 : checkFast 4 1 10 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_1 : checkFast 4 1 10 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c10_2 : checkFast 4 1 10 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_0 : checkFast 4 1 11 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_1 : checkFast 4 1 11 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c11_2 : checkFast 4 1 11 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_0 : checkFast 4 1 12 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_1 : checkFast 4 1 12 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c12_2 : checkFast 4 1 12 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_0 : checkFast 4 1 13 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_1 : checkFast 4 1 13 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c13_2 : checkFast 4 1 13 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_0 : checkFast 4 1 14 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_1 : checkFast 4 1 14 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c14_2 : checkFast 4 1 14 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_0 : checkFast 4 1 15 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_1 : checkFast 4 1 15 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c15_2 : checkFast 4 1 15 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_0 : checkFast 4 1 16 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_1 : checkFast 4 1 16 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c16_2 : checkFast 4 1 16 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_0 : checkFast 4 1 17 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_1 : checkFast 4 1 17 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c17_2 : checkFast 4 1 17 1 44 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1.H2 := by
  intro b _ _ h i _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | _ : i < 22 ∨ 22 ≤ i ∧ i < 44 ∨ 44 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c9_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c9_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c10_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c11_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c12_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c13_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c14_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c15_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c16_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c17_2 <;> (first | omega | with_reducible exact h))
