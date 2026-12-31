import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxHeartbeats 0 in
private def c18_0 : checkFast 4 1 18 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c18_1 : checkFast 4 1 18 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c18_2 : checkFast 4 1 18 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_0 : checkFast 4 1 19 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_1 : checkFast 4 1 19 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c19_2 : checkFast 4 1 19 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_0 : checkFast 4 1 20 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_1 : checkFast 4 1 20 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_2 : checkFast 4 1 20 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c21_0 : checkFast 4 1 21 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c21_1 : checkFast 4 1 21 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c21_2 : checkFast 4 1 21 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c22_0 : checkFast 4 1 22 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c22_1 : checkFast 4 1 22 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c22_2 : checkFast 4 1 22 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c23_0 : checkFast 4 1 23 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c23_1 : checkFast 4 1 23 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c23_2 : checkFast 4 1 23 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c24_0 : checkFast 4 1 24 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c24_1 : checkFast 4 1 24 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c24_2 : checkFast 4 1 24 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c25_0 : checkFast 4 1 25 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c25_1 : checkFast 4 1 25 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c25_2 : checkFast 4 1 25 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c26_0 : checkFast 4 1 26 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c26_1 : checkFast 4 1 26 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c26_2 : checkFast 4 1 26 1 44 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H4_R1.H3 := by
  intro b _ _ h i _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | _ : i < 22 ∨ 22 ≤ i ∧ i < 44 ∨ 44 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c18_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c18_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c18_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c19_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c21_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c21_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c21_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c22_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c22_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c22_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c23_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c23_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c23_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c24_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c24_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c24_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c25_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c25_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c25_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c26_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c26_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c26_2 <;> (first | omega | with_reducible exact h))
