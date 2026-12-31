import OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxHeartbeats 0 in
private def c20_0 : checkFast 4 0 20 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_1 : checkFast 4 0 20 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c20_2 : checkFast 4 0 20 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c21_0 : checkFast 4 0 21 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c21_1 : checkFast 4 0 21 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c21_2 : checkFast 4 0 21 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c22_0 : checkFast 4 0 22 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c22_1 : checkFast 4 0 22 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c22_2 : checkFast 4 0 22 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c23_0 : checkFast 4 0 23 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c23_1 : checkFast 4 0 23 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c23_2 : checkFast 4 0 23 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c24_0 : checkFast 4 0 24 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c24_1 : checkFast 4 0 24 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c24_2 : checkFast 4 0 24 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c25_0 : checkFast 4 0 25 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c25_1 : checkFast 4 0 25 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c25_2 : checkFast 4 0 25 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c26_0 : checkFast 4 0 26 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c26_1 : checkFast 4 0 26 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c26_2 : checkFast 4 0 26 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c27_0 : checkFast 4 0 27 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c27_1 : checkFast 4 0 27 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c27_2 : checkFast 4 0 27 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c28_0 : checkFast 4 0 28 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c28_1 : checkFast 4 0 28 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c28_2 : checkFast 4 0 28 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c29_0 : checkFast 4 0 29 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c29_1 : checkFast 4 0 29 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c29_2 : checkFast 4 0 29 1 44 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R2_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1.H3 := by
  intro b _ _ h i _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | _ : i < 22 ∨ 22 ≤ i ∧ i < 44 ∨ 44 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c20_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c20_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c21_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c21_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c21_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c22_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c22_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c22_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c23_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c23_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c23_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c24_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c24_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c24_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c25_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c25_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c25_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c26_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c26_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c26_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c27_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c27_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c27_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c28_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c28_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c28_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c29_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c29_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c29_2 <;> (first | omega | with_reducible exact h))
