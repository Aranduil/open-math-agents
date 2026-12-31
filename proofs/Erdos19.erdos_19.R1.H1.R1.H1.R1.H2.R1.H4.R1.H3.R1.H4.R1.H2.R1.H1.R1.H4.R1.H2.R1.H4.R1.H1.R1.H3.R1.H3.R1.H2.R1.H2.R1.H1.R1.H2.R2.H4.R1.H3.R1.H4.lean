import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1


open private C00NineProof_NinePotentialEnumerate.checkFast C00NineProof_NinePotentialEnumerate.allRawCores C00NineProof_NinePotentialEnumerate.checkWindow
  from OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2
open C00NineProof_NinePotentialEnumerate (checkFast allRawCores checkWindow checkFast_implies_window checkFast_of_range)

set_option maxHeartbeats 0 in
private def c30_0 : checkFast 4 0 30 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c30_1 : checkFast 4 0 30 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c30_2 : checkFast 4 0 30 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c31_0 : checkFast 4 0 31 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c31_1 : checkFast 4 0 31 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c31_2 : checkFast 4 0 31 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c32_0 : checkFast 4 0 32 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c32_1 : checkFast 4 0 32 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c32_2 : checkFast 4 0 32 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c33_0 : checkFast 4 0 33 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c33_1 : checkFast 4 0 33 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c33_2 : checkFast 4 0 33 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c34_0 : checkFast 4 0 34 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c34_1 : checkFast 4 0 34 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c34_2 : checkFast 4 0 34 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c35_0 : checkFast 4 0 35 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c35_1 : checkFast 4 0 35 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c35_2 : checkFast 4 0 35 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c36_0 : checkFast 4 0 36 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c36_1 : checkFast 4 0 36 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c36_2 : checkFast 4 0 36 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c37_0 : checkFast 4 0 37 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c37_1 : checkFast 4 0 37 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c37_2 : checkFast 4 0 37 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c38_0 : checkFast 4 0 38 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c38_1 : checkFast 4 0 38 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c38_2 : checkFast 4 0 38 1 44 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c39_0 : checkFast 4 0 39 1 0 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c39_1 : checkFast 4 0 39 1 22 22 = true := by decide +kernel
set_option maxHeartbeats 0 in
private def c39_2 : checkFast 4 0 39 1 44 11 = true := by decide +kernel

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H1_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R2_H4_R1_H3_R1.H4 := by
  intro b _ _ h i _
  interval_cases b <;>
  obtain _ | ⟨_, _⟩ | _ : i < 22 ∨ 22 ≤ i ∧ i < 44 ∨ 44 ≤ i := (by omega) <;>
  first | (apply checkFast_of_range c30_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c30_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c30_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c31_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c31_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c31_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c32_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c32_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c32_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c33_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c33_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c33_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c34_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c34_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c34_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c35_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c35_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c35_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c36_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c36_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c36_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c37_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c37_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c37_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c38_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c38_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c38_2 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c39_0 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c39_1 <;> (first | omega | with_reducible exact h)) | (apply checkFast_of_range c39_2 <;> (first | omega | with_reducible exact h))
