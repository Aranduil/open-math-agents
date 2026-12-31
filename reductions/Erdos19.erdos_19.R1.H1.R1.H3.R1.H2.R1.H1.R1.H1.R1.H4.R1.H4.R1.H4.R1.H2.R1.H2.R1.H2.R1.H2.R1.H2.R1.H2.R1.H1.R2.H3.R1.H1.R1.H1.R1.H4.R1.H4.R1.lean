import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H4_R1

/-! Verify one part of the outside-star certificate. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [84, 524] [530])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [84, 524] [1296])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [84, 524] [2562])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H4_R1.H4 := by
  intro h1 h2 h3
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [530, 1296, 2562])).mpr
  intro m hm ht
  have hparts : ([530, 1296, 2562] : List Nat).all (fun m => ([530] ++ [1296] ++ [2562]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m
  · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [530])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [1296])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [2562])).mp h3 m h3m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
