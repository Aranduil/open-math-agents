import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [524, 592] [2068, 2312, 2688])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [524, 592] [1042, 2240, 3074, 3104])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [524, 592] [1072, 1312])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [524, 592] [1284, 2116, 3328, 6146, 6148, 6152, 6160, 6208, 6400])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1042, 1072, 1284, 1312, 2068, 2116, 2240, 2312, 2688, 3074, 3104, 3328, 6146, 6148, 6152, 6160, 6208, 6400])).mpr
  intro m hm ht
  have hparts : ([1042, 1072, 1284, 1312, 2068, 2116, 2240, 2312, 2688, 3074, 3104, 3328, 6146, 6148, 6152, 6160, 6208, 6400] : List Nat).all (fun m => ([2068, 2312, 2688] ++ [1042, 2240, 3074, 3104] ++ [1072, 1312] ++ [1284, 2116, 3328, 6146, 6148, 6152, 6160, 6208, 6400]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [2068, 2312, 2688])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1042, 2240, 3074, 3104])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1072, 1312])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1284, 2116, 3328, 6146, 6148, 6152, 6160, 6208, 6400])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1
