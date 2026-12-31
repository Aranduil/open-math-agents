import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [524, 560] [2084, 2308, 2320])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [524, 560] [2068, 2180, 3200, 3328, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [524, 560] [1090, 1282, 3080])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [524, 560] [1216, 2120, 3074, 3076, 6148, 6208, 7168])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1.H4 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1090, 1216, 1282, 2068, 2084, 2120, 2180, 2308, 2320, 3074, 3076, 3080, 3200, 3328, 6148, 6160, 6208, 6400, 7168])).mpr
  intro m hm ht
  have hparts : ([1090, 1216, 1282, 2068, 2084, 2120, 2180, 2308, 2320, 3074, 3076, 3080, 3200, 3328, 6148, 6160, 6208, 6400, 7168] : List Nat).all (fun m => ([2084, 2308, 2320] ++ [2068, 2180, 3200, 3328, 6160, 6400] ++ [1090, 1282, 3080] ++ [1216, 2120, 3074, 3076, 6148, 6208, 7168]).contains m) = true := by decide +kernel
  have hx := List.contains_iff_mem.mp (List.all_eq_true.mp hparts m hm)
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h1m | h2m | h3m | h4m
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [2084, 2308, 2320])).mp h1 m h1m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [2068, 2180, 3200, 3328, 6160, 6400])).mp h2 m h2m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1090, 1282, 3080])).mp h3 m h3m ht
  · exact (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1216, 2120, 3074, 3076, 6148, 6208, 7168])).mp h4 m h4m ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1
