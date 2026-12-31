import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 4 [532, 1092] [2060, 2308, 2568])
def H2 : Prop := Classical.choose (cover_form_goal 0 4 [532, 1092] [2066, 2306, 2320, 2688, 6148, 6160, 6400])
def H3 : Prop := Classical.choose (cover_form_goal 0 4 [532, 1092] [2096, 2312, 2562, 2624, 2816, 6146, 6152, 6272, 6656])
def H4 : Prop := Classical.choose (cover_form_goal 0 4 [532, 1092] [2128, 2180, 2192, 2592])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [532] [1092])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  have covered : Classical.choose
      (cover_form_goal 0 4 [532, 1092] ([2060, 2308, 2568] ++ [2066, 2306, 2320, 2688, 6148, 6160, 6400] ++ [2096, 2312, 2562, 2624, 2816, 6146, 6152, 6272, 6656] ++ [2128, 2180, 2192, 2592])) := by
    apply (Classical.choose_spec (cover_form_goal 0 4 [532, 1092] ([2060, 2308, 2568] ++ [2066, 2306, 2320, 2688, 6148, 6160, 6400] ++ [2096, 2312, 2562, 2624, 2816, 6146, 6152, 6272, 6656] ++ [2128, 2180, 2192, 2592]))).mpr
    intro m hm ht
    simp only [List.mem_append, or_assoc] at hm
    rcases hm with h1m | h2m | h3m | h4m
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 1092] [2060, 2308, 2568])).mp h1 m h1m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 1092] [2066, 2306, 2320, 2688, 6148, 6160, 6400])).mp h2 m h2m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 1092] [2096, 2312, 2562, 2624, 2816, 6146, 6152, 6272, 6656])).mp h3 m h3m ht
    · exact (Classical.choose_spec (cover_form_goal 0 4 [532, 1092] [2128, 2180, 2192, 2592])).mp h4 m h4m ht
  have certified := from_cover_form_goal 0 4 [532, 1092] ([2060, 2308, 2568] ++ [2066, 2306, 2320, 2688, 6148, 6160, 6400] ++ [2096, 2312, 2562, 2624, 2816, 6146, 6152, 6272, 6656] ++ [2128, 2180, 2192, 2592])
    [4, 4, 10, 10, 10, 0, 0, 10, 0, 10, 10, 0, 0, 0, 10, 0, 0, 0, 0, 10, 10, 0, 0, 0, 0, 0, 0, 10, 10, 10, 10, 10, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 10, 10, 0, 0, 0, 10] (by decide +kernel) covered
  exact (Classical.choose_spec (branch_form_goal 0 5 [532, 1092])).mp certified ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H2_R1_H2_R1_H1_R1
