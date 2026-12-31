import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2114])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2308])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2368])

theorem main : H1 → H2 → H3 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2.H4 := by
  intro h1 h2 h3
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2114, 2308, 2368])).mpr
  intro x hx ht
  have hx' : x ∈ ([2114] ++ [2308] ++ [2368] : List Nat) := hx
  simp only [List.mem_append,or_assoc] at hx'
  rcases hx' with hx | hx | hx
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2114])).mp h1 x hx ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2308])).mp h2 x hx ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2368])).mp h3 x hx ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1

/-! Erdős 19 degree-five star branch. -/
