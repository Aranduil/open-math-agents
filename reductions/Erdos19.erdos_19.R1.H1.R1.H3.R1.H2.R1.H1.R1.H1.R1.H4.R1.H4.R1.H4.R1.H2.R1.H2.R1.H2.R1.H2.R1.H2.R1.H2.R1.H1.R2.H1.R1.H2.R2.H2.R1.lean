import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [52] [704])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2336])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2816])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [52] [6208])

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2.H2 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [704, 2336, 2816, 6208])).mpr
  intro m hm ht
  have hlist : ([704] ++ [2336] ++ [2816] ++ [6208] : List Nat).contains m = true := by
    have hcheck : ([704, 2336, 2816, 6208] : List Nat).all (fun x => ([704] ++ [2336] ++ [2816] ++ [6208] : List Nat).contains x) = true := by
      decide +kernel
    exact List.all_eq_true.mp hcheck m hm
  have hmem := List.contains_iff_mem.mp hlist
  simp only [List.mem_append,or_assoc] at hmem
  rcases hmem with hm1 | hm2 | hm3 | hm4
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [704])).mp h1 m hm1 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2336])).mp h2 m hm2 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2816])).mp h3 m hm3 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [6208])).mp h4 m hm4 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1

/-! Erdős 19 degree-five star branch. -/
