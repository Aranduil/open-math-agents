import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2060])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2564])

theorem main : H1 → H2 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2.H3 := by
  intro h1 h2
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2060, 2564])).mpr
  intro m hm ht
  have hlist : ([2060] ++ [2564] : List Nat).contains m = true := by
    have hcheck : ([2060, 2564] : List Nat).all (fun x => ([2060] ++ [2564] : List Nat).contains x) = true := by
      decide +kernel
    exact List.all_eq_true.mp hcheck m hm
  have hmem := List.contains_iff_mem.mp hlist
  simp only [List.mem_append,or_assoc] at hmem
  rcases hmem with hm1 | hm2
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2060])).mp h1 m hm1 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2564])).mp h2 m hm2 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1

/-! Erdős 19 degree-five star branch. -/
