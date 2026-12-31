import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H3_R1

def H1 : Prop := Classical.choose (cover_form_goal 0 5 [52] [770])
def H2 : Prop := Classical.choose (cover_form_goal 0 5 [52] [2592])
def H3 : Prop := Classical.choose (cover_form_goal 0 5 [52] [6146])
def H4 : Prop := Classical.choose (cover_form_goal 0 5 [52] [6272])

theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2.H3 := by
  intro h1 h2 h3 h4
  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [770, 2592, 6146, 6272])).mpr
  intro m hm ht
  have hlist : ([770] ++ [2592] ++ [6146] ++ [6272] : List Nat).contains m = true := by
    have hcheck : ([770, 2592, 6146, 6272] : List Nat).all (fun x => ([770] ++ [2592] ++ [6146] ++ [6272] : List Nat).contains x) = true := by
      decide +kernel
    exact List.all_eq_true.mp hcheck m hm
  have hmem := List.contains_iff_mem.mp hlist
  simp only [List.mem_append,or_assoc] at hmem
  rcases hmem with hm1 | hm2 | hm3 | hm4
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [770])).mp h1 m hm1 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [2592])).mp h2 m hm2 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [6146])).mp h3 m hm3 ht
  · exact (Classical.choose_spec (cover_form_goal 0 5 [52] [6272])).mp h4 m hm4 ht

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H3_R1

/-! Erdős 19 degree-five star branch. -/
