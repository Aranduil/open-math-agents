import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1

private def keys1 : List (List Nat) := [[52, 2564, 3104, 4624], [52, 2564, 3104, 4640], [52, 2564, 3104, 4672], [52, 2564, 3104, 4736], [52, 2564, 3104, 4864], [52, 2564, 3104, 5124], [52, 2564, 3104, 5136], [52, 2564, 3104, 5184], [52, 2564, 3104, 5248], [52, 2564, 3104, 5376], [52, 2564, 3104, 6146], [52, 2564, 3104, 6152], [52, 2564, 3104, 6160], [52, 2564, 3104, 6208], [52, 2564, 3104, 6272], [52, 2564, 3104, 6400], [52, 2564, 4624, 6146], [52, 2564, 4624, 6176], [52, 2564, 4624, 6208], [52, 2564, 4624, 6272], [52, 2564, 4624, 6400], [52, 2564, 4624, 7168], [52, 2564, 4736, 5152], [52, 2564, 4736, 5184], [52, 2564, 4736, 5376], [52, 2564, 4736, 6146], [52, 2564, 4736, 6152], [52, 2564, 4736, 6160], [52, 2564, 4736, 6176], [52, 2564, 4736, 6208], [52, 2564, 4736, 6400], [52, 2564, 4736, 7168], [52, 2564, 5184, 6146], [52, 2564, 5184, 6152], [52, 2564, 5184, 6160], [52, 2564, 5184, 6176], [52, 2564, 5184, 6272], [52, 2564, 5184, 6400]]
private def keys2 : List (List Nat) := [[52, 2564, 3136, 4624], [52, 2564, 3136, 4640], [52, 2564, 3136, 4672], [52, 2564, 3136, 4736], [52, 2564, 3136, 4864], [52, 2564, 3136, 5124], [52, 2564, 3136, 5136], [52, 2564, 3136, 5152], [52, 2564, 3136, 5248], [52, 2564, 3136, 5376], [52, 2564, 3136, 6146], [52, 2564, 3136, 6152], [52, 2564, 3136, 6160], [52, 2564, 3136, 6176], [52, 2564, 3136, 6272], [52, 2564, 3136, 6400], [52, 2564, 4672, 5152], [52, 2564, 4672, 5248], [52, 2564, 4672, 5376], [52, 2564, 4672, 6146], [52, 2564, 4672, 6152], [52, 2564, 4672, 6160], [52, 2564, 4672, 6176], [52, 2564, 4672, 6272], [52, 2564, 4672, 6400], [52, 2564, 4672, 7168], [52, 2564, 5124, 6146], [52, 2564, 5124, 6152], [52, 2564, 5124, 6160], [52, 2564, 5124, 6176], [52, 2564, 5124, 6208], [52, 2564, 5124, 6272], [52, 2564, 5124, 6400], [52, 2564, 5248, 6146], [52, 2564, 5248, 6152], [52, 2564, 5248, 6160], [52, 2564, 5248, 6176], [52, 2564, 5248, 6208], [52, 2564, 5248, 6400]]
private def keys3 : List (List Nat) := [[52, 2564, 3200, 4624], [52, 2564, 3200, 4640], [52, 2564, 3200, 4672], [52, 2564, 3200, 4736], [52, 2564, 3200, 4864], [52, 2564, 3200, 5124], [52, 2564, 3200, 5136], [52, 2564, 3200, 5152], [52, 2564, 3200, 5184], [52, 2564, 3200, 5376], [52, 2564, 3200, 6146], [52, 2564, 3200, 6152], [52, 2564, 3200, 6160], [52, 2564, 3200, 6176], [52, 2564, 3200, 6208], [52, 2564, 3200, 6400], [52, 2564, 4640, 5184], [52, 2564, 4640, 5248], [52, 2564, 4640, 5376], [52, 2564, 4640, 6146], [52, 2564, 4640, 6152], [52, 2564, 4640, 6160], [52, 2564, 4640, 6208], [52, 2564, 4640, 6272], [52, 2564, 4640, 6400], [52, 2564, 4640, 7168], [52, 2564, 4864, 5152], [52, 2564, 4864, 5184], [52, 2564, 4864, 5248], [52, 2564, 4864, 6146], [52, 2564, 4864, 6152], [52, 2564, 4864, 6160], [52, 2564, 4864, 6176], [52, 2564, 4864, 6208], [52, 2564, 4864, 6272], [52, 2564, 4864, 7168], [52, 2564, 5136, 6146], [52, 2564, 5136, 6176], [52, 2564, 5136, 6208], [52, 2564, 5136, 6272], [52, 2564, 5136, 6400]]
private def keys4 : List (List Nat) := [[52, 2564, 3088, 4624], [52, 2564, 3088, 4640], [52, 2564, 3088, 4672], [52, 2564, 3088, 4736], [52, 2564, 3088, 4864], [52, 2564, 3088, 6146], [52, 2564, 3088, 6176], [52, 2564, 3088, 6208], [52, 2564, 3088, 6272], [52, 2564, 3088, 6400], [52, 2564, 3328, 4624], [52, 2564, 3328, 4640], [52, 2564, 3328, 4672], [52, 2564, 3328, 4736], [52, 2564, 3328, 4864], [52, 2564, 3328, 5124], [52, 2564, 3328, 5136], [52, 2564, 3328, 5152], [52, 2564, 3328, 5184], [52, 2564, 3328, 5248], [52, 2564, 3328, 6146], [52, 2564, 3328, 6152], [52, 2564, 3328, 6160], [52, 2564, 3328, 6176], [52, 2564, 3328, 6208], [52, 2564, 3328, 6272], [52, 2564, 5152, 6146], [52, 2564, 5152, 6152], [52, 2564, 5152, 6160], [52, 2564, 5152, 6208], [52, 2564, 5152, 6272], [52, 2564, 5152, 6400], [52, 2564, 5376, 6146], [52, 2564, 5376, 6152], [52, 2564, 5376, 6160], [52, 2564, 5376, 6176], [52, 2564, 5376, 6208], [52, 2564, 5376, 6272]]

private def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
private def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
private def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
private def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1.H2 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2564])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2564])).mp
    (from_cover_form_goal 0 4 [52,2564] [3088, 3104, 3136, 3200, 3328, 4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6208, 6272, 6400, 7168] [2, 26, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 0, 0, 0, 0, 0, 3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2564] [3088, 3104, 3136, 3200, 3328, 4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6208, 6272, 6400, 7168])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,3088])).mp
      (from_cover_form_goal 0 3 [52,2564,3088] [4624, 4640, 4672, 4736, 4864, 6146, 6176, 6208, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 0, 0, 0, 0, 0, 3, 26, 26, 26, 26, 26, 26, 0, 26, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,3088] [4624, 4640, 4672, 4736, 4864, 6146, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4624, 4640, 4672, 4736, 4864, 6146, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys4.contains [52,2564,3088,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,3088,a])).mp
      (h4 [52,2564,3088,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,3104])).mp
      (from_cover_form_goal 0 3 [52,2564,3104] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 0, 0, 0, 0, 0, 3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,3104] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4624, 4640, 4672, 4736, 4864, 5124, 5136, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys1.contains [52,2564,3104,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,3104,a])).mp
      (h1 [52,2564,3104,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,3136])).mp
      (from_cover_form_goal 0 3 [52,2564,3136] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 0, 0, 0, 0, 0, 3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,3136] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2564,3136,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,3136,a])).mp
      (h2 [52,2564,3136,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,3200])).mp
      (from_cover_form_goal 0 3 [52,2564,3200] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5376, 6146, 6152, 6160, 6176, 6208, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 0, 0, 0, 0, 0, 3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,3200] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5376, 6146, 6152, 6160, 6176, 6208, 6400])).mpr
    intro a ha ht
    have hkeys : ([4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5376, 6146, 6152, 6160, 6176, 6208, 6400] : List Nat).all (fun x =>
        keys3.contains [52,2564,3200,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,3200,a])).mp
      (h3 [52,2564,3200,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,3328])).mp
      (from_cover_form_goal 0 3 [52,2564,3328] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 6146, 6152, 6160, 6176, 6208, 6272] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 25, 0, 0, 0, 0, 0, 3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,3328] [4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 6146, 6152, 6160, 6176, 6208, 6272])).mpr
    intro a ha ht
    have hkeys : ([4624, 4640, 4672, 4736, 4864, 5124, 5136, 5152, 5184, 5248, 6146, 6152, 6160, 6176, 6208, 6272] : List Nat).all (fun x =>
        keys4.contains [52,2564,3328,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,3328,a])).mp
      (h4 [52,2564,3328,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,4624])).mp
      (from_cover_form_goal 0 3 [52,2564,4624] [6146, 6176, 6208, 6272, 6400, 7168] [3, 3, 25, 25, 25, 25, 25, 0, 25, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,4624] [6146, 6176, 6208, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([6146, 6176, 6208, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2564,4624,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,4624,a])).mp
      (h1 [52,2564,4624,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,4640])).mp
      (from_cover_form_goal 0 3 [52,2564,4640] [5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 7168] [3, 3, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,4640] [5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2564,4640,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,4640,a])).mp
      (h3 [52,2564,4640,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,4672])).mp
      (from_cover_form_goal 0 3 [52,2564,4672] [5152, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 6400, 7168] [3, 3, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,4672] [5152, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5152, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2564,4672,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,4672,a])).mp
      (h2 [52,2564,4672,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,4736])).mp
      (from_cover_form_goal 0 3 [52,2564,4736] [5152, 5184, 5376, 6146, 6152, 6160, 6176, 6208, 6400, 7168] [3, 3, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,4736] [5152, 5184, 5376, 6146, 6152, 6160, 6176, 6208, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5152, 5184, 5376, 6146, 6152, 6160, 6176, 6208, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2564,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,4736,a])).mp
      (h1 [52,2564,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,4864])).mp
      (from_cover_form_goal 0 3 [52,2564,4864] [5152, 5184, 5248, 6146, 6152, 6160, 6176, 6208, 6272, 7168] [3, 3, 27, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,4864] [5152, 5184, 5248, 6146, 6152, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5152, 5184, 5248, 6146, 6152, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2564,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,4864,a])).mp
      (h3 [52,2564,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,5124])).mp
      (from_cover_form_goal 0 3 [52,2564,5124] [6146, 6152, 6160, 6176, 6208, 6272, 6400] [0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,5124] [6146, 6152, 6160, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6152, 6160, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2564,5124,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,5124,a])).mp
      (h2 [52,2564,5124,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,5136])).mp
      (from_cover_form_goal 0 3 [52,2564,5136] [6146, 6176, 6208, 6272, 6400] [0, 27, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,5136] [6146, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys3.contains [52,2564,5136,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,5136,a])).mp
      (h3 [52,2564,5136,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,5152])).mp
      (from_cover_form_goal 0 3 [52,2564,5152] [6146, 6152, 6160, 6208, 6272, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,5152] [6146, 6152, 6160, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6152, 6160, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys4.contains [52,2564,5152,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,5152,a])).mp
      (h4 [52,2564,5152,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,5184])).mp
      (from_cover_form_goal 0 3 [52,2564,5184] [6146, 6152, 6160, 6176, 6272, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,5184] [6146, 6152, 6160, 6176, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6152, 6160, 6176, 6272, 6400] : List Nat).all (fun x =>
        keys1.contains [52,2564,5184,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,5184,a])).mp
      (h1 [52,2564,5184,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,5248])).mp
      (from_cover_form_goal 0 3 [52,2564,5248] [6146, 6152, 6160, 6176, 6208, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,5248] [6146, 6152, 6160, 6176, 6208, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6152, 6160, 6176, 6208, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2564,5248,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,5248,a])).mp
      (h2 [52,2564,5248,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,5376])).mp
      (from_cover_form_goal 0 3 [52,2564,5376] [6146, 6152, 6160, 6176, 6208, 6272] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,5376] [6146, 6152, 6160, 6176, 6208, 6272])).mpr
    intro a ha ht
    have hkeys : ([6146, 6152, 6160, 6176, 6208, 6272] : List Nat).all (fun x =>
        keys4.contains [52,2564,5376,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2564,5376,a])).mp
      (h4 [52,2564,5376,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6146])).mp
      (from_cover_form_goal 0 3 [52,2564,6146] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6146] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6152])).mp
      (from_cover_form_goal 0 3 [52,2564,6152] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6152] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6160])).mp
      (from_cover_form_goal 0 3 [52,2564,6160] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6160] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6176])).mp
      (from_cover_form_goal 0 3 [52,2564,6176] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6176] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6208])).mp
      (from_cover_form_goal 0 3 [52,2564,6208] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6208] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6272])).mp
      (from_cover_form_goal 0 3 [52,2564,6272] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6272] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,6400])).mp
      (from_cover_form_goal 0 3 [52,2564,6400] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,6400] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2564,7168])).mp
      (from_cover_form_goal 0 3 [52,2564,7168] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2564,7168] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1

namespace RangeProof1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2564_3104_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 24,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_4624


namespace E19OutsideThreePart52_2564_3104_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_4640


namespace E19OutsideThreePart52_2564_3104_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_4672


namespace E19OutsideThreePart52_2564_3104_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_4736


namespace E19OutsideThreePart52_2564_3104_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_4864


namespace E19OutsideThreePart52_2564_3104_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_5124


namespace E19OutsideThreePart52_2564_3104_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_5136


namespace E19OutsideThreePart52_2564_3104_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_5184


namespace E19OutsideThreePart52_2564_3104_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_5248


namespace E19OutsideThreePart52_2564_3104_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_5376


namespace E19OutsideThreePart52_2564_3104_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_6146


namespace E19OutsideThreePart52_2564_3104_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_6152


namespace E19OutsideThreePart52_2564_3104_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_6160


namespace E19OutsideThreePart52_2564_3104_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_6208


namespace E19OutsideThreePart52_2564_3104_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_6272


namespace E19OutsideThreePart52_2564_3104_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3104, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3104, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3104_6400


namespace E19OutsideThreePart52_2564_4624_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4624, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4624, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4624_6146


namespace E19OutsideThreePart52_2564_4624_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4624, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4624, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4624_6176


namespace E19OutsideThreePart52_2564_4624_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4624, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4624, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4624_6208


namespace E19OutsideThreePart52_2564_4624_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4624, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4624, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4624_6272


namespace E19OutsideThreePart52_2564_4624_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4624, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4624, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4624_6400


namespace E19OutsideThreePart52_2564_4624_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4624, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4624, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4624_7168


namespace E19OutsideThreePart52_2564_4736_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_5152


namespace E19OutsideThreePart52_2564_4736_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_5184


namespace E19OutsideThreePart52_2564_4736_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_5376


namespace E19OutsideThreePart52_2564_4736_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_6146


namespace E19OutsideThreePart52_2564_4736_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_6152


namespace E19OutsideThreePart52_2564_4736_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_6160


namespace E19OutsideThreePart52_2564_4736_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_6176


namespace E19OutsideThreePart52_2564_4736_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_6208


namespace E19OutsideThreePart52_2564_4736_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_6400


namespace E19OutsideThreePart52_2564_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4736_7168


namespace E19OutsideThreePart52_2564_5184_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5184, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5184, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5184_6146


namespace E19OutsideThreePart52_2564_5184_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5184, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5184, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5184_6152


namespace E19OutsideThreePart52_2564_5184_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5184, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5184, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5184_6160


namespace E19OutsideThreePart52_2564_5184_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5184, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5184, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5184_6176


namespace E19OutsideThreePart52_2564_5184_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5184, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5184, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5184_6272


namespace E19OutsideThreePart52_2564_5184_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5184, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5184, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5184_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1.H1 := by
  intro xs hx
  change xs ∈ [[52, 2564, 3104, 4624], [52, 2564, 3104, 4640], [52, 2564, 3104, 4672], [52, 2564, 3104, 4736], [52, 2564, 3104, 4864], [52, 2564, 3104, 5124], [52, 2564, 3104, 5136], [52, 2564, 3104, 5184], [52, 2564, 3104, 5248], [52, 2564, 3104, 5376], [52, 2564, 3104, 6146], [52, 2564, 3104, 6152], [52, 2564, 3104, 6160], [52, 2564, 3104, 6208], [52, 2564, 3104, 6272], [52, 2564, 3104, 6400], [52, 2564, 4624, 6146], [52, 2564, 4624, 6176], [52, 2564, 4624, 6208], [52, 2564, 4624, 6272], [52, 2564, 4624, 6400], [52, 2564, 4624, 7168], [52, 2564, 4736, 5152], [52, 2564, 4736, 5184], [52, 2564, 4736, 5376], [52, 2564, 4736, 6146], [52, 2564, 4736, 6152], [52, 2564, 4736, 6160], [52, 2564, 4736, 6176], [52, 2564, 4736, 6208], [52, 2564, 4736, 6400], [52, 2564, 4736, 7168], [52, 2564, 5184, 6146], [52, 2564, 5184, 6152], [52, 2564, 5184, 6160], [52, 2564, 5184, 6176], [52, 2564, 5184, 6272], [52, 2564, 5184, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2564_3104_4624.close
  · exact E19OutsideThreePart52_2564_3104_4640.close
  · exact E19OutsideThreePart52_2564_3104_4672.close
  · exact E19OutsideThreePart52_2564_3104_4736.close
  · exact E19OutsideThreePart52_2564_3104_4864.close
  · exact E19OutsideThreePart52_2564_3104_5124.close
  · exact E19OutsideThreePart52_2564_3104_5136.close
  · exact E19OutsideThreePart52_2564_3104_5184.close
  · exact E19OutsideThreePart52_2564_3104_5248.close
  · exact E19OutsideThreePart52_2564_3104_5376.close
  · exact E19OutsideThreePart52_2564_3104_6146.close
  · exact E19OutsideThreePart52_2564_3104_6152.close
  · exact E19OutsideThreePart52_2564_3104_6160.close
  · exact E19OutsideThreePart52_2564_3104_6208.close
  · exact E19OutsideThreePart52_2564_3104_6272.close
  · exact E19OutsideThreePart52_2564_3104_6400.close
  · exact E19OutsideThreePart52_2564_4624_6146.close
  · exact E19OutsideThreePart52_2564_4624_6176.close
  · exact E19OutsideThreePart52_2564_4624_6208.close
  · exact E19OutsideThreePart52_2564_4624_6272.close
  · exact E19OutsideThreePart52_2564_4624_6400.close
  · exact E19OutsideThreePart52_2564_4624_7168.close
  · exact E19OutsideThreePart52_2564_4736_5152.close
  · exact E19OutsideThreePart52_2564_4736_5184.close
  · exact E19OutsideThreePart52_2564_4736_5376.close
  · exact E19OutsideThreePart52_2564_4736_6146.close
  · exact E19OutsideThreePart52_2564_4736_6152.close
  · exact E19OutsideThreePart52_2564_4736_6160.close
  · exact E19OutsideThreePart52_2564_4736_6176.close
  · exact E19OutsideThreePart52_2564_4736_6208.close
  · exact E19OutsideThreePart52_2564_4736_6400.close
  · exact E19OutsideThreePart52_2564_4736_7168.close
  · exact E19OutsideThreePart52_2564_5184_6146.close
  · exact E19OutsideThreePart52_2564_5184_6152.close
  · exact E19OutsideThreePart52_2564_5184_6160.close
  · exact E19OutsideThreePart52_2564_5184_6176.close
  · exact E19OutsideThreePart52_2564_5184_6272.close
  · exact E19OutsideThreePart52_2564_5184_6400.close

end RangeProof1

namespace RangeProof2

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2564_3136_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 24,
  .inl 24,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_4624


namespace E19OutsideThreePart52_2564_3136_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_4640


namespace E19OutsideThreePart52_2564_3136_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_4672


namespace E19OutsideThreePart52_2564_3136_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_4736


namespace E19OutsideThreePart52_2564_3136_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_4864


namespace E19OutsideThreePart52_2564_3136_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_5124


namespace E19OutsideThreePart52_2564_3136_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_5136


namespace E19OutsideThreePart52_2564_3136_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_5152


namespace E19OutsideThreePart52_2564_3136_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_5248


namespace E19OutsideThreePart52_2564_3136_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_5376


namespace E19OutsideThreePart52_2564_3136_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_6146


namespace E19OutsideThreePart52_2564_3136_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_6152


namespace E19OutsideThreePart52_2564_3136_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_6160


namespace E19OutsideThreePart52_2564_3136_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_6176


namespace E19OutsideThreePart52_2564_3136_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_6272


namespace E19OutsideThreePart52_2564_3136_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3136, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3136, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3136_6400


namespace E19OutsideThreePart52_2564_4672_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_5152


namespace E19OutsideThreePart52_2564_4672_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_5248


namespace E19OutsideThreePart52_2564_4672_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_5376


namespace E19OutsideThreePart52_2564_4672_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_6146


namespace E19OutsideThreePart52_2564_4672_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_6152


namespace E19OutsideThreePart52_2564_4672_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_6160


namespace E19OutsideThreePart52_2564_4672_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_6176


namespace E19OutsideThreePart52_2564_4672_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_6272


namespace E19OutsideThreePart52_2564_4672_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_6400


namespace E19OutsideThreePart52_2564_4672_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4672, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4672, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4672_7168


namespace E19OutsideThreePart52_2564_5124_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6146


namespace E19OutsideThreePart52_2564_5124_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6152


namespace E19OutsideThreePart52_2564_5124_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6160


namespace E19OutsideThreePart52_2564_5124_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6176


namespace E19OutsideThreePart52_2564_5124_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6208


namespace E19OutsideThreePart52_2564_5124_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6272


namespace E19OutsideThreePart52_2564_5124_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5124, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5124, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5124_6400


namespace E19OutsideThreePart52_2564_5248_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5248, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5248, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5248_6146


namespace E19OutsideThreePart52_2564_5248_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5248, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5248, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5248_6152


namespace E19OutsideThreePart52_2564_5248_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5248, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5248, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5248_6160


namespace E19OutsideThreePart52_2564_5248_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5248, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5248, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5248_6176


namespace E19OutsideThreePart52_2564_5248_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5248, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5248, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5248_6208


namespace E19OutsideThreePart52_2564_5248_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5248, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5248, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5248_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 2564, 3136, 4624], [52, 2564, 3136, 4640], [52, 2564, 3136, 4672], [52, 2564, 3136, 4736], [52, 2564, 3136, 4864], [52, 2564, 3136, 5124], [52, 2564, 3136, 5136], [52, 2564, 3136, 5152], [52, 2564, 3136, 5248], [52, 2564, 3136, 5376], [52, 2564, 3136, 6146], [52, 2564, 3136, 6152], [52, 2564, 3136, 6160], [52, 2564, 3136, 6176], [52, 2564, 3136, 6272], [52, 2564, 3136, 6400], [52, 2564, 4672, 5152], [52, 2564, 4672, 5248], [52, 2564, 4672, 5376], [52, 2564, 4672, 6146], [52, 2564, 4672, 6152], [52, 2564, 4672, 6160], [52, 2564, 4672, 6176], [52, 2564, 4672, 6272], [52, 2564, 4672, 6400], [52, 2564, 4672, 7168], [52, 2564, 5124, 6146], [52, 2564, 5124, 6152], [52, 2564, 5124, 6160], [52, 2564, 5124, 6176], [52, 2564, 5124, 6208], [52, 2564, 5124, 6272], [52, 2564, 5124, 6400], [52, 2564, 5248, 6146], [52, 2564, 5248, 6152], [52, 2564, 5248, 6160], [52, 2564, 5248, 6176], [52, 2564, 5248, 6208], [52, 2564, 5248, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2564_3136_4624.close
  · exact E19OutsideThreePart52_2564_3136_4640.close
  · exact E19OutsideThreePart52_2564_3136_4672.close
  · exact E19OutsideThreePart52_2564_3136_4736.close
  · exact E19OutsideThreePart52_2564_3136_4864.close
  · exact E19OutsideThreePart52_2564_3136_5124.close
  · exact E19OutsideThreePart52_2564_3136_5136.close
  · exact E19OutsideThreePart52_2564_3136_5152.close
  · exact E19OutsideThreePart52_2564_3136_5248.close
  · exact E19OutsideThreePart52_2564_3136_5376.close
  · exact E19OutsideThreePart52_2564_3136_6146.close
  · exact E19OutsideThreePart52_2564_3136_6152.close
  · exact E19OutsideThreePart52_2564_3136_6160.close
  · exact E19OutsideThreePart52_2564_3136_6176.close
  · exact E19OutsideThreePart52_2564_3136_6272.close
  · exact E19OutsideThreePart52_2564_3136_6400.close
  · exact E19OutsideThreePart52_2564_4672_5152.close
  · exact E19OutsideThreePart52_2564_4672_5248.close
  · exact E19OutsideThreePart52_2564_4672_5376.close
  · exact E19OutsideThreePart52_2564_4672_6146.close
  · exact E19OutsideThreePart52_2564_4672_6152.close
  · exact E19OutsideThreePart52_2564_4672_6160.close
  · exact E19OutsideThreePart52_2564_4672_6176.close
  · exact E19OutsideThreePart52_2564_4672_6272.close
  · exact E19OutsideThreePart52_2564_4672_6400.close
  · exact E19OutsideThreePart52_2564_4672_7168.close
  · exact E19OutsideThreePart52_2564_5124_6146.close
  · exact E19OutsideThreePart52_2564_5124_6152.close
  · exact E19OutsideThreePart52_2564_5124_6160.close
  · exact E19OutsideThreePart52_2564_5124_6176.close
  · exact E19OutsideThreePart52_2564_5124_6208.close
  · exact E19OutsideThreePart52_2564_5124_6272.close
  · exact E19OutsideThreePart52_2564_5124_6400.close
  · exact E19OutsideThreePart52_2564_5248_6146.close
  · exact E19OutsideThreePart52_2564_5248_6152.close
  · exact E19OutsideThreePart52_2564_5248_6160.close
  · exact E19OutsideThreePart52_2564_5248_6176.close
  · exact E19OutsideThreePart52_2564_5248_6208.close
  · exact E19OutsideThreePart52_2564_5248_6400.close

end RangeProof2

namespace RangeProof3

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2564_3200_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 24,
  .inl 24,
  .inl 24,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_4624


namespace E19OutsideThreePart52_2564_3200_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_4640


namespace E19OutsideThreePart52_2564_3200_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_4672


namespace E19OutsideThreePart52_2564_3200_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_4736


namespace E19OutsideThreePart52_2564_3200_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_4864


namespace E19OutsideThreePart52_2564_3200_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_5124


namespace E19OutsideThreePart52_2564_3200_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_5136


namespace E19OutsideThreePart52_2564_3200_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_5152


namespace E19OutsideThreePart52_2564_3200_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_5184


namespace E19OutsideThreePart52_2564_3200_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_5376


namespace E19OutsideThreePart52_2564_3200_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_6146


namespace E19OutsideThreePart52_2564_3200_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_6152


namespace E19OutsideThreePart52_2564_3200_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_6160


namespace E19OutsideThreePart52_2564_3200_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_6176


namespace E19OutsideThreePart52_2564_3200_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_6208


namespace E19OutsideThreePart52_2564_3200_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3200, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3200, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3200_6400


namespace E19OutsideThreePart52_2564_4640_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_5184


namespace E19OutsideThreePart52_2564_4640_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_5248


namespace E19OutsideThreePart52_2564_4640_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_5376


namespace E19OutsideThreePart52_2564_4640_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_6146


namespace E19OutsideThreePart52_2564_4640_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_6152


namespace E19OutsideThreePart52_2564_4640_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_6160


namespace E19OutsideThreePart52_2564_4640_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_6208


namespace E19OutsideThreePart52_2564_4640_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_6272


namespace E19OutsideThreePart52_2564_4640_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_6400


namespace E19OutsideThreePart52_2564_4640_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4640, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4640, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4640_7168


namespace E19OutsideThreePart52_2564_4864_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_5152


namespace E19OutsideThreePart52_2564_4864_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_5184


namespace E19OutsideThreePart52_2564_4864_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_5248


namespace E19OutsideThreePart52_2564_4864_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_6146


namespace E19OutsideThreePart52_2564_4864_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_6152


namespace E19OutsideThreePart52_2564_4864_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_6160


namespace E19OutsideThreePart52_2564_4864_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_6176


namespace E19OutsideThreePart52_2564_4864_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_6208


namespace E19OutsideThreePart52_2564_4864_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_6272


namespace E19OutsideThreePart52_2564_4864_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 4864, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 4864, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_4864_7168


namespace E19OutsideThreePart52_2564_5136_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5136, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5136, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5136_6146


namespace E19OutsideThreePart52_2564_5136_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5136, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5136, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5136_6176


namespace E19OutsideThreePart52_2564_5136_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5136, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5136, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5136_6208


namespace E19OutsideThreePart52_2564_5136_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5136, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5136, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5136_6272


namespace E19OutsideThreePart52_2564_5136_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5136, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5136, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5136_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2564, 3200, 4624], [52, 2564, 3200, 4640], [52, 2564, 3200, 4672], [52, 2564, 3200, 4736], [52, 2564, 3200, 4864], [52, 2564, 3200, 5124], [52, 2564, 3200, 5136], [52, 2564, 3200, 5152], [52, 2564, 3200, 5184], [52, 2564, 3200, 5376], [52, 2564, 3200, 6146], [52, 2564, 3200, 6152], [52, 2564, 3200, 6160], [52, 2564, 3200, 6176], [52, 2564, 3200, 6208], [52, 2564, 3200, 6400], [52, 2564, 4640, 5184], [52, 2564, 4640, 5248], [52, 2564, 4640, 5376], [52, 2564, 4640, 6146], [52, 2564, 4640, 6152], [52, 2564, 4640, 6160], [52, 2564, 4640, 6208], [52, 2564, 4640, 6272], [52, 2564, 4640, 6400], [52, 2564, 4640, 7168], [52, 2564, 4864, 5152], [52, 2564, 4864, 5184], [52, 2564, 4864, 5248], [52, 2564, 4864, 6146], [52, 2564, 4864, 6152], [52, 2564, 4864, 6160], [52, 2564, 4864, 6176], [52, 2564, 4864, 6208], [52, 2564, 4864, 6272], [52, 2564, 4864, 7168], [52, 2564, 5136, 6146], [52, 2564, 5136, 6176], [52, 2564, 5136, 6208], [52, 2564, 5136, 6272], [52, 2564, 5136, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2564_3200_4624.close
  · exact E19OutsideThreePart52_2564_3200_4640.close
  · exact E19OutsideThreePart52_2564_3200_4672.close
  · exact E19OutsideThreePart52_2564_3200_4736.close
  · exact E19OutsideThreePart52_2564_3200_4864.close
  · exact E19OutsideThreePart52_2564_3200_5124.close
  · exact E19OutsideThreePart52_2564_3200_5136.close
  · exact E19OutsideThreePart52_2564_3200_5152.close
  · exact E19OutsideThreePart52_2564_3200_5184.close
  · exact E19OutsideThreePart52_2564_3200_5376.close
  · exact E19OutsideThreePart52_2564_3200_6146.close
  · exact E19OutsideThreePart52_2564_3200_6152.close
  · exact E19OutsideThreePart52_2564_3200_6160.close
  · exact E19OutsideThreePart52_2564_3200_6176.close
  · exact E19OutsideThreePart52_2564_3200_6208.close
  · exact E19OutsideThreePart52_2564_3200_6400.close
  · exact E19OutsideThreePart52_2564_4640_5184.close
  · exact E19OutsideThreePart52_2564_4640_5248.close
  · exact E19OutsideThreePart52_2564_4640_5376.close
  · exact E19OutsideThreePart52_2564_4640_6146.close
  · exact E19OutsideThreePart52_2564_4640_6152.close
  · exact E19OutsideThreePart52_2564_4640_6160.close
  · exact E19OutsideThreePart52_2564_4640_6208.close
  · exact E19OutsideThreePart52_2564_4640_6272.close
  · exact E19OutsideThreePart52_2564_4640_6400.close
  · exact E19OutsideThreePart52_2564_4640_7168.close
  · exact E19OutsideThreePart52_2564_4864_5152.close
  · exact E19OutsideThreePart52_2564_4864_5184.close
  · exact E19OutsideThreePart52_2564_4864_5248.close
  · exact E19OutsideThreePart52_2564_4864_6146.close
  · exact E19OutsideThreePart52_2564_4864_6152.close
  · exact E19OutsideThreePart52_2564_4864_6160.close
  · exact E19OutsideThreePart52_2564_4864_6176.close
  · exact E19OutsideThreePart52_2564_4864_6208.close
  · exact E19OutsideThreePart52_2564_4864_6272.close
  · exact E19OutsideThreePart52_2564_4864_7168.close
  · exact E19OutsideThreePart52_2564_5136_6146.close
  · exact E19OutsideThreePart52_2564_5136_6176.close
  · exact E19OutsideThreePart52_2564_5136_6208.close
  · exact E19OutsideThreePart52_2564_5136_6272.close
  · exact E19OutsideThreePart52_2564_5136_6400.close

end RangeProof3

namespace RangeProof4

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2564_3088_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 24,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_4624


namespace E19OutsideThreePart52_2564_3088_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 25,
  .inl 25,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_4640


namespace E19OutsideThreePart52_2564_3088_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 25,
  .inl 25,
  .inl 25,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_4672


namespace E19OutsideThreePart52_2564_3088_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_4736


namespace E19OutsideThreePart52_2564_3088_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_4864


namespace E19OutsideThreePart52_2564_3088_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_6146


namespace E19OutsideThreePart52_2564_3088_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_6176


namespace E19OutsideThreePart52_2564_3088_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_6208


namespace E19OutsideThreePart52_2564_3088_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_6272


namespace E19OutsideThreePart52_2564_3088_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3088, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3088, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3088_6400


namespace E19OutsideThreePart52_2564_3328_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 24,
  .inl 24,
  .inl 24,
  .inl 24,
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_4624


namespace E19OutsideThreePart52_2564_3328_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_4640


namespace E19OutsideThreePart52_2564_3328_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_4672


namespace E19OutsideThreePart52_2564_3328_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 26,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_4736


namespace E19OutsideThreePart52_2564_3328_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_4864


namespace E19OutsideThreePart52_2564_3328_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_5124


namespace E19OutsideThreePart52_2564_3328_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_5136


namespace E19OutsideThreePart52_2564_3328_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_5152


namespace E19OutsideThreePart52_2564_3328_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_5184


namespace E19OutsideThreePart52_2564_3328_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_5248


namespace E19OutsideThreePart52_2564_3328_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_6146


namespace E19OutsideThreePart52_2564_3328_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_6152


namespace E19OutsideThreePart52_2564_3328_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_6160


namespace E19OutsideThreePart52_2564_3328_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_6176


namespace E19OutsideThreePart52_2564_3328_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_6208


namespace E19OutsideThreePart52_2564_3328_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 3328, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 3328, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_3328_6272


namespace E19OutsideThreePart52_2564_5152_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5152, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5152, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5152_6146


namespace E19OutsideThreePart52_2564_5152_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5152, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5152, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5152_6152


namespace E19OutsideThreePart52_2564_5152_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5152, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5152, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5152_6160


namespace E19OutsideThreePart52_2564_5152_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5152, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5152, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5152_6208


namespace E19OutsideThreePart52_2564_5152_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5152, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5152, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5152_6272


namespace E19OutsideThreePart52_2564_5152_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5152, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5152, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5152_6400


namespace E19OutsideThreePart52_2564_5376_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5376, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5376, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5376_6146


namespace E19OutsideThreePart52_2564_5376_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5376, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5376, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5376_6152


namespace E19OutsideThreePart52_2564_5376_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5376, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5376, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5376_6160


namespace E19OutsideThreePart52_2564_5376_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5376, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5376, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5376_6176


namespace E19OutsideThreePart52_2564_5376_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5376, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5376, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5376_6208


namespace E19OutsideThreePart52_2564_5376_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2564, 5376, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2564, 5376, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2564_5376_6272

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1.H4 := by
  intro xs hx
  change xs ∈ [[52, 2564, 3088, 4624], [52, 2564, 3088, 4640], [52, 2564, 3088, 4672], [52, 2564, 3088, 4736], [52, 2564, 3088, 4864], [52, 2564, 3088, 6146], [52, 2564, 3088, 6176], [52, 2564, 3088, 6208], [52, 2564, 3088, 6272], [52, 2564, 3088, 6400], [52, 2564, 3328, 4624], [52, 2564, 3328, 4640], [52, 2564, 3328, 4672], [52, 2564, 3328, 4736], [52, 2564, 3328, 4864], [52, 2564, 3328, 5124], [52, 2564, 3328, 5136], [52, 2564, 3328, 5152], [52, 2564, 3328, 5184], [52, 2564, 3328, 5248], [52, 2564, 3328, 6146], [52, 2564, 3328, 6152], [52, 2564, 3328, 6160], [52, 2564, 3328, 6176], [52, 2564, 3328, 6208], [52, 2564, 3328, 6272], [52, 2564, 5152, 6146], [52, 2564, 5152, 6152], [52, 2564, 5152, 6160], [52, 2564, 5152, 6208], [52, 2564, 5152, 6272], [52, 2564, 5152, 6400], [52, 2564, 5376, 6146], [52, 2564, 5376, 6152], [52, 2564, 5376, 6160], [52, 2564, 5376, 6176], [52, 2564, 5376, 6208], [52, 2564, 5376, 6272]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2564_3088_4624.close
  · exact E19OutsideThreePart52_2564_3088_4640.close
  · exact E19OutsideThreePart52_2564_3088_4672.close
  · exact E19OutsideThreePart52_2564_3088_4736.close
  · exact E19OutsideThreePart52_2564_3088_4864.close
  · exact E19OutsideThreePart52_2564_3088_6146.close
  · exact E19OutsideThreePart52_2564_3088_6176.close
  · exact E19OutsideThreePart52_2564_3088_6208.close
  · exact E19OutsideThreePart52_2564_3088_6272.close
  · exact E19OutsideThreePart52_2564_3088_6400.close
  · exact E19OutsideThreePart52_2564_3328_4624.close
  · exact E19OutsideThreePart52_2564_3328_4640.close
  · exact E19OutsideThreePart52_2564_3328_4672.close
  · exact E19OutsideThreePart52_2564_3328_4736.close
  · exact E19OutsideThreePart52_2564_3328_4864.close
  · exact E19OutsideThreePart52_2564_3328_5124.close
  · exact E19OutsideThreePart52_2564_3328_5136.close
  · exact E19OutsideThreePart52_2564_3328_5152.close
  · exact E19OutsideThreePart52_2564_3328_5184.close
  · exact E19OutsideThreePart52_2564_3328_5248.close
  · exact E19OutsideThreePart52_2564_3328_6146.close
  · exact E19OutsideThreePart52_2564_3328_6152.close
  · exact E19OutsideThreePart52_2564_3328_6160.close
  · exact E19OutsideThreePart52_2564_3328_6176.close
  · exact E19OutsideThreePart52_2564_3328_6208.close
  · exact E19OutsideThreePart52_2564_3328_6272.close
  · exact E19OutsideThreePart52_2564_5152_6146.close
  · exact E19OutsideThreePart52_2564_5152_6152.close
  · exact E19OutsideThreePart52_2564_5152_6160.close
  · exact E19OutsideThreePart52_2564_5152_6208.close
  · exact E19OutsideThreePart52_2564_5152_6272.close
  · exact E19OutsideThreePart52_2564_5152_6400.close
  · exact E19OutsideThreePart52_2564_5376_6146.close
  · exact E19OutsideThreePart52_2564_5376_6152.close
  · exact E19OutsideThreePart52_2564_5376_6160.close
  · exact E19OutsideThreePart52_2564_5376_6176.close
  · exact E19OutsideThreePart52_2564_5376_6208.close
  · exact E19OutsideThreePart52_2564_5376_6272.close

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H3_R1_H2_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4

/-! Erdős 19 degree-five star branch. -/
