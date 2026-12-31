import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1

private def keys1 : List (List Nat) := [[52, 2562, 3076, 4612], [52, 2562, 3076, 4616], [52, 2562, 3076, 4624], [52, 2562, 3076, 4640], [52, 2562, 3076, 4672], [52, 2562, 3076, 4736], [52, 2562, 3076, 4864], [52, 2562, 3076, 5122], [52, 2562, 3076, 5128], [52, 2562, 3076, 5136], [52, 2562, 3076, 5152], [52, 2562, 3076, 5184], [52, 2562, 3076, 5248], [52, 2562, 3076, 5376], [52, 2562, 3076, 6152], [52, 2562, 3076, 6160], [52, 2562, 3076, 6176], [52, 2562, 3076, 6208], [52, 2562, 3076, 6272], [52, 2562, 3076, 6400], [52, 2562, 4612, 5136], [52, 2562, 4612, 5152], [52, 2562, 4612, 5184], [52, 2562, 4612, 5248], [52, 2562, 4612, 5376], [52, 2562, 4612, 6152], [52, 2562, 4612, 6160], [52, 2562, 4612, 6176], [52, 2562, 4612, 6208], [52, 2562, 4612, 6272], [52, 2562, 4612, 6400], [52, 2562, 4612, 7168], [52, 2562, 4624, 5124], [52, 2562, 4624, 5152], [52, 2562, 4624, 5184], [52, 2562, 4624, 5248], [52, 2562, 4624, 5376], [52, 2562, 4624, 6148], [52, 2562, 4624, 6152], [52, 2562, 4624, 6176], [52, 2562, 4624, 6208], [52, 2562, 4624, 6272], [52, 2562, 4624, 6400], [52, 2562, 4624, 7168], [52, 2562, 4864, 5124], [52, 2562, 4864, 5136], [52, 2562, 4864, 5152], [52, 2562, 4864, 5184], [52, 2562, 4864, 5248], [52, 2562, 4864, 6148], [52, 2562, 4864, 6152], [52, 2562, 4864, 6160], [52, 2562, 4864, 6176], [52, 2562, 4864, 6208], [52, 2562, 4864, 6272], [52, 2562, 4864, 7168], [52, 2562, 5128, 6148], [52, 2562, 5128, 6176], [52, 2562, 5128, 6208], [52, 2562, 5128, 6272], [52, 2562, 5128, 6400], [52, 2562, 5152, 6148], [52, 2562, 5152, 6152], [52, 2562, 5152, 6160], [52, 2562, 5152, 6208], [52, 2562, 5152, 6272], [52, 2562, 5152, 6400]]
private def keys2 : List (List Nat) := [[52, 2562, 3080, 4612], [52, 2562, 3080, 4616], [52, 2562, 3080, 4624], [52, 2562, 3080, 4640], [52, 2562, 3080, 4672], [52, 2562, 3080, 4736], [52, 2562, 3080, 4864], [52, 2562, 3080, 6148], [52, 2562, 3080, 6176], [52, 2562, 3080, 6208], [52, 2562, 3080, 6272], [52, 2562, 3080, 6400], [52, 2562, 3088, 4612], [52, 2562, 3088, 4616], [52, 2562, 3088, 4624], [52, 2562, 3088, 4640], [52, 2562, 3088, 4672], [52, 2562, 3088, 4736], [52, 2562, 3088, 4864], [52, 2562, 3088, 5122], [52, 2562, 3088, 5124], [52, 2562, 3088, 5128], [52, 2562, 3088, 5152], [52, 2562, 3088, 5184], [52, 2562, 3088, 5248], [52, 2562, 3088, 5376], [52, 2562, 3088, 6148], [52, 2562, 3088, 6152], [52, 2562, 3088, 6176], [52, 2562, 3088, 6208], [52, 2562, 3088, 6272], [52, 2562, 3088, 6400], [52, 2562, 4616, 6148], [52, 2562, 4616, 6176], [52, 2562, 4616, 6208], [52, 2562, 4616, 6272], [52, 2562, 4616, 6400], [52, 2562, 4616, 7168], [52, 2562, 4640, 5124], [52, 2562, 4640, 5136], [52, 2562, 4640, 5184], [52, 2562, 4640, 5248], [52, 2562, 4640, 5376], [52, 2562, 4640, 6148], [52, 2562, 4640, 6152], [52, 2562, 4640, 6160], [52, 2562, 4640, 6208], [52, 2562, 4640, 6272], [52, 2562, 4640, 6400], [52, 2562, 4640, 7168], [52, 2562, 5122, 6148], [52, 2562, 5122, 6152], [52, 2562, 5122, 6160], [52, 2562, 5122, 6176], [52, 2562, 5122, 6208], [52, 2562, 5122, 6272], [52, 2562, 5122, 6400], [52, 2562, 5184, 6148], [52, 2562, 5184, 6152], [52, 2562, 5184, 6160], [52, 2562, 5184, 6176], [52, 2562, 5184, 6272], [52, 2562, 5184, 6400]]
private def keys3 : List (List Nat) := [[52, 2562, 3104, 4612], [52, 2562, 3104, 4616], [52, 2562, 3104, 4624], [52, 2562, 3104, 4640], [52, 2562, 3104, 4672], [52, 2562, 3104, 4736], [52, 2562, 3104, 4864], [52, 2562, 3104, 5122], [52, 2562, 3104, 5124], [52, 2562, 3104, 5128], [52, 2562, 3104, 5136], [52, 2562, 3104, 5184], [52, 2562, 3104, 5248], [52, 2562, 3104, 5376], [52, 2562, 3104, 6148], [52, 2562, 3104, 6152], [52, 2562, 3104, 6160], [52, 2562, 3104, 6208], [52, 2562, 3104, 6272], [52, 2562, 3104, 6400], [52, 2562, 3328, 4612], [52, 2562, 3328, 4616], [52, 2562, 3328, 4624], [52, 2562, 3328, 4640], [52, 2562, 3328, 4672], [52, 2562, 3328, 4736], [52, 2562, 3328, 4864], [52, 2562, 3328, 5122], [52, 2562, 3328, 5124], [52, 2562, 3328, 5128], [52, 2562, 3328, 5136], [52, 2562, 3328, 5152], [52, 2562, 3328, 5184], [52, 2562, 3328, 5248], [52, 2562, 3328, 6148], [52, 2562, 3328, 6152], [52, 2562, 3328, 6160], [52, 2562, 3328, 6176], [52, 2562, 3328, 6208], [52, 2562, 3328, 6272], [52, 2562, 4672, 5124], [52, 2562, 4672, 5136], [52, 2562, 4672, 5152], [52, 2562, 4672, 5248], [52, 2562, 4672, 5376], [52, 2562, 4672, 6148], [52, 2562, 4672, 6152], [52, 2562, 4672, 6160], [52, 2562, 4672, 6176], [52, 2562, 4672, 6272], [52, 2562, 4672, 6400], [52, 2562, 4672, 7168], [52, 2562, 5124, 6152], [52, 2562, 5124, 6160], [52, 2562, 5124, 6176], [52, 2562, 5124, 6208], [52, 2562, 5124, 6272], [52, 2562, 5124, 6400], [52, 2562, 5248, 6148], [52, 2562, 5248, 6152], [52, 2562, 5248, 6160], [52, 2562, 5248, 6176], [52, 2562, 5248, 6208], [52, 2562, 5248, 6400]]
private def keys4 : List (List Nat) := [[52, 2562, 3136, 4612], [52, 2562, 3136, 4616], [52, 2562, 3136, 4624], [52, 2562, 3136, 4640], [52, 2562, 3136, 4672], [52, 2562, 3136, 4736], [52, 2562, 3136, 4864], [52, 2562, 3136, 5122], [52, 2562, 3136, 5124], [52, 2562, 3136, 5128], [52, 2562, 3136, 5136], [52, 2562, 3136, 5152], [52, 2562, 3136, 5248], [52, 2562, 3136, 5376], [52, 2562, 3136, 6148], [52, 2562, 3136, 6152], [52, 2562, 3136, 6160], [52, 2562, 3136, 6176], [52, 2562, 3136, 6272], [52, 2562, 3136, 6400], [52, 2562, 3200, 4612], [52, 2562, 3200, 4616], [52, 2562, 3200, 4624], [52, 2562, 3200, 4640], [52, 2562, 3200, 4672], [52, 2562, 3200, 4736], [52, 2562, 3200, 4864], [52, 2562, 3200, 5122], [52, 2562, 3200, 5124], [52, 2562, 3200, 5128], [52, 2562, 3200, 5136], [52, 2562, 3200, 5152], [52, 2562, 3200, 5184], [52, 2562, 3200, 5376], [52, 2562, 3200, 6148], [52, 2562, 3200, 6152], [52, 2562, 3200, 6160], [52, 2562, 3200, 6176], [52, 2562, 3200, 6208], [52, 2562, 3200, 6400], [52, 2562, 4736, 5124], [52, 2562, 4736, 5136], [52, 2562, 4736, 5152], [52, 2562, 4736, 5184], [52, 2562, 4736, 5376], [52, 2562, 4736, 6148], [52, 2562, 4736, 6152], [52, 2562, 4736, 6160], [52, 2562, 4736, 6176], [52, 2562, 4736, 6208], [52, 2562, 4736, 6400], [52, 2562, 4736, 7168], [52, 2562, 5136, 6148], [52, 2562, 5136, 6152], [52, 2562, 5136, 6176], [52, 2562, 5136, 6208], [52, 2562, 5136, 6272], [52, 2562, 5136, 6400], [52, 2562, 5376, 6148], [52, 2562, 5376, 6152], [52, 2562, 5376, 6160], [52, 2562, 5376, 6176], [52, 2562, 5376, 6208], [52, 2562, 5376, 6272]]

private def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
private def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
private def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
private def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2562])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2562])).mp
    (from_cover_form_goal 0 4 [52,2562] [3076, 3080, 3088, 3104, 3136, 3200, 3328, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168] [0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2562] [3076, 3080, 3088, 3104, 3136, 3200, 3328, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 7168])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3076])).mp
      (from_cover_form_goal 0 3 [52,2562,3076] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3076] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys1.contains [52,2562,3076,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3076,a])).mp
      (h1 [52,2562,3076,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3080])).mp
      (from_cover_form_goal 0 3 [52,2562,3080] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6176, 6208, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 26, 26, 26, 26, 26, 26, 26, 0, 26, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3080] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2562,3080,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3080,a])).mp
      (h2 [52,2562,3080,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3088])).mp
      (from_cover_form_goal 0 3 [52,2562,3088] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3088] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2562,3088,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3088,a])).mp
      (h2 [52,2562,3088,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3104])).mp
      (from_cover_form_goal 0 3 [52,2562,3104] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3104] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys3.contains [52,2562,3104,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3104,a])).mp
      (h3 [52,2562,3104,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3136])).mp
      (from_cover_form_goal 0 3 [52,2562,3136] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3136] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400] : List Nat).all (fun x =>
        keys4.contains [52,2562,3136,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3136,a])).mp
      (h4 [52,2562,3136,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3200])).mp
      (from_cover_form_goal 0 3 [52,2562,3200] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5376, 6148, 6152, 6160, 6176, 6208, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3200] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5376, 6148, 6152, 6160, 6176, 6208, 6400])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5376, 6148, 6152, 6160, 6176, 6208, 6400] : List Nat).all (fun x =>
        keys4.contains [52,2562,3200,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3200,a])).mp
      (h4 [52,2562,3200,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,3328])).mp
      (from_cover_form_goal 0 3 [52,2562,3328] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 6148, 6152, 6160, 6176, 6208, 6272] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,3328] [4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 6148, 6152, 6160, 6176, 6208, 6272])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 6148, 6152, 6160, 6176, 6208, 6272] : List Nat).all (fun x =>
        keys3.contains [52,2562,3328,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,3328,a])).mp
      (h3 [52,2562,3328,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4612])).mp
      (from_cover_form_goal 0 3 [52,2562,4612] [5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400, 7168] [3, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4612] [5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2562,4612,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4612,a])).mp
      (h1 [52,2562,4612,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4616])).mp
      (from_cover_form_goal 0 3 [52,2562,4616] [6148, 6176, 6208, 6272, 6400, 7168] [3, 25, 25, 25, 25, 25, 25, 0, 25, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4616] [6148, 6176, 6208, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([6148, 6176, 6208, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2562,4616,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4616,a])).mp
      (h2 [52,2562,4616,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4624])).mp
      (from_cover_form_goal 0 3 [52,2562,4624] [5124, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 6400, 7168] [3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4624] [5124, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2562,4624,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4624,a])).mp
      (h1 [52,2562,4624,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4640])).mp
      (from_cover_form_goal 0 3 [52,2562,4640] [5124, 5136, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 6400, 7168] [3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4640] [5124, 5136, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5136, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2562,4640,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4640,a])).mp
      (h2 [52,2562,4640,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4672])).mp
      (from_cover_form_goal 0 3 [52,2562,4672] [5124, 5136, 5152, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400, 7168] [3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4672] [5124, 5136, 5152, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5136, 5152, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 6400, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2562,4672,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4672,a])).mp
      (h3 [52,2562,4672,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4736])).mp
      (from_cover_form_goal 0 3 [52,2562,4736] [5124, 5136, 5152, 5184, 5376, 6148, 6152, 6160, 6176, 6208, 6400, 7168] [3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4736] [5124, 5136, 5152, 5184, 5376, 6148, 6152, 6160, 6176, 6208, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5136, 5152, 5184, 5376, 6148, 6152, 6160, 6176, 6208, 6400, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2562,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4736,a])).mp
      (h4 [52,2562,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,4864])).mp
      (from_cover_form_goal 0 3 [52,2562,4864] [5124, 5136, 5152, 5184, 5248, 6148, 6152, 6160, 6176, 6208, 6272, 7168] [3, 0, 27, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,4864] [5124, 5136, 5152, 5184, 5248, 6148, 6152, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5136, 5152, 5184, 5248, 6148, 6152, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2562,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,4864,a])).mp
      (h1 [52,2562,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5122])).mp
      (from_cover_form_goal 0 3 [52,2562,5122] [6148, 6152, 6160, 6176, 6208, 6272, 6400] [0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5122] [6148, 6152, 6160, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6160, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2562,5122,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5122,a])).mp
      (h2 [52,2562,5122,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5124])).mp
      (from_cover_form_goal 0 3 [52,2562,5124] [6152, 6160, 6176, 6208, 6272, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5124] [6152, 6160, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6152, 6160, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys3.contains [52,2562,5124,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5124,a])).mp
      (h3 [52,2562,5124,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5128])).mp
      (from_cover_form_goal 0 3 [52,2562,5128] [6148, 6176, 6208, 6272, 6400] [0, 27, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5128] [6148, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6148, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys1.contains [52,2562,5128,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5128,a])).mp
      (h1 [52,2562,5128,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5136])).mp
      (from_cover_form_goal 0 3 [52,2562,5136] [6148, 6152, 6176, 6208, 6272, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5136] [6148, 6152, 6176, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6176, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys4.contains [52,2562,5136,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5136,a])).mp
      (h4 [52,2562,5136,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5152])).mp
      (from_cover_form_goal 0 3 [52,2562,5152] [6148, 6152, 6160, 6208, 6272, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5152] [6148, 6152, 6160, 6208, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6160, 6208, 6272, 6400] : List Nat).all (fun x =>
        keys1.contains [52,2562,5152,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5152,a])).mp
      (h1 [52,2562,5152,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5184])).mp
      (from_cover_form_goal 0 3 [52,2562,5184] [6148, 6152, 6160, 6176, 6272, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5184] [6148, 6152, 6160, 6176, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6160, 6176, 6272, 6400] : List Nat).all (fun x =>
        keys2.contains [52,2562,5184,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5184,a])).mp
      (h2 [52,2562,5184,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5248])).mp
      (from_cover_form_goal 0 3 [52,2562,5248] [6148, 6152, 6160, 6176, 6208, 6400] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5248] [6148, 6152, 6160, 6176, 6208, 6400])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6160, 6176, 6208, 6400] : List Nat).all (fun x =>
        keys3.contains [52,2562,5248,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5248,a])).mp
      (h3 [52,2562,5248,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,5376])).mp
      (from_cover_form_goal 0 3 [52,2562,5376] [6148, 6152, 6160, 6176, 6208, 6272] [0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,5376] [6148, 6152, 6160, 6176, 6208, 6272])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6160, 6176, 6208, 6272] : List Nat).all (fun x =>
        keys4.contains [52,2562,5376,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2562,5376,a])).mp
      (h4 [52,2562,5376,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6148])).mp
      (from_cover_form_goal 0 3 [52,2562,6148] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6148] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6152])).mp
      (from_cover_form_goal 0 3 [52,2562,6152] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6152] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6160])).mp
      (from_cover_form_goal 0 3 [52,2562,6160] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6160] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6176])).mp
      (from_cover_form_goal 0 3 [52,2562,6176] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6176] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6208])).mp
      (from_cover_form_goal 0 3 [52,2562,6208] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6208] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6272])).mp
      (from_cover_form_goal 0 3 [52,2562,6272] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6272] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,6400])).mp
      (from_cover_form_goal 0 3 [52,2562,6400] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,6400] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2562,7168])).mp
      (from_cover_form_goal 0 3 [52,2562,7168] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2562,7168] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1

namespace RangeProof1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2562_3076_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4612


namespace E19OutsideThreePart52_2562_3076_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4616


namespace E19OutsideThreePart52_2562_3076_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4624


namespace E19OutsideThreePart52_2562_3076_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4640


namespace E19OutsideThreePart52_2562_3076_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4672


namespace E19OutsideThreePart52_2562_3076_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4736


namespace E19OutsideThreePart52_2562_3076_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_4864


namespace E19OutsideThreePart52_2562_3076_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5122


namespace E19OutsideThreePart52_2562_3076_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5128


namespace E19OutsideThreePart52_2562_3076_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5136


namespace E19OutsideThreePart52_2562_3076_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5152


namespace E19OutsideThreePart52_2562_3076_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5184


namespace E19OutsideThreePart52_2562_3076_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5248


namespace E19OutsideThreePart52_2562_3076_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_5376


namespace E19OutsideThreePart52_2562_3076_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_6152


namespace E19OutsideThreePart52_2562_3076_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_6160


namespace E19OutsideThreePart52_2562_3076_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_6176


namespace E19OutsideThreePart52_2562_3076_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_6208


namespace E19OutsideThreePart52_2562_3076_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_6272


namespace E19OutsideThreePart52_2562_3076_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3076, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3076, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3076_6400


namespace E19OutsideThreePart52_2562_4612_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_5136


namespace E19OutsideThreePart52_2562_4612_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_5152


namespace E19OutsideThreePart52_2562_4612_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_5184


namespace E19OutsideThreePart52_2562_4612_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_5248


namespace E19OutsideThreePart52_2562_4612_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_5376


namespace E19OutsideThreePart52_2562_4612_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_6152


namespace E19OutsideThreePart52_2562_4612_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_6160


namespace E19OutsideThreePart52_2562_4612_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_6176


namespace E19OutsideThreePart52_2562_4612_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_6208


namespace E19OutsideThreePart52_2562_4612_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_6272


namespace E19OutsideThreePart52_2562_4612_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_6400


namespace E19OutsideThreePart52_2562_4612_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4612, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4612, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4612_7168


namespace E19OutsideThreePart52_2562_4624_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_5124


namespace E19OutsideThreePart52_2562_4624_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_5152


namespace E19OutsideThreePart52_2562_4624_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_5184


namespace E19OutsideThreePart52_2562_4624_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_5248


namespace E19OutsideThreePart52_2562_4624_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_5376


namespace E19OutsideThreePart52_2562_4624_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_6148


namespace E19OutsideThreePart52_2562_4624_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_6152


namespace E19OutsideThreePart52_2562_4624_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_6176


namespace E19OutsideThreePart52_2562_4624_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_6208


namespace E19OutsideThreePart52_2562_4624_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_6272


namespace E19OutsideThreePart52_2562_4624_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_6400


namespace E19OutsideThreePart52_2562_4624_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4624, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4624, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4624_7168


namespace E19OutsideThreePart52_2562_4864_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_5124


namespace E19OutsideThreePart52_2562_4864_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_5136


namespace E19OutsideThreePart52_2562_4864_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_5152


namespace E19OutsideThreePart52_2562_4864_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_5184


namespace E19OutsideThreePart52_2562_4864_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_5248


namespace E19OutsideThreePart52_2562_4864_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_6148


namespace E19OutsideThreePart52_2562_4864_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_6152


namespace E19OutsideThreePart52_2562_4864_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_6160


namespace E19OutsideThreePart52_2562_4864_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_6176


namespace E19OutsideThreePart52_2562_4864_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_6208


namespace E19OutsideThreePart52_2562_4864_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_6272


namespace E19OutsideThreePart52_2562_4864_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4864, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4864, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4864_7168


namespace E19OutsideThreePart52_2562_5128_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5128, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5128, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5128_6148


namespace E19OutsideThreePart52_2562_5128_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5128, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5128, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5128_6176


namespace E19OutsideThreePart52_2562_5128_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5128, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5128, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5128_6208


namespace E19OutsideThreePart52_2562_5128_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5128, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5128, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5128_6272


namespace E19OutsideThreePart52_2562_5128_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5128, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5128, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5128_6400


namespace E19OutsideThreePart52_2562_5152_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5152, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5152, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5152_6148


namespace E19OutsideThreePart52_2562_5152_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5152, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5152, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5152_6152


namespace E19OutsideThreePart52_2562_5152_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5152, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5152, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5152_6160


namespace E19OutsideThreePart52_2562_5152_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5152, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5152, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5152_6208


namespace E19OutsideThreePart52_2562_5152_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5152, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5152, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5152_6272


namespace E19OutsideThreePart52_2562_5152_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5152, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5152, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5152_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.H1 := by
  intro xs hx
  change xs ∈ [[52, 2562, 3076, 4612], [52, 2562, 3076, 4616], [52, 2562, 3076, 4624], [52, 2562, 3076, 4640], [52, 2562, 3076, 4672], [52, 2562, 3076, 4736], [52, 2562, 3076, 4864], [52, 2562, 3076, 5122], [52, 2562, 3076, 5128], [52, 2562, 3076, 5136], [52, 2562, 3076, 5152], [52, 2562, 3076, 5184], [52, 2562, 3076, 5248], [52, 2562, 3076, 5376], [52, 2562, 3076, 6152], [52, 2562, 3076, 6160], [52, 2562, 3076, 6176], [52, 2562, 3076, 6208], [52, 2562, 3076, 6272], [52, 2562, 3076, 6400], [52, 2562, 4612, 5136], [52, 2562, 4612, 5152], [52, 2562, 4612, 5184], [52, 2562, 4612, 5248], [52, 2562, 4612, 5376], [52, 2562, 4612, 6152], [52, 2562, 4612, 6160], [52, 2562, 4612, 6176], [52, 2562, 4612, 6208], [52, 2562, 4612, 6272], [52, 2562, 4612, 6400], [52, 2562, 4612, 7168], [52, 2562, 4624, 5124], [52, 2562, 4624, 5152], [52, 2562, 4624, 5184], [52, 2562, 4624, 5248], [52, 2562, 4624, 5376], [52, 2562, 4624, 6148], [52, 2562, 4624, 6152], [52, 2562, 4624, 6176], [52, 2562, 4624, 6208], [52, 2562, 4624, 6272], [52, 2562, 4624, 6400], [52, 2562, 4624, 7168], [52, 2562, 4864, 5124], [52, 2562, 4864, 5136], [52, 2562, 4864, 5152], [52, 2562, 4864, 5184], [52, 2562, 4864, 5248], [52, 2562, 4864, 6148], [52, 2562, 4864, 6152], [52, 2562, 4864, 6160], [52, 2562, 4864, 6176], [52, 2562, 4864, 6208], [52, 2562, 4864, 6272], [52, 2562, 4864, 7168], [52, 2562, 5128, 6148], [52, 2562, 5128, 6176], [52, 2562, 5128, 6208], [52, 2562, 5128, 6272], [52, 2562, 5128, 6400], [52, 2562, 5152, 6148], [52, 2562, 5152, 6152], [52, 2562, 5152, 6160], [52, 2562, 5152, 6208], [52, 2562, 5152, 6272], [52, 2562, 5152, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2562_3076_4612.close
  · exact E19OutsideThreePart52_2562_3076_4616.close
  · exact E19OutsideThreePart52_2562_3076_4624.close
  · exact E19OutsideThreePart52_2562_3076_4640.close
  · exact E19OutsideThreePart52_2562_3076_4672.close
  · exact E19OutsideThreePart52_2562_3076_4736.close
  · exact E19OutsideThreePart52_2562_3076_4864.close
  · exact E19OutsideThreePart52_2562_3076_5122.close
  · exact E19OutsideThreePart52_2562_3076_5128.close
  · exact E19OutsideThreePart52_2562_3076_5136.close
  · exact E19OutsideThreePart52_2562_3076_5152.close
  · exact E19OutsideThreePart52_2562_3076_5184.close
  · exact E19OutsideThreePart52_2562_3076_5248.close
  · exact E19OutsideThreePart52_2562_3076_5376.close
  · exact E19OutsideThreePart52_2562_3076_6152.close
  · exact E19OutsideThreePart52_2562_3076_6160.close
  · exact E19OutsideThreePart52_2562_3076_6176.close
  · exact E19OutsideThreePart52_2562_3076_6208.close
  · exact E19OutsideThreePart52_2562_3076_6272.close
  · exact E19OutsideThreePart52_2562_3076_6400.close
  · exact E19OutsideThreePart52_2562_4612_5136.close
  · exact E19OutsideThreePart52_2562_4612_5152.close
  · exact E19OutsideThreePart52_2562_4612_5184.close
  · exact E19OutsideThreePart52_2562_4612_5248.close
  · exact E19OutsideThreePart52_2562_4612_5376.close
  · exact E19OutsideThreePart52_2562_4612_6152.close
  · exact E19OutsideThreePart52_2562_4612_6160.close
  · exact E19OutsideThreePart52_2562_4612_6176.close
  · exact E19OutsideThreePart52_2562_4612_6208.close
  · exact E19OutsideThreePart52_2562_4612_6272.close
  · exact E19OutsideThreePart52_2562_4612_6400.close
  · exact E19OutsideThreePart52_2562_4612_7168.close
  · exact E19OutsideThreePart52_2562_4624_5124.close
  · exact E19OutsideThreePart52_2562_4624_5152.close
  · exact E19OutsideThreePart52_2562_4624_5184.close
  · exact E19OutsideThreePart52_2562_4624_5248.close
  · exact E19OutsideThreePart52_2562_4624_5376.close
  · exact E19OutsideThreePart52_2562_4624_6148.close
  · exact E19OutsideThreePart52_2562_4624_6152.close
  · exact E19OutsideThreePart52_2562_4624_6176.close
  · exact E19OutsideThreePart52_2562_4624_6208.close
  · exact E19OutsideThreePart52_2562_4624_6272.close
  · exact E19OutsideThreePart52_2562_4624_6400.close
  · exact E19OutsideThreePart52_2562_4624_7168.close
  · exact E19OutsideThreePart52_2562_4864_5124.close
  · exact E19OutsideThreePart52_2562_4864_5136.close
  · exact E19OutsideThreePart52_2562_4864_5152.close
  · exact E19OutsideThreePart52_2562_4864_5184.close
  · exact E19OutsideThreePart52_2562_4864_5248.close
  · exact E19OutsideThreePart52_2562_4864_6148.close
  · exact E19OutsideThreePart52_2562_4864_6152.close
  · exact E19OutsideThreePart52_2562_4864_6160.close
  · exact E19OutsideThreePart52_2562_4864_6176.close
  · exact E19OutsideThreePart52_2562_4864_6208.close
  · exact E19OutsideThreePart52_2562_4864_6272.close
  · exact E19OutsideThreePart52_2562_4864_7168.close
  · exact E19OutsideThreePart52_2562_5128_6148.close
  · exact E19OutsideThreePart52_2562_5128_6176.close
  · exact E19OutsideThreePart52_2562_5128_6208.close
  · exact E19OutsideThreePart52_2562_5128_6272.close
  · exact E19OutsideThreePart52_2562_5128_6400.close
  · exact E19OutsideThreePart52_2562_5152_6148.close
  · exact E19OutsideThreePart52_2562_5152_6152.close
  · exact E19OutsideThreePart52_2562_5152_6160.close
  · exact E19OutsideThreePart52_2562_5152_6208.close
  · exact E19OutsideThreePart52_2562_5152_6272.close
  · exact E19OutsideThreePart52_2562_5152_6400.close

end RangeProof1

namespace RangeProof2

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2562_3080_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4612


namespace E19OutsideThreePart52_2562_3080_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inl 24, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4616


namespace E19OutsideThreePart52_2562_3080_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 25,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4624


namespace E19OutsideThreePart52_2562_3080_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 25,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4640


namespace E19OutsideThreePart52_2562_3080_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 25,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4672


namespace E19OutsideThreePart52_2562_3080_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 25,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4736


namespace E19OutsideThreePart52_2562_3080_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 25,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_4864


namespace E19OutsideThreePart52_2562_3080_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_6148


namespace E19OutsideThreePart52_2562_3080_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_6176


namespace E19OutsideThreePart52_2562_3080_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_6208


namespace E19OutsideThreePart52_2562_3080_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_6272


namespace E19OutsideThreePart52_2562_3080_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3080, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3080, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3080_6400


namespace E19OutsideThreePart52_2562_3088_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4612


namespace E19OutsideThreePart52_2562_3088_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4616


namespace E19OutsideThreePart52_2562_3088_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 26,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4624


namespace E19OutsideThreePart52_2562_3088_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4640


namespace E19OutsideThreePart52_2562_3088_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4672


namespace E19OutsideThreePart52_2562_3088_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4736


namespace E19OutsideThreePart52_2562_3088_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_4864


namespace E19OutsideThreePart52_2562_3088_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5122


namespace E19OutsideThreePart52_2562_3088_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5124


namespace E19OutsideThreePart52_2562_3088_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5128


namespace E19OutsideThreePart52_2562_3088_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5152


namespace E19OutsideThreePart52_2562_3088_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5184


namespace E19OutsideThreePart52_2562_3088_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5248


namespace E19OutsideThreePart52_2562_3088_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_5376


namespace E19OutsideThreePart52_2562_3088_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_6148


namespace E19OutsideThreePart52_2562_3088_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_6152


namespace E19OutsideThreePart52_2562_3088_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_6176


namespace E19OutsideThreePart52_2562_3088_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_6208


namespace E19OutsideThreePart52_2562_3088_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_6272


namespace E19OutsideThreePart52_2562_3088_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3088, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3088, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3088_6400


namespace E19OutsideThreePart52_2562_4616_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4616, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4616, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4616_6148


namespace E19OutsideThreePart52_2562_4616_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4616, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4616, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4616_6176


namespace E19OutsideThreePart52_2562_4616_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4616, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4616, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4616_6208


namespace E19OutsideThreePart52_2562_4616_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4616, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4616, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4616_6272


namespace E19OutsideThreePart52_2562_4616_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4616, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4616, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4616_6400


namespace E19OutsideThreePart52_2562_4616_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4616, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4616, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4616_7168


namespace E19OutsideThreePart52_2562_4640_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_5124


namespace E19OutsideThreePart52_2562_4640_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_5136


namespace E19OutsideThreePart52_2562_4640_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_5184


namespace E19OutsideThreePart52_2562_4640_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_5248


namespace E19OutsideThreePart52_2562_4640_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_5376


namespace E19OutsideThreePart52_2562_4640_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_6148


namespace E19OutsideThreePart52_2562_4640_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_6152


namespace E19OutsideThreePart52_2562_4640_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_6160


namespace E19OutsideThreePart52_2562_4640_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_6208


namespace E19OutsideThreePart52_2562_4640_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_6272


namespace E19OutsideThreePart52_2562_4640_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_6400


namespace E19OutsideThreePart52_2562_4640_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4640, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4640, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4640_7168


namespace E19OutsideThreePart52_2562_5122_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6148


namespace E19OutsideThreePart52_2562_5122_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6152


namespace E19OutsideThreePart52_2562_5122_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6160


namespace E19OutsideThreePart52_2562_5122_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6176


namespace E19OutsideThreePart52_2562_5122_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6208


namespace E19OutsideThreePart52_2562_5122_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6272


namespace E19OutsideThreePart52_2562_5122_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5122, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5122, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5122_6400


namespace E19OutsideThreePart52_2562_5184_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5184, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5184, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5184_6148


namespace E19OutsideThreePart52_2562_5184_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5184, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5184, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5184_6152


namespace E19OutsideThreePart52_2562_5184_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5184, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5184, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5184_6160


namespace E19OutsideThreePart52_2562_5184_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5184, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5184, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5184_6176


namespace E19OutsideThreePart52_2562_5184_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5184, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5184, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5184_6272


namespace E19OutsideThreePart52_2562_5184_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5184, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5184, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5184_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 2562, 3080, 4612], [52, 2562, 3080, 4616], [52, 2562, 3080, 4624], [52, 2562, 3080, 4640], [52, 2562, 3080, 4672], [52, 2562, 3080, 4736], [52, 2562, 3080, 4864], [52, 2562, 3080, 6148], [52, 2562, 3080, 6176], [52, 2562, 3080, 6208], [52, 2562, 3080, 6272], [52, 2562, 3080, 6400], [52, 2562, 3088, 4612], [52, 2562, 3088, 4616], [52, 2562, 3088, 4624], [52, 2562, 3088, 4640], [52, 2562, 3088, 4672], [52, 2562, 3088, 4736], [52, 2562, 3088, 4864], [52, 2562, 3088, 5122], [52, 2562, 3088, 5124], [52, 2562, 3088, 5128], [52, 2562, 3088, 5152], [52, 2562, 3088, 5184], [52, 2562, 3088, 5248], [52, 2562, 3088, 5376], [52, 2562, 3088, 6148], [52, 2562, 3088, 6152], [52, 2562, 3088, 6176], [52, 2562, 3088, 6208], [52, 2562, 3088, 6272], [52, 2562, 3088, 6400], [52, 2562, 4616, 6148], [52, 2562, 4616, 6176], [52, 2562, 4616, 6208], [52, 2562, 4616, 6272], [52, 2562, 4616, 6400], [52, 2562, 4616, 7168], [52, 2562, 4640, 5124], [52, 2562, 4640, 5136], [52, 2562, 4640, 5184], [52, 2562, 4640, 5248], [52, 2562, 4640, 5376], [52, 2562, 4640, 6148], [52, 2562, 4640, 6152], [52, 2562, 4640, 6160], [52, 2562, 4640, 6208], [52, 2562, 4640, 6272], [52, 2562, 4640, 6400], [52, 2562, 4640, 7168], [52, 2562, 5122, 6148], [52, 2562, 5122, 6152], [52, 2562, 5122, 6160], [52, 2562, 5122, 6176], [52, 2562, 5122, 6208], [52, 2562, 5122, 6272], [52, 2562, 5122, 6400], [52, 2562, 5184, 6148], [52, 2562, 5184, 6152], [52, 2562, 5184, 6160], [52, 2562, 5184, 6176], [52, 2562, 5184, 6272], [52, 2562, 5184, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2562_3080_4612.close
  · exact E19OutsideThreePart52_2562_3080_4616.close
  · exact E19OutsideThreePart52_2562_3080_4624.close
  · exact E19OutsideThreePart52_2562_3080_4640.close
  · exact E19OutsideThreePart52_2562_3080_4672.close
  · exact E19OutsideThreePart52_2562_3080_4736.close
  · exact E19OutsideThreePart52_2562_3080_4864.close
  · exact E19OutsideThreePart52_2562_3080_6148.close
  · exact E19OutsideThreePart52_2562_3080_6176.close
  · exact E19OutsideThreePart52_2562_3080_6208.close
  · exact E19OutsideThreePart52_2562_3080_6272.close
  · exact E19OutsideThreePart52_2562_3080_6400.close
  · exact E19OutsideThreePart52_2562_3088_4612.close
  · exact E19OutsideThreePart52_2562_3088_4616.close
  · exact E19OutsideThreePart52_2562_3088_4624.close
  · exact E19OutsideThreePart52_2562_3088_4640.close
  · exact E19OutsideThreePart52_2562_3088_4672.close
  · exact E19OutsideThreePart52_2562_3088_4736.close
  · exact E19OutsideThreePart52_2562_3088_4864.close
  · exact E19OutsideThreePart52_2562_3088_5122.close
  · exact E19OutsideThreePart52_2562_3088_5124.close
  · exact E19OutsideThreePart52_2562_3088_5128.close
  · exact E19OutsideThreePart52_2562_3088_5152.close
  · exact E19OutsideThreePart52_2562_3088_5184.close
  · exact E19OutsideThreePart52_2562_3088_5248.close
  · exact E19OutsideThreePart52_2562_3088_5376.close
  · exact E19OutsideThreePart52_2562_3088_6148.close
  · exact E19OutsideThreePart52_2562_3088_6152.close
  · exact E19OutsideThreePart52_2562_3088_6176.close
  · exact E19OutsideThreePart52_2562_3088_6208.close
  · exact E19OutsideThreePart52_2562_3088_6272.close
  · exact E19OutsideThreePart52_2562_3088_6400.close
  · exact E19OutsideThreePart52_2562_4616_6148.close
  · exact E19OutsideThreePart52_2562_4616_6176.close
  · exact E19OutsideThreePart52_2562_4616_6208.close
  · exact E19OutsideThreePart52_2562_4616_6272.close
  · exact E19OutsideThreePart52_2562_4616_6400.close
  · exact E19OutsideThreePart52_2562_4616_7168.close
  · exact E19OutsideThreePart52_2562_4640_5124.close
  · exact E19OutsideThreePart52_2562_4640_5136.close
  · exact E19OutsideThreePart52_2562_4640_5184.close
  · exact E19OutsideThreePart52_2562_4640_5248.close
  · exact E19OutsideThreePart52_2562_4640_5376.close
  · exact E19OutsideThreePart52_2562_4640_6148.close
  · exact E19OutsideThreePart52_2562_4640_6152.close
  · exact E19OutsideThreePart52_2562_4640_6160.close
  · exact E19OutsideThreePart52_2562_4640_6208.close
  · exact E19OutsideThreePart52_2562_4640_6272.close
  · exact E19OutsideThreePart52_2562_4640_6400.close
  · exact E19OutsideThreePart52_2562_4640_7168.close
  · exact E19OutsideThreePart52_2562_5122_6148.close
  · exact E19OutsideThreePart52_2562_5122_6152.close
  · exact E19OutsideThreePart52_2562_5122_6160.close
  · exact E19OutsideThreePart52_2562_5122_6176.close
  · exact E19OutsideThreePart52_2562_5122_6208.close
  · exact E19OutsideThreePart52_2562_5122_6272.close
  · exact E19OutsideThreePart52_2562_5122_6400.close
  · exact E19OutsideThreePart52_2562_5184_6148.close
  · exact E19OutsideThreePart52_2562_5184_6152.close
  · exact E19OutsideThreePart52_2562_5184_6160.close
  · exact E19OutsideThreePart52_2562_5184_6176.close
  · exact E19OutsideThreePart52_2562_5184_6272.close
  · exact E19OutsideThreePart52_2562_5184_6400.close

end RangeProof2

namespace RangeProof3

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2562_3104_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4612


namespace E19OutsideThreePart52_2562_3104_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 24,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4616


namespace E19OutsideThreePart52_2562_3104_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4624


namespace E19OutsideThreePart52_2562_3104_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4640


namespace E19OutsideThreePart52_2562_3104_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4672


namespace E19OutsideThreePart52_2562_3104_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4736


namespace E19OutsideThreePart52_2562_3104_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_4864


namespace E19OutsideThreePart52_2562_3104_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5122


namespace E19OutsideThreePart52_2562_3104_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5124


namespace E19OutsideThreePart52_2562_3104_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5128


namespace E19OutsideThreePart52_2562_3104_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5136


namespace E19OutsideThreePart52_2562_3104_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5184


namespace E19OutsideThreePart52_2562_3104_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5248


namespace E19OutsideThreePart52_2562_3104_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_5376


namespace E19OutsideThreePart52_2562_3104_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_6148


namespace E19OutsideThreePart52_2562_3104_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_6152


namespace E19OutsideThreePart52_2562_3104_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_6160


namespace E19OutsideThreePart52_2562_3104_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_6208


namespace E19OutsideThreePart52_2562_3104_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_6272


namespace E19OutsideThreePart52_2562_3104_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3104, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3104, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3104_6400


namespace E19OutsideThreePart52_2562_3328_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4612


namespace E19OutsideThreePart52_2562_3328_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 24,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4616


namespace E19OutsideThreePart52_2562_3328_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4624


namespace E19OutsideThreePart52_2562_3328_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4640


namespace E19OutsideThreePart52_2562_3328_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4672


namespace E19OutsideThreePart52_2562_3328_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4736


namespace E19OutsideThreePart52_2562_3328_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_4864


namespace E19OutsideThreePart52_2562_3328_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5122


namespace E19OutsideThreePart52_2562_3328_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5124


namespace E19OutsideThreePart52_2562_3328_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5128


namespace E19OutsideThreePart52_2562_3328_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5136


namespace E19OutsideThreePart52_2562_3328_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5152


namespace E19OutsideThreePart52_2562_3328_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5184


namespace E19OutsideThreePart52_2562_3328_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_5248


namespace E19OutsideThreePart52_2562_3328_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_6148


namespace E19OutsideThreePart52_2562_3328_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_6152


namespace E19OutsideThreePart52_2562_3328_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_6160


namespace E19OutsideThreePart52_2562_3328_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_6176


namespace E19OutsideThreePart52_2562_3328_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_6208


namespace E19OutsideThreePart52_2562_3328_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3328, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3328, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3328_6272


namespace E19OutsideThreePart52_2562_4672_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_5124


namespace E19OutsideThreePart52_2562_4672_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_5136


namespace E19OutsideThreePart52_2562_4672_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_5152


namespace E19OutsideThreePart52_2562_4672_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_5248


namespace E19OutsideThreePart52_2562_4672_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_5376


namespace E19OutsideThreePart52_2562_4672_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_6148


namespace E19OutsideThreePart52_2562_4672_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_6152


namespace E19OutsideThreePart52_2562_4672_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_6160


namespace E19OutsideThreePart52_2562_4672_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_6176


namespace E19OutsideThreePart52_2562_4672_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_6272


namespace E19OutsideThreePart52_2562_4672_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_6400


namespace E19OutsideThreePart52_2562_4672_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4672, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4672, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4672_7168


namespace E19OutsideThreePart52_2562_5124_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5124, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5124, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5124_6152


namespace E19OutsideThreePart52_2562_5124_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5124, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5124, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5124_6160


namespace E19OutsideThreePart52_2562_5124_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5124, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5124, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5124_6176


namespace E19OutsideThreePart52_2562_5124_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5124, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5124, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5124_6208


namespace E19OutsideThreePart52_2562_5124_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5124, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5124, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5124_6272


namespace E19OutsideThreePart52_2562_5124_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5124, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5124, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5124_6400


namespace E19OutsideThreePart52_2562_5248_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5248, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5248, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5248_6148


namespace E19OutsideThreePart52_2562_5248_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5248, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5248, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5248_6152


namespace E19OutsideThreePart52_2562_5248_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5248, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5248, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5248_6160


namespace E19OutsideThreePart52_2562_5248_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5248, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5248, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5248_6176


namespace E19OutsideThreePart52_2562_5248_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5248, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5248, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5248_6208


namespace E19OutsideThreePart52_2562_5248_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5248, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5248, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5248_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2562, 3104, 4612], [52, 2562, 3104, 4616], [52, 2562, 3104, 4624], [52, 2562, 3104, 4640], [52, 2562, 3104, 4672], [52, 2562, 3104, 4736], [52, 2562, 3104, 4864], [52, 2562, 3104, 5122], [52, 2562, 3104, 5124], [52, 2562, 3104, 5128], [52, 2562, 3104, 5136], [52, 2562, 3104, 5184], [52, 2562, 3104, 5248], [52, 2562, 3104, 5376], [52, 2562, 3104, 6148], [52, 2562, 3104, 6152], [52, 2562, 3104, 6160], [52, 2562, 3104, 6208], [52, 2562, 3104, 6272], [52, 2562, 3104, 6400], [52, 2562, 3328, 4612], [52, 2562, 3328, 4616], [52, 2562, 3328, 4624], [52, 2562, 3328, 4640], [52, 2562, 3328, 4672], [52, 2562, 3328, 4736], [52, 2562, 3328, 4864], [52, 2562, 3328, 5122], [52, 2562, 3328, 5124], [52, 2562, 3328, 5128], [52, 2562, 3328, 5136], [52, 2562, 3328, 5152], [52, 2562, 3328, 5184], [52, 2562, 3328, 5248], [52, 2562, 3328, 6148], [52, 2562, 3328, 6152], [52, 2562, 3328, 6160], [52, 2562, 3328, 6176], [52, 2562, 3328, 6208], [52, 2562, 3328, 6272], [52, 2562, 4672, 5124], [52, 2562, 4672, 5136], [52, 2562, 4672, 5152], [52, 2562, 4672, 5248], [52, 2562, 4672, 5376], [52, 2562, 4672, 6148], [52, 2562, 4672, 6152], [52, 2562, 4672, 6160], [52, 2562, 4672, 6176], [52, 2562, 4672, 6272], [52, 2562, 4672, 6400], [52, 2562, 4672, 7168], [52, 2562, 5124, 6152], [52, 2562, 5124, 6160], [52, 2562, 5124, 6176], [52, 2562, 5124, 6208], [52, 2562, 5124, 6272], [52, 2562, 5124, 6400], [52, 2562, 5248, 6148], [52, 2562, 5248, 6152], [52, 2562, 5248, 6160], [52, 2562, 5248, 6176], [52, 2562, 5248, 6208], [52, 2562, 5248, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2562_3104_4612.close
  · exact E19OutsideThreePart52_2562_3104_4616.close
  · exact E19OutsideThreePart52_2562_3104_4624.close
  · exact E19OutsideThreePart52_2562_3104_4640.close
  · exact E19OutsideThreePart52_2562_3104_4672.close
  · exact E19OutsideThreePart52_2562_3104_4736.close
  · exact E19OutsideThreePart52_2562_3104_4864.close
  · exact E19OutsideThreePart52_2562_3104_5122.close
  · exact E19OutsideThreePart52_2562_3104_5124.close
  · exact E19OutsideThreePart52_2562_3104_5128.close
  · exact E19OutsideThreePart52_2562_3104_5136.close
  · exact E19OutsideThreePart52_2562_3104_5184.close
  · exact E19OutsideThreePart52_2562_3104_5248.close
  · exact E19OutsideThreePart52_2562_3104_5376.close
  · exact E19OutsideThreePart52_2562_3104_6148.close
  · exact E19OutsideThreePart52_2562_3104_6152.close
  · exact E19OutsideThreePart52_2562_3104_6160.close
  · exact E19OutsideThreePart52_2562_3104_6208.close
  · exact E19OutsideThreePart52_2562_3104_6272.close
  · exact E19OutsideThreePart52_2562_3104_6400.close
  · exact E19OutsideThreePart52_2562_3328_4612.close
  · exact E19OutsideThreePart52_2562_3328_4616.close
  · exact E19OutsideThreePart52_2562_3328_4624.close
  · exact E19OutsideThreePart52_2562_3328_4640.close
  · exact E19OutsideThreePart52_2562_3328_4672.close
  · exact E19OutsideThreePart52_2562_3328_4736.close
  · exact E19OutsideThreePart52_2562_3328_4864.close
  · exact E19OutsideThreePart52_2562_3328_5122.close
  · exact E19OutsideThreePart52_2562_3328_5124.close
  · exact E19OutsideThreePart52_2562_3328_5128.close
  · exact E19OutsideThreePart52_2562_3328_5136.close
  · exact E19OutsideThreePart52_2562_3328_5152.close
  · exact E19OutsideThreePart52_2562_3328_5184.close
  · exact E19OutsideThreePart52_2562_3328_5248.close
  · exact E19OutsideThreePart52_2562_3328_6148.close
  · exact E19OutsideThreePart52_2562_3328_6152.close
  · exact E19OutsideThreePart52_2562_3328_6160.close
  · exact E19OutsideThreePart52_2562_3328_6176.close
  · exact E19OutsideThreePart52_2562_3328_6208.close
  · exact E19OutsideThreePart52_2562_3328_6272.close
  · exact E19OutsideThreePart52_2562_4672_5124.close
  · exact E19OutsideThreePart52_2562_4672_5136.close
  · exact E19OutsideThreePart52_2562_4672_5152.close
  · exact E19OutsideThreePart52_2562_4672_5248.close
  · exact E19OutsideThreePart52_2562_4672_5376.close
  · exact E19OutsideThreePart52_2562_4672_6148.close
  · exact E19OutsideThreePart52_2562_4672_6152.close
  · exact E19OutsideThreePart52_2562_4672_6160.close
  · exact E19OutsideThreePart52_2562_4672_6176.close
  · exact E19OutsideThreePart52_2562_4672_6272.close
  · exact E19OutsideThreePart52_2562_4672_6400.close
  · exact E19OutsideThreePart52_2562_4672_7168.close
  · exact E19OutsideThreePart52_2562_5124_6152.close
  · exact E19OutsideThreePart52_2562_5124_6160.close
  · exact E19OutsideThreePart52_2562_5124_6176.close
  · exact E19OutsideThreePart52_2562_5124_6208.close
  · exact E19OutsideThreePart52_2562_5124_6272.close
  · exact E19OutsideThreePart52_2562_5124_6400.close
  · exact E19OutsideThreePart52_2562_5248_6148.close
  · exact E19OutsideThreePart52_2562_5248_6152.close
  · exact E19OutsideThreePart52_2562_5248_6160.close
  · exact E19OutsideThreePart52_2562_5248_6176.close
  · exact E19OutsideThreePart52_2562_5248_6208.close
  · exact E19OutsideThreePart52_2562_5248_6400.close

end RangeProof3

namespace RangeProof4

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2562_3136_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4612


namespace E19OutsideThreePart52_2562_3136_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 24,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4616


namespace E19OutsideThreePart52_2562_3136_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4624


namespace E19OutsideThreePart52_2562_3136_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4640


namespace E19OutsideThreePart52_2562_3136_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4672


namespace E19OutsideThreePart52_2562_3136_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4736


namespace E19OutsideThreePart52_2562_3136_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_4864


namespace E19OutsideThreePart52_2562_3136_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5122


namespace E19OutsideThreePart52_2562_3136_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5124


namespace E19OutsideThreePart52_2562_3136_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5128


namespace E19OutsideThreePart52_2562_3136_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5136


namespace E19OutsideThreePart52_2562_3136_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5152


namespace E19OutsideThreePart52_2562_3136_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5248


namespace E19OutsideThreePart52_2562_3136_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_5376


namespace E19OutsideThreePart52_2562_3136_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_6148


namespace E19OutsideThreePart52_2562_3136_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_6152


namespace E19OutsideThreePart52_2562_3136_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_6160


namespace E19OutsideThreePart52_2562_3136_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_6176


namespace E19OutsideThreePart52_2562_3136_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_6272


namespace E19OutsideThreePart52_2562_3136_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3136, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3136, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3136_6400


namespace E19OutsideThreePart52_2562_3200_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 26,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4612


namespace E19OutsideThreePart52_2562_3200_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 24,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4616


namespace E19OutsideThreePart52_2562_3200_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4624


namespace E19OutsideThreePart52_2562_3200_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4640


namespace E19OutsideThreePart52_2562_3200_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4672


namespace E19OutsideThreePart52_2562_3200_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 26, .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4736


namespace E19OutsideThreePart52_2562_3200_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_4864


namespace E19OutsideThreePart52_2562_3200_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5122


namespace E19OutsideThreePart52_2562_3200_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5124


namespace E19OutsideThreePart52_2562_3200_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5128


namespace E19OutsideThreePart52_2562_3200_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5136


namespace E19OutsideThreePart52_2562_3200_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5152


namespace E19OutsideThreePart52_2562_3200_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5184


namespace E19OutsideThreePart52_2562_3200_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_5376


namespace E19OutsideThreePart52_2562_3200_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_6148


namespace E19OutsideThreePart52_2562_3200_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_6152


namespace E19OutsideThreePart52_2562_3200_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_6160


namespace E19OutsideThreePart52_2562_3200_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_6176


namespace E19OutsideThreePart52_2562_3200_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_6208


namespace E19OutsideThreePart52_2562_3200_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 3200, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 3200, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_3200_6400


namespace E19OutsideThreePart52_2562_4736_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_5124


namespace E19OutsideThreePart52_2562_4736_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_5136


namespace E19OutsideThreePart52_2562_4736_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_5152


namespace E19OutsideThreePart52_2562_4736_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_5184


namespace E19OutsideThreePart52_2562_4736_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_5376


namespace E19OutsideThreePart52_2562_4736_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_6148


namespace E19OutsideThreePart52_2562_4736_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_6152


namespace E19OutsideThreePart52_2562_4736_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_6160


namespace E19OutsideThreePart52_2562_4736_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_6176


namespace E19OutsideThreePart52_2562_4736_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_6208


namespace E19OutsideThreePart52_2562_4736_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_6400


namespace E19OutsideThreePart52_2562_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_4736_7168


namespace E19OutsideThreePart52_2562_5136_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5136, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5136, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5136_6148


namespace E19OutsideThreePart52_2562_5136_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5136, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5136, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5136_6152


namespace E19OutsideThreePart52_2562_5136_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5136, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5136, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5136_6176


namespace E19OutsideThreePart52_2562_5136_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5136, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5136, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5136_6208


namespace E19OutsideThreePart52_2562_5136_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5136, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5136, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5136_6272


namespace E19OutsideThreePart52_2562_5136_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5136, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5136, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5136_6400


namespace E19OutsideThreePart52_2562_5376_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5376, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5376, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5376_6148


namespace E19OutsideThreePart52_2562_5376_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5376, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5376, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5376_6152


namespace E19OutsideThreePart52_2562_5376_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5376, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5376, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5376_6160


namespace E19OutsideThreePart52_2562_5376_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5376, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5376, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5376_6176


namespace E19OutsideThreePart52_2562_5376_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5376, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5376, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5376_6208


namespace E19OutsideThreePart52_2562_5376_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2562, 5376, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2562, 5376, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2562_5376_6272

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.H4 := by
  intro xs hx
  change xs ∈ [[52, 2562, 3136, 4612], [52, 2562, 3136, 4616], [52, 2562, 3136, 4624], [52, 2562, 3136, 4640], [52, 2562, 3136, 4672], [52, 2562, 3136, 4736], [52, 2562, 3136, 4864], [52, 2562, 3136, 5122], [52, 2562, 3136, 5124], [52, 2562, 3136, 5128], [52, 2562, 3136, 5136], [52, 2562, 3136, 5152], [52, 2562, 3136, 5248], [52, 2562, 3136, 5376], [52, 2562, 3136, 6148], [52, 2562, 3136, 6152], [52, 2562, 3136, 6160], [52, 2562, 3136, 6176], [52, 2562, 3136, 6272], [52, 2562, 3136, 6400], [52, 2562, 3200, 4612], [52, 2562, 3200, 4616], [52, 2562, 3200, 4624], [52, 2562, 3200, 4640], [52, 2562, 3200, 4672], [52, 2562, 3200, 4736], [52, 2562, 3200, 4864], [52, 2562, 3200, 5122], [52, 2562, 3200, 5124], [52, 2562, 3200, 5128], [52, 2562, 3200, 5136], [52, 2562, 3200, 5152], [52, 2562, 3200, 5184], [52, 2562, 3200, 5376], [52, 2562, 3200, 6148], [52, 2562, 3200, 6152], [52, 2562, 3200, 6160], [52, 2562, 3200, 6176], [52, 2562, 3200, 6208], [52, 2562, 3200, 6400], [52, 2562, 4736, 5124], [52, 2562, 4736, 5136], [52, 2562, 4736, 5152], [52, 2562, 4736, 5184], [52, 2562, 4736, 5376], [52, 2562, 4736, 6148], [52, 2562, 4736, 6152], [52, 2562, 4736, 6160], [52, 2562, 4736, 6176], [52, 2562, 4736, 6208], [52, 2562, 4736, 6400], [52, 2562, 4736, 7168], [52, 2562, 5136, 6148], [52, 2562, 5136, 6152], [52, 2562, 5136, 6176], [52, 2562, 5136, 6208], [52, 2562, 5136, 6272], [52, 2562, 5136, 6400], [52, 2562, 5376, 6148], [52, 2562, 5376, 6152], [52, 2562, 5376, 6160], [52, 2562, 5376, 6176], [52, 2562, 5376, 6208], [52, 2562, 5376, 6272]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2562_3136_4612.close
  · exact E19OutsideThreePart52_2562_3136_4616.close
  · exact E19OutsideThreePart52_2562_3136_4624.close
  · exact E19OutsideThreePart52_2562_3136_4640.close
  · exact E19OutsideThreePart52_2562_3136_4672.close
  · exact E19OutsideThreePart52_2562_3136_4736.close
  · exact E19OutsideThreePart52_2562_3136_4864.close
  · exact E19OutsideThreePart52_2562_3136_5122.close
  · exact E19OutsideThreePart52_2562_3136_5124.close
  · exact E19OutsideThreePart52_2562_3136_5128.close
  · exact E19OutsideThreePart52_2562_3136_5136.close
  · exact E19OutsideThreePart52_2562_3136_5152.close
  · exact E19OutsideThreePart52_2562_3136_5248.close
  · exact E19OutsideThreePart52_2562_3136_5376.close
  · exact E19OutsideThreePart52_2562_3136_6148.close
  · exact E19OutsideThreePart52_2562_3136_6152.close
  · exact E19OutsideThreePart52_2562_3136_6160.close
  · exact E19OutsideThreePart52_2562_3136_6176.close
  · exact E19OutsideThreePart52_2562_3136_6272.close
  · exact E19OutsideThreePart52_2562_3136_6400.close
  · exact E19OutsideThreePart52_2562_3200_4612.close
  · exact E19OutsideThreePart52_2562_3200_4616.close
  · exact E19OutsideThreePart52_2562_3200_4624.close
  · exact E19OutsideThreePart52_2562_3200_4640.close
  · exact E19OutsideThreePart52_2562_3200_4672.close
  · exact E19OutsideThreePart52_2562_3200_4736.close
  · exact E19OutsideThreePart52_2562_3200_4864.close
  · exact E19OutsideThreePart52_2562_3200_5122.close
  · exact E19OutsideThreePart52_2562_3200_5124.close
  · exact E19OutsideThreePart52_2562_3200_5128.close
  · exact E19OutsideThreePart52_2562_3200_5136.close
  · exact E19OutsideThreePart52_2562_3200_5152.close
  · exact E19OutsideThreePart52_2562_3200_5184.close
  · exact E19OutsideThreePart52_2562_3200_5376.close
  · exact E19OutsideThreePart52_2562_3200_6148.close
  · exact E19OutsideThreePart52_2562_3200_6152.close
  · exact E19OutsideThreePart52_2562_3200_6160.close
  · exact E19OutsideThreePart52_2562_3200_6176.close
  · exact E19OutsideThreePart52_2562_3200_6208.close
  · exact E19OutsideThreePart52_2562_3200_6400.close
  · exact E19OutsideThreePart52_2562_4736_5124.close
  · exact E19OutsideThreePart52_2562_4736_5136.close
  · exact E19OutsideThreePart52_2562_4736_5152.close
  · exact E19OutsideThreePart52_2562_4736_5184.close
  · exact E19OutsideThreePart52_2562_4736_5376.close
  · exact E19OutsideThreePart52_2562_4736_6148.close
  · exact E19OutsideThreePart52_2562_4736_6152.close
  · exact E19OutsideThreePart52_2562_4736_6160.close
  · exact E19OutsideThreePart52_2562_4736_6176.close
  · exact E19OutsideThreePart52_2562_4736_6208.close
  · exact E19OutsideThreePart52_2562_4736_6400.close
  · exact E19OutsideThreePart52_2562_4736_7168.close
  · exact E19OutsideThreePart52_2562_5136_6148.close
  · exact E19OutsideThreePart52_2562_5136_6152.close
  · exact E19OutsideThreePart52_2562_5136_6176.close
  · exact E19OutsideThreePart52_2562_5136_6208.close
  · exact E19OutsideThreePart52_2562_5136_6272.close
  · exact E19OutsideThreePart52_2562_5136_6400.close
  · exact E19OutsideThreePart52_2562_5376_6148.close
  · exact E19OutsideThreePart52_2562_5376_6152.close
  · exact E19OutsideThreePart52_2562_5376_6160.close
  · exact E19OutsideThreePart52_2562_5376_6176.close
  · exact E19OutsideThreePart52_2562_5376_6208.close
  · exact E19OutsideThreePart52_2562_5376_6272.close

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H2_R1_H2_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4

/-! Erdős 19 degree-five star branch. -/
