import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1

private def keys1 : List (List Nat) := [[52, 2368, 2562, 3076], [52, 2368, 2562, 3080], [52, 2368, 2562, 3088], [52, 2368, 2562, 3104], [52, 2368, 2562, 3200], [52, 2368, 2562, 4612], [52, 2368, 2562, 4616], [52, 2368, 2562, 4624], [52, 2368, 2562, 4640], [52, 2368, 2562, 4672], [52, 2368, 2562, 4736], [52, 2368, 2562, 4864], [52, 2368, 2562, 5122], [52, 2368, 2562, 5124], [52, 2368, 2562, 5128], [52, 2368, 2562, 5136], [52, 2368, 2562, 5152], [52, 2368, 2562, 5184], [52, 2368, 2562, 5248], [52, 2368, 2562, 5376], [52, 2368, 2562, 6148], [52, 2368, 2562, 6152], [52, 2368, 2562, 6160], [52, 2368, 2562, 6176], [52, 2368, 2562, 6272], [52, 2368, 2562, 7168]]
private def keys2 : List (List Nat) := [[52, 2368, 2564, 3088], [52, 2368, 2564, 3104], [52, 2368, 2564, 3200], [52, 2368, 2564, 4610], [52, 2368, 2564, 4616], [52, 2368, 2564, 4624], [52, 2368, 2564, 4640], [52, 2368, 2564, 4672], [52, 2368, 2564, 4736], [52, 2368, 2564, 4864], [52, 2368, 2564, 5122], [52, 2368, 2564, 5124], [52, 2368, 2564, 5128], [52, 2368, 2564, 5136], [52, 2368, 2564, 5152], [52, 2368, 2564, 5184], [52, 2368, 2564, 5248], [52, 2368, 2564, 5376], [52, 2368, 2564, 6146], [52, 2368, 2564, 6152], [52, 2368, 2564, 6160], [52, 2368, 2564, 6176], [52, 2368, 2564, 6272], [52, 2368, 2564, 7168]]
private def keys3 : List (List Nat) := [[52, 2368, 2592, 3200], [52, 2368, 2592, 4610], [52, 2368, 2592, 4612], [52, 2368, 2592, 4672], [52, 2368, 2592, 4736], [52, 2368, 2592, 4864], [52, 2368, 2592, 5122], [52, 2368, 2592, 5124], [52, 2368, 2592, 5152], [52, 2368, 2592, 5184], [52, 2368, 2592, 5248], [52, 2368, 2592, 5376], [52, 2368, 2592, 6146], [52, 2368, 2592, 6148], [52, 2368, 2592, 6272], [52, 2368, 2592, 7168], [52, 2368, 4612, 5136], [52, 2368, 4612, 5152], [52, 2368, 4612, 5184], [52, 2368, 4612, 5248], [52, 2368, 4612, 5376], [52, 2368, 4612, 6146], [52, 2368, 4612, 6152], [52, 2368, 4612, 6160], [52, 2368, 4612, 6176], [52, 2368, 4612, 6272], [52, 2368, 4612, 7168], [52, 2368, 4672, 5248], [52, 2368, 4672, 5376], [52, 2368, 4672, 6146], [52, 2368, 4672, 6148], [52, 2368, 4672, 6176], [52, 2368, 4672, 6272], [52, 2368, 4672, 7168], [52, 2368, 4864, 6146], [52, 2368, 4864, 6148], [52, 2368, 4864, 6176], [52, 2368, 4864, 6272], [52, 2368, 4864, 7168]]
private def keys4 : List (List Nat) := [[52, 2368, 2688, 4610], [52, 2368, 2688, 4612], [52, 2368, 2688, 4640], [52, 2368, 2688, 4672], [52, 2368, 2688, 4864], [52, 2368, 2688, 5122], [52, 2368, 2688, 5124], [52, 2368, 2688, 5152], [52, 2368, 2688, 5184], [52, 2368, 2688, 5248], [52, 2368, 2688, 5376], [52, 2368, 2688, 6146], [52, 2368, 2688, 6148], [52, 2368, 2688, 6176], [52, 2368, 2688, 7168], [52, 2368, 4610, 5124], [52, 2368, 4610, 5128], [52, 2368, 4610, 5136], [52, 2368, 4610, 5152], [52, 2368, 4610, 5184], [52, 2368, 4610, 5248], [52, 2368, 4610, 5376], [52, 2368, 4610, 6148], [52, 2368, 4610, 6152], [52, 2368, 4610, 6160], [52, 2368, 4610, 6176], [52, 2368, 4610, 6272], [52, 2368, 4610, 7168], [52, 2368, 4640, 5184], [52, 2368, 4640, 5248], [52, 2368, 4640, 5376], [52, 2368, 4640, 6146], [52, 2368, 4640, 6148], [52, 2368, 4640, 6272], [52, 2368, 4640, 7168], [52, 2368, 4736, 5376], [52, 2368, 4736, 6146], [52, 2368, 4736, 6148], [52, 2368, 4736, 6176], [52, 2368, 4736, 7168]]

private def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
private def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
private def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
private def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1.H3 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2368])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2368])).mp
    (from_cover_form_goal 0 4 [52,2368] [2562, 2564, 2592, 2688, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6176, 6272, 6656] [0, 0, 24, 24, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 0, 2] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2368] [2562, 2564, 2592, 2688, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6176, 6272, 6656])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,2562])).mp
      (from_cover_form_goal 0 3 [52,2368,2562] [3076, 3080, 3088, 3104, 3200, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,2562] [3076, 3080, 3088, 3104, 3200, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3076, 3080, 3088, 3104, 3200, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2368,2562,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,2562,a])).mp
      (h1 [52,2368,2562,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,2564])).mp
      (from_cover_form_goal 0 3 [52,2368,2564] [3088, 3104, 3200, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 7168] [2, 26, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,2564] [3088, 3104, 3200, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3088, 3104, 3200, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2368,2564,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,2564,a])).mp
      (h2 [52,2368,2564,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,2592])).mp
      (from_cover_form_goal 0 3 [52,2368,2592] [3200, 4610, 4612, 4672, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6272, 7168] [2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,2592] [3200, 4610, 4612, 4672, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3200, 4610, 4612, 4672, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2368,2592,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,2592,a])).mp
      (h3 [52,2368,2592,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,2688])).mp
      (from_cover_form_goal 0 3 [52,2368,2688] [4610, 4612, 4640, 4672, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6176, 7168] [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,2688] [4610, 4612, 4640, 4672, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6176, 7168])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4640, 4672, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6176, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2368,2688,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,2688,a])).mp
      (h4 [52,2368,2688,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,4610])).mp
      (from_cover_form_goal 0 3 [52,2368,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2368,4610,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,4610,a])).mp
      (h4 [52,2368,4610,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,4612])).mp
      (from_cover_form_goal 0 3 [52,2368,4612] [5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 7168] [2, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,4612] [5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2368,4612,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,4612,a])).mp
      (h3 [52,2368,4612,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,4640])).mp
      (from_cover_form_goal 0 3 [52,2368,4640] [5184, 5248, 5376, 6146, 6148, 6272, 7168] [2, 2, 2, 2, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,4640] [5184, 5248, 5376, 6146, 6148, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5184, 5248, 5376, 6146, 6148, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2368,4640,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,4640,a])).mp
      (h4 [52,2368,4640,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,4672])).mp
      (from_cover_form_goal 0 3 [52,2368,4672] [5248, 5376, 6146, 6148, 6176, 6272, 7168] [2, 2, 2, 2, 2, 0, 0, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,4672] [5248, 5376, 6146, 6148, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5248, 5376, 6146, 6148, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2368,4672,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,4672,a])).mp
      (h3 [52,2368,4672,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,4736])).mp
      (from_cover_form_goal 0 3 [52,2368,4736] [5376, 6146, 6148, 6176, 7168] [2, 2, 2, 2, 2, 2, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,4736] [5376, 6146, 6148, 6176, 7168])).mpr
    intro a ha ht
    have hkeys : ([5376, 6146, 6148, 6176, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2368,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,4736,a])).mp
      (h4 [52,2368,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,4864])).mp
      (from_cover_form_goal 0 3 [52,2368,4864] [6146, 6148, 6176, 6272, 7168] [2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,4864] [6146, 6148, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([6146, 6148, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2368,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2368,4864,a])).mp
      (h3 [52,2368,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,6146])).mp
      (from_cover_form_goal 0 3 [52,2368,6146] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,6146] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,6148])).mp
      (from_cover_form_goal 0 3 [52,2368,6148] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,6148] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,6176])).mp
      (from_cover_form_goal 0 3 [52,2368,6176] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,6176] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,6272])).mp
      (from_cover_form_goal 0 3 [52,2368,6272] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,6272] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2368,6656])).mp
      (from_cover_form_goal 0 3 [52,2368,6656] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2368,6656] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1

namespace RangeProof1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2368_2562_3076

private def tables : List (Nat × List (Nat × Nat)) := [
  (24337979034115, [(10,0xe201001820010540004148001051000414021004c004012801004880081208)]),
  (72784164170886, [(10,0x10620044181001060200c1420002500820128021049000032204004840003204)]),
  (76554918471945, [(7,0x8018200406022001410000cc000412800104900041220)]),
  (74054501095692, [(9,0x21880008602008150080050810014100804a002012408004880201208)]),
  (54168171464850, [(13,0x3810008602040150010052004014401005040041408800500820128040049000412200104820041204)]),
  (10146895575059, [(6,0x8604010142080050210013000014820081204)]),
  (17839650222357, [(10,0x86200011808400540010148002050400034081004c004012201004840201204)]),
  (90933947275545, [(8,0x406040011808010520004142001050200034020084c00801220)]),
  (61936460503838, [(9,0x118804006080021500200520000942000250410013000014840101208)]),
  (83911046937377, [(3,0x218808005100081210)]),
  (44137844840994, [(4,0x46080201500000d200401240)]),
  (90341450127420, [(5,0x10188000260800214080044a01001240)]),
  (48741732091453, [(6,0x2608200150010052001014402004840801204)]),
  (71812416523328, [(3,0x118202005020201300)]),
  (14381783662925, [(4,0x8060808014102005020009204)]),
  (29484021552335, [(3,0x201810000d102001300)]),
  (1498090416980, [(5,0x20182008060201014400405008041210)]),
  (98137352712925, [(3,0x4018080025100081300)]),
  (47900188553954, [(3,0x38200025008005240)]),
  (63819113058533, [(3,0x4018200205020011210)]),
  (111883999616112, [(3,0x98200085008201204)]),
  (40344812925298, [(3,0x58800025100101204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 3076]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 3076] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_3076


namespace E19OutsideThreePart52_2368_2562_3080

private def tables : List (Nat × List (Nat × Nat)) := [
  (64921940401152, [(9,0x80188000860800814801005080401410000d0080412400804841001204)]),
  (24378781215235, [(9,0x38804006080041480200510004142000150102014021004880081208)]),
  (28803564995718, [(9,0x401810110601020148001050800094020104900003220000c840003208)]),
  (89221045463049, [(11,0x2001810400601000350000252000094200104a0004124001048800412100104821001204)]),
  (71794717247634, [(3,0x38100015010041208)]),
  (84888364647064, [(7,0x58804006080021500000ca00003240000c880003208)]),
  (82137587409177, [(3,0x101810000d008005204)]),
  (99762326342043, [(6,0x8006202001820000e0100114400024880009204)]),
  (79238477126178, [(7,0x1418800046080201500000d1000414041004840401204)]),
  (13267828853540, [(4,0x860400034400014880101208)]),
  (62227048774072, [(3,0x4018042005100011210)]),
  (44127031605692, [(3,0x20018100805100011204)]),
  (92483851683389, [(3,0x98040405100041208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x1a00)] []), .inr (ends [(3,0x0)] []), .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inr [],
  .inl 25,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 3080]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 3080] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_3080


namespace E19OutsideThreePart52_2368_2562_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (74400117840387, [(10,0xe201001820800540004148000251000414021004c004012801004880081208)]),
  (20007337755782, [(10,0x906200441804080520004142080050202012800104900003220000c840003208)]),
  (94147372951817, [(10,0x10060801018080805020021402000cc0004128001049000412200104840801204)]),
  (12413222715660, [(8,0x8620002180800254020014200804a002012408004880201204)]),
  (2838120108813, [(8,0x16201001820080601008144008050080092800024880009210)]),
  (53582419052945, [(12,0x10060800418080046011001500040520040142000450101014020804a002012400104820201204)]),
  (10187706353810, [(11,0x218082006010401500100520040144002050820014020804a000412200104840041208)]),
  (26644870109461, [(11,0x2188000860200818044005400081480020510000340802050084013008004840201204)]),
  (10652732301976, [(6,0x40062010018200085400081402000c900801210)]),
  (2972750405913, [(3,0x20018802005010081220)]),
  (53140503796510, [(4,0x462000118080025081001300)]),
  (99300856124575, [(4,0x260108014200805008005300)]),
  (72741886935718, [(5,0x588020060204014040204880041210)]),
  (52864937924904, [(3,0x8018048005200005300)]),
  (66358590774703, [(3,0x818200045100101204)]),
  (11294338191796, [(7,0x988000260820014800c050110013001004840101208)]),
  (80150885442747, [(3,0x418088005010101300)]),
  (19972705949756, [(3,0x101880000d011001240)]),
  (30030978323520, [(3,0x20018040025100201300)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_3088


namespace E19OutsideThreePart52_2368_2562_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (14939317120257, [(11,0x418800406042001808020520000340800250100814020014a000052400044880005204)]),
  (24378781215235, [(11,0x38800016010041480200510004141002050202014021004c004012801004880081208)]),
  (2407803654789, [(12,0x262000098082005400081480080510020141020050102014020104c008012802004880003204)]),
  (72784166027910, [(12,0x10062000418101106010041500010504004140400250082012802104900003220000c840003208)]),
  (20556700719880, [(5,0x388008060108014400045021001210)]),
  (14982267316489, [(7,0x80181004060208018048005040201408000cc00041240)]),
  (26644870109461, [(9,0x20018100086021001500080501040130010048820012100044820201204)]),
  (18371064169366, [(6,0x400604100180408052000814021004c00011240)]),
  (10672151855768, [(7,0x10180800854000214400085008003280000c900801210)]),
  (109454290724271, [(3,0x10018101005402001240)]),
  (63953171060796, [(3,0x2001810000d400011280)]),
  (12438792279104, [(5,0x2181000251002013000044820401204)]),
  (55807816261829, [(4,0x2006040005440000ca00003220)]),
  (40352043556170, [(3,0x1018044005200201210)]),
  (22895740982608, [(3,0x818100085200009208)]),
  (100697171009618, [(3,0x8018080405200201210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_3104


namespace E19OutsideThreePart52_2368_2562_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (107968001115270, [(9,0x401810110601004142004050100094022104900003220000c840003208)]),
  (103492953352457, [(12,0x200608080181004060208018048005040201408000cc0004128001049000412200104841001204)]),
  (12481925415180, [(7,0x2180802054020014200804a002012408004880201204)]),
  (106944729598098, [(12,0xe0400218080016010401500100510008142010050400054040804a010012400104880041208)]),
  (97013614287125, [(5,0x1180802060100054201004c02001210)]),
  (63380105855640, [(10,0x400608100180810051000214040085008003300000ca00003240000c880003208)]),
  (64545401364761, [(3,0x801804000d008005280)]),
  (61935789415198, [(6,0x1604002150000250800814044004c00081204)]),
  (49138077599136, [(9,0x8098200086040801808002540008141002050081012800104820009204)]),
  (12168317160740, [(7,0x118100046020021500000d1000094020404840201204)]),
  (107926317580966, [(3,0x8018081005010041210)]),
  (3685706728620, [(6,0x800608010180420051000054020104c00101204)]),
  (92102354412975, [(3,0x10018100045008021300)]),
  (61663193342257, [(6,0x1608000581000851000114020804c00041210)]),
  (39214218156092, [(3,0x9820000d401001240)]),
  (111266652795850, [(4,0x4060100035000085100201210)]),
  (76046108635470, [(3,0x218200205400003210)]),
  (109493129814098, [(3,0x218200015010201210)]),
  (88906765800410, [(3,0x98200045400021204)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_3200


namespace E19OutsideThreePart52_2368_2562_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4612


namespace E19OutsideThreePart52_2368_2562_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4616


namespace E19OutsideThreePart52_2368_2562_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4624


namespace E19OutsideThreePart52_2368_2562_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4640


namespace E19OutsideThreePart52_2368_2562_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4672


namespace E19OutsideThreePart52_2368_2562_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4736


namespace E19OutsideThreePart52_2368_2562_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_4864


namespace E19OutsideThreePart52_2368_2562_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5122


namespace E19OutsideThreePart52_2368_2562_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5124


namespace E19OutsideThreePart52_2368_2562_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5128


namespace E19OutsideThreePart52_2368_2562_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5136


namespace E19OutsideThreePart52_2368_2562_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5152


namespace E19OutsideThreePart52_2368_2562_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5184


namespace E19OutsideThreePart52_2368_2562_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5248


namespace E19OutsideThreePart52_2368_2562_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_5376


namespace E19OutsideThreePart52_2368_2562_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_6148


namespace E19OutsideThreePart52_2368_2562_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_6152


namespace E19OutsideThreePart52_2368_2562_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_6160


namespace E19OutsideThreePart52_2368_2562_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_6176


namespace E19OutsideThreePart52_2368_2562_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_6272


namespace E19OutsideThreePart52_2368_2562_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2562, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2562, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2562_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1.H1 := by
  intro xs hx
  change xs ∈ [[52, 2368, 2562, 3076], [52, 2368, 2562, 3080], [52, 2368, 2562, 3088], [52, 2368, 2562, 3104], [52, 2368, 2562, 3200], [52, 2368, 2562, 4612], [52, 2368, 2562, 4616], [52, 2368, 2562, 4624], [52, 2368, 2562, 4640], [52, 2368, 2562, 4672], [52, 2368, 2562, 4736], [52, 2368, 2562, 4864], [52, 2368, 2562, 5122], [52, 2368, 2562, 5124], [52, 2368, 2562, 5128], [52, 2368, 2562, 5136], [52, 2368, 2562, 5152], [52, 2368, 2562, 5184], [52, 2368, 2562, 5248], [52, 2368, 2562, 5376], [52, 2368, 2562, 6148], [52, 2368, 2562, 6152], [52, 2368, 2562, 6160], [52, 2368, 2562, 6176], [52, 2368, 2562, 6272], [52, 2368, 2562, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2368_2562_3076.close
  · exact E19OutsideThreePart52_2368_2562_3080.close
  · exact E19OutsideThreePart52_2368_2562_3088.close
  · exact E19OutsideThreePart52_2368_2562_3104.close
  · exact E19OutsideThreePart52_2368_2562_3200.close
  · exact E19OutsideThreePart52_2368_2562_4612.close
  · exact E19OutsideThreePart52_2368_2562_4616.close
  · exact E19OutsideThreePart52_2368_2562_4624.close
  · exact E19OutsideThreePart52_2368_2562_4640.close
  · exact E19OutsideThreePart52_2368_2562_4672.close
  · exact E19OutsideThreePart52_2368_2562_4736.close
  · exact E19OutsideThreePart52_2368_2562_4864.close
  · exact E19OutsideThreePart52_2368_2562_5122.close
  · exact E19OutsideThreePart52_2368_2562_5124.close
  · exact E19OutsideThreePart52_2368_2562_5128.close
  · exact E19OutsideThreePart52_2368_2562_5136.close
  · exact E19OutsideThreePart52_2368_2562_5152.close
  · exact E19OutsideThreePart52_2368_2562_5184.close
  · exact E19OutsideThreePart52_2368_2562_5248.close
  · exact E19OutsideThreePart52_2368_2562_5376.close
  · exact E19OutsideThreePart52_2368_2562_6148.close
  · exact E19OutsideThreePart52_2368_2562_6152.close
  · exact E19OutsideThreePart52_2368_2562_6160.close
  · exact E19OutsideThreePart52_2368_2562_6176.close
  · exact E19OutsideThreePart52_2368_2562_6272.close
  · exact E19OutsideThreePart52_2368_2562_7168.close

end RangeProof1

namespace RangeProof2

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2368_2564_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (107942201797123, [(8,0xe200201802010520000944001050804012200204820401202)]),
  (81022482524421, [(4,0x20062002014040805008041208)]),
  (55766409923473, [(9,0x58801006080801802400540001140440050082012800804900201208)]),
  (59071336263957, [(10,0x86200021808008600900150004052000034080404a004012201004840401202)]),
  (11565219913752, [(9,0x10018804006080101808020600802150000851002014201004900003210)]),
  (1997717167267, [(9,0x101880010608000980820052010014401005010003240000c820003202)]),
  (81986768718628, [(5,0x200188000160800218020805010101210)]),
  (81709787533862, [(7,0x81820400600800348020050200412400104840041202)]),
  (58912251877672, [(5,0x80182004060210015000015080021202)]),
  (22822064775365, [(3,0x1018080015100003220)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inr (ends [(4,0x1a00)] []), .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inl 25,
  .inr [],
  .inl 25,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_3088


namespace E19OutsideThreePart52_2368_2564_3104

private def tables : List (Nat × List (Nat × Nat)) := [
  (24344421476867, [(13,0x388008060080415000105200041440010504008140808050084013001004a004012200204820201202)]),
  (5706338543877, [(6,0x10060082014040104c000412800104880041208)]),
  (73806139402505, [(10,0x2006040101808200600800544080050400033000104a000412400104880041210)]),
  (103601557188885, [(14,0x862000218080086008101480020504000340808050100034021004c0010128010048804012100204820401202)]),
  (18371064169366, [(12,0x8062010018104006021001802080520000340804050100814022004a000112400204880081208)]),
  (17857826232855, [(4,0x460401014800405010005202)]),
  (11771378294808, [(6,0x40062001018080085400021440000c900801210)]),
  (62475226888606, [(5,0x1181040050200814041004c00401202)]),
  (108546979347233, [(3,0x818100085008005220)]),
  (98754740378787, [(6,0x10604000980801054008014800014c00003202)]),
  (76487258216744, [(5,0x381004060200814400404820021202)]),
  (111640431173039, [(5,0x9880000e0084015004005042001240)]),
  (45446148949053, [(8,0x806042001500002500a0013002004a000812400104820801202)]),
  (31212518352073, [(5,0x10181000160204015000044a00041220)]),
  (41586763861327, [(3,0x20018020015400801210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 3104]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 3104] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_3104


namespace E19OutsideThreePart52_2368_2564_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (41965061678595, [(11,0x81808080600800944040050800414021004c0040128010048800212100204820401202)]),
  (49686819907845, [(11,0x100181010060082015000085100801420080504000340408050080413000104880041208)]),
  (111189668964617, [(10,0x406020801500200508080141020050080033000104a000412400104880041210)]),
  (75903423071114, [(8,0x100608040180202050400414080044c000052800044880081210)]),
  (64479617507352, [(10,0x4006081001808020600840144008050800214040085008003300000c900101208)]),
  (45289786901920, [(12,0x200608002181020060200095000205080081410004501008140210049000032200104820005202)]),
  (18299321588258, [(8,0x460800418020805400003440000d0080412801004900401202)]),
  (98754337725603, [(4,0x260220018021005010041280)]),
  (14917096229668, [(10,0x46040041802008540000344000250200094020204c001012800014880101210)]),
  (107926318666278, [(5,0x8182020050204014040024a00041202)]),
  (67453539196335, [(3,0x38024005042001240)]),
  (64411930462513, [(6,0x1604002144000450800114081004a00401202)]),
  (62992692045111, [(3,0x8018104005010005280)]),
  (39214125896124, [(4,0x26080801810000d021001240)]),
  (6705132348994, [(3,0x98024005020003240)]),
  (77144680739150, [(4,0x860800815004005100003210)]),
  (84918568496731, [(5,0x2182000860080114040405008003210)]),
  (66042132511458, [(3,0x8018080105010101210)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_3200


namespace E19OutsideThreePart52_2368_2564_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4610


namespace E19OutsideThreePart52_2368_2564_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4616


namespace E19OutsideThreePart52_2368_2564_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4624


namespace E19OutsideThreePart52_2368_2564_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4640


namespace E19OutsideThreePart52_2368_2564_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4672


namespace E19OutsideThreePart52_2368_2564_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4736


namespace E19OutsideThreePart52_2368_2564_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_4864


namespace E19OutsideThreePart52_2368_2564_5122

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5122


namespace E19OutsideThreePart52_2368_2564_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5124


namespace E19OutsideThreePart52_2368_2564_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5128


namespace E19OutsideThreePart52_2368_2564_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5136


namespace E19OutsideThreePart52_2368_2564_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5152


namespace E19OutsideThreePart52_2368_2564_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5184


namespace E19OutsideThreePart52_2368_2564_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5248


namespace E19OutsideThreePart52_2368_2564_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_5376


namespace E19OutsideThreePart52_2368_2564_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_6146


namespace E19OutsideThreePart52_2368_2564_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_6152


namespace E19OutsideThreePart52_2368_2564_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_6160


namespace E19OutsideThreePart52_2368_2564_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_6176


namespace E19OutsideThreePart52_2368_2564_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_6272


namespace E19OutsideThreePart52_2368_2564_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2564, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2564, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2564_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 2368, 2564, 3088], [52, 2368, 2564, 3104], [52, 2368, 2564, 3200], [52, 2368, 2564, 4610], [52, 2368, 2564, 4616], [52, 2368, 2564, 4624], [52, 2368, 2564, 4640], [52, 2368, 2564, 4672], [52, 2368, 2564, 4736], [52, 2368, 2564, 4864], [52, 2368, 2564, 5122], [52, 2368, 2564, 5124], [52, 2368, 2564, 5128], [52, 2368, 2564, 5136], [52, 2368, 2564, 5152], [52, 2368, 2564, 5184], [52, 2368, 2564, 5248], [52, 2368, 2564, 5376], [52, 2368, 2564, 6146], [52, 2368, 2564, 6152], [52, 2368, 2564, 6160], [52, 2368, 2564, 6176], [52, 2368, 2564, 6272], [52, 2368, 2564, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2368_2564_3088.close
  · exact E19OutsideThreePart52_2368_2564_3104.close
  · exact E19OutsideThreePart52_2368_2564_3200.close
  · exact E19OutsideThreePart52_2368_2564_4610.close
  · exact E19OutsideThreePart52_2368_2564_4616.close
  · exact E19OutsideThreePart52_2368_2564_4624.close
  · exact E19OutsideThreePart52_2368_2564_4640.close
  · exact E19OutsideThreePart52_2368_2564_4672.close
  · exact E19OutsideThreePart52_2368_2564_4736.close
  · exact E19OutsideThreePart52_2368_2564_4864.close
  · exact E19OutsideThreePart52_2368_2564_5122.close
  · exact E19OutsideThreePart52_2368_2564_5124.close
  · exact E19OutsideThreePart52_2368_2564_5128.close
  · exact E19OutsideThreePart52_2368_2564_5136.close
  · exact E19OutsideThreePart52_2368_2564_5152.close
  · exact E19OutsideThreePart52_2368_2564_5184.close
  · exact E19OutsideThreePart52_2368_2564_5248.close
  · exact E19OutsideThreePart52_2368_2564_5376.close
  · exact E19OutsideThreePart52_2368_2564_6146.close
  · exact E19OutsideThreePart52_2368_2564_6152.close
  · exact E19OutsideThreePart52_2368_2564_6160.close
  · exact E19OutsideThreePart52_2368_2564_6176.close
  · exact E19OutsideThreePart52_2368_2564_6272.close
  · exact E19OutsideThreePart52_2368_2564_7168.close

end RangeProof2

namespace RangeProof3

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2368_2592_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (38153017236480, [(8,0x46040801808040540040142010050410014020404c00005204)]),
  (35393168740997, [(11,0x1001810002602080180410060082015002005080201410000d0102014020104c00801204)]),
  (79380572805896, [(10,0x1060402018040086008009500200510008140400850090012801004811001202)]),
  (111739290560777, [(9,0x8018100406020801804200600820140840050100412800104900021202)]),
  (76459570938762, [(6,0x100601040180201050800414080024a00003204)]),
  (111892531923090, [(5,0x381000160100814201005040201202)]),
  (103601557256469, [(8,0x860200818040015080081410000d0084013000404a00401202)]),
  (1878389752726, [(3,0x10018081005400041202)]),
  (63380105879576, [(9,0x1001808002601008180210051000214200085008003300000c900003204)]),
  (40356949287193, [(3,0x1018100105020005204)]),
  (61625266480559, [(6,0x40060408018040106008401500004500a001240)]),
  (38025035326513, [(3,0x1018082005100401202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inl 0,
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_3200


namespace E19OutsideThreePart52_2368_2592_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_4610


namespace E19OutsideThreePart52_2368_2592_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_4612


namespace E19OutsideThreePart52_2368_2592_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_4672


namespace E19OutsideThreePart52_2368_2592_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_4736


namespace E19OutsideThreePart52_2368_2592_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_4864


namespace E19OutsideThreePart52_2368_2592_5122

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_5122


namespace E19OutsideThreePart52_2368_2592_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_5124


namespace E19OutsideThreePart52_2368_2592_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_5152


namespace E19OutsideThreePart52_2368_2592_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_5184


namespace E19OutsideThreePart52_2368_2592_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_5248


namespace E19OutsideThreePart52_2368_2592_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_5376


namespace E19OutsideThreePart52_2368_2592_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_6146


namespace E19OutsideThreePart52_2368_2592_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_6148


namespace E19OutsideThreePart52_2368_2592_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_6272


namespace E19OutsideThreePart52_2368_2592_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2592, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2592, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2592_7168


namespace E19OutsideThreePart52_2368_4612_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inl 25,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_5136


namespace E19OutsideThreePart52_2368_4612_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_5152


namespace E19OutsideThreePart52_2368_4612_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_5184


namespace E19OutsideThreePart52_2368_4612_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_5248


namespace E19OutsideThreePart52_2368_4612_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_5376


namespace E19OutsideThreePart52_2368_4612_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_6146


namespace E19OutsideThreePart52_2368_4612_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_6152


namespace E19OutsideThreePart52_2368_4612_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_6160


namespace E19OutsideThreePart52_2368_4612_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_6176


namespace E19OutsideThreePart52_2368_4612_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_6272


namespace E19OutsideThreePart52_2368_4612_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4612, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4612, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4612_7168


namespace E19OutsideThreePart52_2368_4672_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_5248


namespace E19OutsideThreePart52_2368_4672_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_5376


namespace E19OutsideThreePart52_2368_4672_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_6146


namespace E19OutsideThreePart52_2368_4672_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_6148


namespace E19OutsideThreePart52_2368_4672_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_6176


namespace E19OutsideThreePart52_2368_4672_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_6272


namespace E19OutsideThreePart52_2368_4672_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4672, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4672, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4672_7168


namespace E19OutsideThreePart52_2368_4864_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4864, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4864, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4864_6146


namespace E19OutsideThreePart52_2368_4864_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4864, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4864, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4864_6148


namespace E19OutsideThreePart52_2368_4864_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4864, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4864, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4864_6176


namespace E19OutsideThreePart52_2368_4864_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4864, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4864, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4864_6272


namespace E19OutsideThreePart52_2368_4864_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4864, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4864, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4864_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2368, 2592, 3200], [52, 2368, 2592, 4610], [52, 2368, 2592, 4612], [52, 2368, 2592, 4672], [52, 2368, 2592, 4736], [52, 2368, 2592, 4864], [52, 2368, 2592, 5122], [52, 2368, 2592, 5124], [52, 2368, 2592, 5152], [52, 2368, 2592, 5184], [52, 2368, 2592, 5248], [52, 2368, 2592, 5376], [52, 2368, 2592, 6146], [52, 2368, 2592, 6148], [52, 2368, 2592, 6272], [52, 2368, 2592, 7168], [52, 2368, 4612, 5136], [52, 2368, 4612, 5152], [52, 2368, 4612, 5184], [52, 2368, 4612, 5248], [52, 2368, 4612, 5376], [52, 2368, 4612, 6146], [52, 2368, 4612, 6152], [52, 2368, 4612, 6160], [52, 2368, 4612, 6176], [52, 2368, 4612, 6272], [52, 2368, 4612, 7168], [52, 2368, 4672, 5248], [52, 2368, 4672, 5376], [52, 2368, 4672, 6146], [52, 2368, 4672, 6148], [52, 2368, 4672, 6176], [52, 2368, 4672, 6272], [52, 2368, 4672, 7168], [52, 2368, 4864, 6146], [52, 2368, 4864, 6148], [52, 2368, 4864, 6176], [52, 2368, 4864, 6272], [52, 2368, 4864, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2368_2592_3200.close
  · exact E19OutsideThreePart52_2368_2592_4610.close
  · exact E19OutsideThreePart52_2368_2592_4612.close
  · exact E19OutsideThreePart52_2368_2592_4672.close
  · exact E19OutsideThreePart52_2368_2592_4736.close
  · exact E19OutsideThreePart52_2368_2592_4864.close
  · exact E19OutsideThreePart52_2368_2592_5122.close
  · exact E19OutsideThreePart52_2368_2592_5124.close
  · exact E19OutsideThreePart52_2368_2592_5152.close
  · exact E19OutsideThreePart52_2368_2592_5184.close
  · exact E19OutsideThreePart52_2368_2592_5248.close
  · exact E19OutsideThreePart52_2368_2592_5376.close
  · exact E19OutsideThreePart52_2368_2592_6146.close
  · exact E19OutsideThreePart52_2368_2592_6148.close
  · exact E19OutsideThreePart52_2368_2592_6272.close
  · exact E19OutsideThreePart52_2368_2592_7168.close
  · exact E19OutsideThreePart52_2368_4612_5136.close
  · exact E19OutsideThreePart52_2368_4612_5152.close
  · exact E19OutsideThreePart52_2368_4612_5184.close
  · exact E19OutsideThreePart52_2368_4612_5248.close
  · exact E19OutsideThreePart52_2368_4612_5376.close
  · exact E19OutsideThreePart52_2368_4612_6146.close
  · exact E19OutsideThreePart52_2368_4612_6152.close
  · exact E19OutsideThreePart52_2368_4612_6160.close
  · exact E19OutsideThreePart52_2368_4612_6176.close
  · exact E19OutsideThreePart52_2368_4612_6272.close
  · exact E19OutsideThreePart52_2368_4612_7168.close
  · exact E19OutsideThreePart52_2368_4672_5248.close
  · exact E19OutsideThreePart52_2368_4672_5376.close
  · exact E19OutsideThreePart52_2368_4672_6146.close
  · exact E19OutsideThreePart52_2368_4672_6148.close
  · exact E19OutsideThreePart52_2368_4672_6176.close
  · exact E19OutsideThreePart52_2368_4672_6272.close
  · exact E19OutsideThreePart52_2368_4672_7168.close
  · exact E19OutsideThreePart52_2368_4864_6146.close
  · exact E19OutsideThreePart52_2368_4864_6148.close
  · exact E19OutsideThreePart52_2368_4864_6176.close
  · exact E19OutsideThreePart52_2368_4864_6272.close
  · exact E19OutsideThreePart52_2368_4864_7168.close

end RangeProof3

namespace RangeProof4

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2368_2688_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_4610


namespace E19OutsideThreePart52_2368_2688_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_4612


namespace E19OutsideThreePart52_2368_2688_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_4640


namespace E19OutsideThreePart52_2368_2688_4672

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_4672


namespace E19OutsideThreePart52_2368_2688_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_4864


namespace E19OutsideThreePart52_2368_2688_5122

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_5122


namespace E19OutsideThreePart52_2368_2688_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_5124


namespace E19OutsideThreePart52_2368_2688_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_5152


namespace E19OutsideThreePart52_2368_2688_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_5184


namespace E19OutsideThreePart52_2368_2688_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_5248


namespace E19OutsideThreePart52_2368_2688_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_5376


namespace E19OutsideThreePart52_2368_2688_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_6146


namespace E19OutsideThreePart52_2368_2688_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_6148


namespace E19OutsideThreePart52_2368_2688_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_6176


namespace E19OutsideThreePart52_2368_2688_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 2688, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 2688, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_2688_7168


namespace E19OutsideThreePart52_2368_4610_5124

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5124


namespace E19OutsideThreePart52_2368_4610_5128

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inl 25,
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5128


namespace E19OutsideThreePart52_2368_4610_5136

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5136


namespace E19OutsideThreePart52_2368_4610_5152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5152


namespace E19OutsideThreePart52_2368_4610_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5184


namespace E19OutsideThreePart52_2368_4610_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5248


namespace E19OutsideThreePart52_2368_4610_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_5376


namespace E19OutsideThreePart52_2368_4610_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_6148


namespace E19OutsideThreePart52_2368_4610_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_6152


namespace E19OutsideThreePart52_2368_4610_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_6160


namespace E19OutsideThreePart52_2368_4610_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_6176


namespace E19OutsideThreePart52_2368_4610_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_6272


namespace E19OutsideThreePart52_2368_4610_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4610, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4610, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4610_7168


namespace E19OutsideThreePart52_2368_4640_5184

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_5184


namespace E19OutsideThreePart52_2368_4640_5248

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_5248


namespace E19OutsideThreePart52_2368_4640_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_5376


namespace E19OutsideThreePart52_2368_4640_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_6146


namespace E19OutsideThreePart52_2368_4640_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_6148


namespace E19OutsideThreePart52_2368_4640_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_6272


namespace E19OutsideThreePart52_2368_4640_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4640, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4640, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4640_7168


namespace E19OutsideThreePart52_2368_4736_5376

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4736_5376


namespace E19OutsideThreePart52_2368_4736_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4736, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4736, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4736_6146


namespace E19OutsideThreePart52_2368_4736_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4736, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4736, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4736_6148


namespace E19OutsideThreePart52_2368_4736_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4736, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4736, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4736_6176


namespace E19OutsideThreePart52_2368_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2368, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2368, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2368_4736_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1.H4 := by
  intro xs hx
  change xs ∈ [[52, 2368, 2688, 4610], [52, 2368, 2688, 4612], [52, 2368, 2688, 4640], [52, 2368, 2688, 4672], [52, 2368, 2688, 4864], [52, 2368, 2688, 5122], [52, 2368, 2688, 5124], [52, 2368, 2688, 5152], [52, 2368, 2688, 5184], [52, 2368, 2688, 5248], [52, 2368, 2688, 5376], [52, 2368, 2688, 6146], [52, 2368, 2688, 6148], [52, 2368, 2688, 6176], [52, 2368, 2688, 7168], [52, 2368, 4610, 5124], [52, 2368, 4610, 5128], [52, 2368, 4610, 5136], [52, 2368, 4610, 5152], [52, 2368, 4610, 5184], [52, 2368, 4610, 5248], [52, 2368, 4610, 5376], [52, 2368, 4610, 6148], [52, 2368, 4610, 6152], [52, 2368, 4610, 6160], [52, 2368, 4610, 6176], [52, 2368, 4610, 6272], [52, 2368, 4610, 7168], [52, 2368, 4640, 5184], [52, 2368, 4640, 5248], [52, 2368, 4640, 5376], [52, 2368, 4640, 6146], [52, 2368, 4640, 6148], [52, 2368, 4640, 6272], [52, 2368, 4640, 7168], [52, 2368, 4736, 5376], [52, 2368, 4736, 6146], [52, 2368, 4736, 6148], [52, 2368, 4736, 6176], [52, 2368, 4736, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2368_2688_4610.close
  · exact E19OutsideThreePart52_2368_2688_4612.close
  · exact E19OutsideThreePart52_2368_2688_4640.close
  · exact E19OutsideThreePart52_2368_2688_4672.close
  · exact E19OutsideThreePart52_2368_2688_4864.close
  · exact E19OutsideThreePart52_2368_2688_5122.close
  · exact E19OutsideThreePart52_2368_2688_5124.close
  · exact E19OutsideThreePart52_2368_2688_5152.close
  · exact E19OutsideThreePart52_2368_2688_5184.close
  · exact E19OutsideThreePart52_2368_2688_5248.close
  · exact E19OutsideThreePart52_2368_2688_5376.close
  · exact E19OutsideThreePart52_2368_2688_6146.close
  · exact E19OutsideThreePart52_2368_2688_6148.close
  · exact E19OutsideThreePart52_2368_2688_6176.close
  · exact E19OutsideThreePart52_2368_2688_7168.close
  · exact E19OutsideThreePart52_2368_4610_5124.close
  · exact E19OutsideThreePart52_2368_4610_5128.close
  · exact E19OutsideThreePart52_2368_4610_5136.close
  · exact E19OutsideThreePart52_2368_4610_5152.close
  · exact E19OutsideThreePart52_2368_4610_5184.close
  · exact E19OutsideThreePart52_2368_4610_5248.close
  · exact E19OutsideThreePart52_2368_4610_5376.close
  · exact E19OutsideThreePart52_2368_4610_6148.close
  · exact E19OutsideThreePart52_2368_4610_6152.close
  · exact E19OutsideThreePart52_2368_4610_6160.close
  · exact E19OutsideThreePart52_2368_4610_6176.close
  · exact E19OutsideThreePart52_2368_4610_6272.close
  · exact E19OutsideThreePart52_2368_4610_7168.close
  · exact E19OutsideThreePart52_2368_4640_5184.close
  · exact E19OutsideThreePart52_2368_4640_5248.close
  · exact E19OutsideThreePart52_2368_4640_5376.close
  · exact E19OutsideThreePart52_2368_4640_6146.close
  · exact E19OutsideThreePart52_2368_4640_6148.close
  · exact E19OutsideThreePart52_2368_4640_6272.close
  · exact E19OutsideThreePart52_2368_4640_7168.close
  · exact E19OutsideThreePart52_2368_4736_5376.close
  · exact E19OutsideThreePart52_2368_4736_6146.close
  · exact E19OutsideThreePart52_2368_4736_6148.close
  · exact E19OutsideThreePart52_2368_4736_6176.close
  · exact E19OutsideThreePart52_2368_4736_7168.close

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1.H3 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H4_R2_H4_R1_H3_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4

/-! Erdős 19 degree-five star branch. -/
