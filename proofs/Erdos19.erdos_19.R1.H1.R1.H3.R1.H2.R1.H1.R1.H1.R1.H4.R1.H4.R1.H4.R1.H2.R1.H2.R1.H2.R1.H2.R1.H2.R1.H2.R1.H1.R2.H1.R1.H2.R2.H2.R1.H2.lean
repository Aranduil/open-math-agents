import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1

private def keys1 : List (List Nat) := [[52, 2336, 2562, 3076], [52, 2336, 2562, 3080], [52, 2336, 2562, 3088], [52, 2336, 2562, 3136], [52, 2336, 2562, 3200], [52, 2336, 2562, 4416], [52, 2336, 2562, 4612], [52, 2336, 2562, 4616], [52, 2336, 2562, 4624], [52, 2336, 2562, 4640], [52, 2336, 2562, 4672], [52, 2336, 2562, 4736], [52, 2336, 2562, 4864], [52, 2336, 2562, 5122], [52, 2336, 2562, 5124], [52, 2336, 2562, 5128], [52, 2336, 2562, 5136], [52, 2336, 2562, 5152], [52, 2336, 2562, 5184], [52, 2336, 2562, 5248], [52, 2336, 2562, 5376], [52, 2336, 2562, 6148], [52, 2336, 2562, 6152], [52, 2336, 2562, 6160], [52, 2336, 2562, 6208], [52, 2336, 2562, 6272], [52, 2336, 2562, 7168]]
private def keys2 : List (List Nat) := [[52, 2336, 2564, 3088], [52, 2336, 2564, 3136], [52, 2336, 2564, 3200], [52, 2336, 2564, 4416], [52, 2336, 2564, 4610], [52, 2336, 2564, 4616], [52, 2336, 2564, 4624], [52, 2336, 2564, 4640], [52, 2336, 2564, 4672], [52, 2336, 2564, 4736], [52, 2336, 2564, 4864], [52, 2336, 2564, 5122], [52, 2336, 2564, 5124], [52, 2336, 2564, 5128], [52, 2336, 2564, 5136], [52, 2336, 2564, 5152], [52, 2336, 2564, 5184], [52, 2336, 2564, 5248], [52, 2336, 2564, 5376], [52, 2336, 2564, 6146], [52, 2336, 2564, 6152], [52, 2336, 2564, 6160], [52, 2336, 2564, 6208], [52, 2336, 2564, 6272], [52, 2336, 2564, 7168]]
private def keys3 : List (List Nat) := [[52, 2336, 2624, 3200], [52, 2336, 2624, 4416], [52, 2336, 2624, 4610], [52, 2336, 2624, 4612], [52, 2336, 2624, 4640], [52, 2336, 2624, 4736], [52, 2336, 2624, 4864], [52, 2336, 2624, 5122], [52, 2336, 2624, 5124], [52, 2336, 2624, 5152], [52, 2336, 2624, 5184], [52, 2336, 2624, 5248], [52, 2336, 2624, 5376], [52, 2336, 2624, 6146], [52, 2336, 2624, 6148], [52, 2336, 2624, 6272], [52, 2336, 2624, 7168], [52, 2336, 4612, 5136], [52, 2336, 4612, 5152], [52, 2336, 4612, 5184], [52, 2336, 4612, 5248], [52, 2336, 4612, 5376], [52, 2336, 4612, 6146], [52, 2336, 4612, 6152], [52, 2336, 4612, 6160], [52, 2336, 4612, 6208], [52, 2336, 4612, 6272], [52, 2336, 4612, 7168], [52, 2336, 4640, 5184], [52, 2336, 4640, 5248], [52, 2336, 4640, 5376], [52, 2336, 4640, 6146], [52, 2336, 4640, 6148], [52, 2336, 4640, 6208], [52, 2336, 4640, 6272], [52, 2336, 4640, 7168], [52, 2336, 4736, 5376], [52, 2336, 4736, 6146], [52, 2336, 4736, 6148], [52, 2336, 4736, 6208], [52, 2336, 4736, 7168]]
private def keys4 : List (List Nat) := [[52, 2336, 2688, 4416], [52, 2336, 2688, 4610], [52, 2336, 2688, 4612], [52, 2336, 2688, 4640], [52, 2336, 2688, 4672], [52, 2336, 2688, 4864], [52, 2336, 2688, 5122], [52, 2336, 2688, 5124], [52, 2336, 2688, 5152], [52, 2336, 2688, 5184], [52, 2336, 2688, 5248], [52, 2336, 2688, 5376], [52, 2336, 2688, 6146], [52, 2336, 2688, 6148], [52, 2336, 2688, 6208], [52, 2336, 2688, 7168], [52, 2336, 4416, 4610], [52, 2336, 4416, 4612], [52, 2336, 4416, 4640], [52, 2336, 4416, 4736], [52, 2336, 4416, 6146], [52, 2336, 4416, 6148], [52, 2336, 4416, 6272], [52, 2336, 4416, 6656], [52, 2336, 4610, 5124], [52, 2336, 4610, 5128], [52, 2336, 4610, 5136], [52, 2336, 4610, 5152], [52, 2336, 4610, 5184], [52, 2336, 4610, 5248], [52, 2336, 4610, 5376], [52, 2336, 4610, 6148], [52, 2336, 4610, 6152], [52, 2336, 4610, 6160], [52, 2336, 4610, 6208], [52, 2336, 4610, 6272], [52, 2336, 4610, 7168], [52, 2336, 4672, 5248], [52, 2336, 4672, 5376], [52, 2336, 4672, 6146], [52, 2336, 4672, 6148], [52, 2336, 4672, 6272], [52, 2336, 4672, 7168], [52, 2336, 4864, 6146], [52, 2336, 4864, 6148], [52, 2336, 4864, 6208], [52, 2336, 4864, 6272], [52, 2336, 4864, 7168]]

private def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
private def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
private def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
private def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1.H2 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2336])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2336])).mp
    (from_cover_form_goal 0 4 [52,2336] [2562, 2564, 2624, 2688, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6208, 6272, 6656] [0, 0, 24, 24, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 24, 24, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 0, 2] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2336] [2562, 2564, 2624, 2688, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6208, 6272, 6656])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,2562])).mp
      (from_cover_form_goal 0 3 [52,2336,2562] [3076, 3080, 3088, 3136, 3200, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,2562] [3076, 3080, 3088, 3136, 3200, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3076, 3080, 3088, 3136, 3200, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2336,2562,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,2562,a])).mp
      (h1 [52,2336,2562,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,2564])).mp
      (from_cover_form_goal 0 3 [52,2336,2564] [3088, 3136, 3200, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 7168] [2, 26, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,2564] [3088, 3136, 3200, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3088, 3136, 3200, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2336,2564,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,2564,a])).mp
      (h2 [52,2336,2564,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,2624])).mp
      (from_cover_form_goal 0 3 [52,2336,2624] [3200, 4416, 4610, 4612, 4640, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6272, 7168] [2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,2624] [3200, 4416, 4610, 4612, 4640, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3200, 4416, 4610, 4612, 4640, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2336,2624,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,2624,a])).mp
      (h3 [52,2336,2624,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,2688])).mp
      (from_cover_form_goal 0 3 [52,2336,2688] [4416, 4610, 4612, 4640, 4672, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6208, 7168] [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,2688] [4416, 4610, 4612, 4640, 4672, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6208, 7168])).mpr
    intro a ha ht
    have hkeys : ([4416, 4610, 4612, 4640, 4672, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6208, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2336,2688,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,2688,a])).mp
      (h4 [52,2336,2688,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4416])).mp
      (from_cover_form_goal 0 3 [52,2336,4416] [4610, 4612, 4640, 4736, 6146, 6148, 6272, 6656] [0, 0, 24, 24, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4416] [4610, 4612, 4640, 4736, 6146, 6148, 6272, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4640, 4736, 6146, 6148, 6272, 6656] : List Nat).all (fun x =>
        keys4.contains [52,2336,4416,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4416,a])).mp
      (h4 [52,2336,4416,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4610])).mp
      (from_cover_form_goal 0 3 [52,2336,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2336,4610,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4610,a])).mp
      (h4 [52,2336,4610,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4612])).mp
      (from_cover_form_goal 0 3 [52,2336,4612] [5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 7168] [2, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4612] [5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2336,4612,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4612,a])).mp
      (h3 [52,2336,4612,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4640])).mp
      (from_cover_form_goal 0 3 [52,2336,4640] [5184, 5248, 5376, 6146, 6148, 6208, 6272, 7168] [2, 2, 2, 2, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4640] [5184, 5248, 5376, 6146, 6148, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5184, 5248, 5376, 6146, 6148, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2336,4640,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4640,a])).mp
      (h3 [52,2336,4640,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4672])).mp
      (from_cover_form_goal 0 3 [52,2336,4672] [5248, 5376, 6146, 6148, 6272, 7168] [2, 2, 2, 2, 2, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4672] [5248, 5376, 6146, 6148, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5248, 5376, 6146, 6148, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2336,4672,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4672,a])).mp
      (h4 [52,2336,4672,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4736])).mp
      (from_cover_form_goal 0 3 [52,2336,4736] [5376, 6146, 6148, 6208, 7168] [2, 2, 2, 2, 2, 2, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4736] [5376, 6146, 6148, 6208, 7168])).mpr
    intro a ha ht
    have hkeys : ([5376, 6146, 6148, 6208, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2336,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4736,a])).mp
      (h3 [52,2336,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,4864])).mp
      (from_cover_form_goal 0 3 [52,2336,4864] [6146, 6148, 6208, 6272, 7168] [2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,4864] [6146, 6148, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([6146, 6148, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2336,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2336,4864,a])).mp
      (h4 [52,2336,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,6146])).mp
      (from_cover_form_goal 0 3 [52,2336,6146] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,6146] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,6148])).mp
      (from_cover_form_goal 0 3 [52,2336,6148] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,6148] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,6208])).mp
      (from_cover_form_goal 0 3 [52,2336,6208] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,6208] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,6272])).mp
      (from_cover_form_goal 0 3 [52,2336,6272] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,6272] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2336,6656])).mp
      (from_cover_form_goal 0 3 [52,2336,6656] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2336,6656] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1

namespace RangeProof1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2336_2562_3076

private def tables : List (Nat × List (Nat × Nat)) := [
  (108867643120640, [(11,0x8018800046040801808020520040142010050410014020804c000412400804841001204)]),
  (4760178401922, [(11,0x10018808006100081500180520040142018050204014020084c00021280000c840201140)]),
  (77045817690627, [(11,0x38800086040041500010520000944001050084013001004a004012200204822001140)]),
  (46388286591621, [(8,0x2620000980802052002014200805040201402000c810005140)]),
  (55329400302726, [(12,0x90620044181001060200215000085200041420002500820128021049000032204004840003204)]),
  (77173393762569, [(10,0x161008018100406022001410000cc0004128001048800412104004810003140)]),
  (73676611059980, [(5,0x2188020050810014100804880201208)]),
  (12293356355727, [(5,0x401810000e0208014200404a00201140)]),
  (83406675544465, [(10,0x2061000098108005400101480020510100141004050200052800104820201204)]),
  (53893294082194, [(10,0x40061008018101005200041408800500820130008049000412200104820041204)]),
  (36706948167699, [(6,0xe10010142080050200052200014820005204)]),
  (21653586948373, [(9,0x218808006040003420020504000340810048804812080804810009140)]),
  (27373316146070, [(3,0x1001880000d020011240)]),
  (83807967722273, [(3,0x218808005100081210)]),
  (88618619128739, [(8,0x40061000098080105401001440000cc00041280000c880201204)]),
  (10804740064297, [(5,0x988001060201014400804841001204)])]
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
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 3076]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 3076] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_3076


namespace E19OutsideThreePart52_2336_2562_3080

private def tables : List (Nat × List (Nat × Nat)) := [
  (64990659877888, [(9,0x80188000160100814801005080401410000d0080412400804841001204)]),
  (15479608977923, [(9,0x38800105400041480002510004142008050084012200204822001140)]),
  (11203453260421, [(10,0x26200003804020520020142008050402014022004a000112082004810005140)]),
  (28940987018374, [(12,0x90620044181010060100215000085200041420002500820128001049000032208004820003204)]),
  (37012084279431, [(8,0x26200005810800601040150010051010012204004840081208)]),
  (89289764939785, [(11,0x5840800604000350000252000094200104a0004122001048400412084004810003140)]),
  (12447557292044, [(6,0x86200101804000d1002012200804810003140)]),
  (82853226578063, [(4,0x1062000054041004840201140)]),
  (67116047075600, [(6,0x2610008180440050100212100084820041140)]),
  (83406272743825, [(5,0x8184040050400214020104820201204)]),
  (71485480126610, [(3,0x8018100015010041208)]),
  (84922722288280, [(3,0x58800085010003208)]),
  (53434247039907, [(3,0x418104005100201204)])]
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(8,0x1a0000)] []), .inr (ends [(6,0x1a)] []), .inr (ends [(7,0x1a1a1a)] []), .inr (ends [(6,0x1a1a1a1a)] []), .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inl 25, .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x1a00)] []), .inr (ends [(3,0x0)] []), .inl 25, .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 3080]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 3080] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_3080


namespace E19OutsideThreePart52_2336_2562_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (73786350246912, [(9,0x8018800026020081480100508000540440050082013000104901001204)]),
  (74262712441347, [(10,0xe200009840800540000944001050084013001004a004012200204820009140)]),
  (2412074633477, [(12,0x2006200011808002601008148008050802014022004c008012800104880041208000c810005140)]),
  (23228814894214, [(10,0x906200441804008520080144001050802012800104901001210000c820801140)]),
  (54741709441671, [(15,0x988001061000218088086010021480100510020142010850200214042084c0004124040048810012100204820041140)]),
  (20350542289672, [(8,0x46020201804001510008140400850080032804004840401204)]),
  (41989021673737, [(6,0x1610080180408050200412804004810003140)]),
  (12103959904524, [(6,0x8620002180800254002012400804880201204)]),
  (2838123778829, [(4,0x162002015000805008009210)]),
  (73852048877711, [(9,0x3808000e01008150000150110014020404a000052401004840201140)]),
  (9912853907602, [(3,0x10018400205080041280)]),
  (36706948161555, [(4,0xe1008014800405080081204)]),
  (10465957773976, [(5,0x4018400085010021402000ca00003210)]),
  (23798593925405, [(6,0x1620020180404054020014081004880009204)]),
  (6271866066079, [(3,0x98040105400003208)]),
  (88285537915681, [(5,0x2188080061020014400085008201204)]),
  (82057955443749, [(3,0x10018080205010009220)]),
  (72370948768809, [(3,0x418080205201001210)]),
  (39634899510703, [(4,0x80061004015004004840801204)])]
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_3088


namespace E19OutsideThreePart52_2336_2562_3136

private def tables : List (Nat × List (Nat × Nat)) := [
  (72921599978630, [(12,0x106200441810010602040180401050800094020804a00841240000c881001210000c810005140)]),
  (59168890857737, [(10,0x80060401018088005040201408000cc0004128001049000412200104840003140)]),
  (107796457636746, [(13,0x4018800026020401804010508008141001050200414020024a000112200044840011208000c810021140)]),
  (73676611059980, [(8,0x86201001810008602008150020050802012200804820201204)]),
  (91458193555599, [(11,0x401810000e0210015000105201001420009501010128000149004012100084810201140)]),
  (23656715405458, [(12,0x20060400218080016010401480020508040141000150120014020104c002012400104880041208)]),
  (71891335979027, [(10,0x86200021810020601002150004050820014080014c000052800014820081204)]),
  (79283938957589, [(10,0x862020018100206011001500020504040130010048820012100044820009140)]),
  (71353781257110, [(7,0x10018800026010021410000d0200814021004c00011240)]),
  (3075785384217, [(5,0x80180401052008014040204880021140)]),
  (19998579971231, [(3,0x20018040105401001240)]),
  (82070707766309, [(7,0x3880080540008142002050100212400044820201140)]),
  (90334073898150, [(4,0x162000214040204882001210)]),
  (62147692036782, [(6,0x100620001180440052000114044004c00081210)]),
  (66314792315227, [(3,0x20014802004820201140)])]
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
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 3136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 3136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_3136


namespace E19OutsideThreePart52_2336_2562_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (64990659877888, [(9,0x41840200602002142010050410014020404c000412400804841001204)]),
  (100101235694083, [(5,0x984001050084012801004880009140)]),
  (108105435196550, [(11,0x441810010602040180401050801014040025008841240000c8810012108004820003204)]),
  (37012084280583, [(12,0x20602200180410054004014400805080401408040500802130001049010012204004840081208)]),
  (20350824356616, [(5,0x20180420051001014200085008003280)]),
  (111155309226249, [(12,0x161001018082005400801420200504020140820050100033000104a000412200104840003140)]),
  (76287772246922, [(12,0x26020401804010508008141001050200414020024a000112200044840011208000c810021140)]),
  (12103959904524, [(3,0x218080205400201204)]),
  (38681635422351, [(10,0x1006040003808400540080142000150100094020404a000052400084810201140)]),
  (109457983539856, [(4,0x2060101014100084c00021240)]),
  (97873759193234, [(5,0x4181002050800054048005008201300)]),
  (36706948161555, [(5,0x384004050820014080014820081204)]),
  (986911429526, [(3,0x118400205008009204)]),
  (81075387892376, [(3,0x21404000c820401140)]),
  (6254693012639, [(8,0x1006040041500400510080140800148800032080024811001140)]),
  (49206797600160, [(3,0x118040025400101280)]),
  (97964065306787, [(3,0x418101005020003300)]),
  (12271396375844, [(8,0xe1000118100046020021500000d1000094080404a00201204)]),
  (103493894579238, [(5,0x2018408005040401404000d008021208)]),
  (92411457840559, [(6,0x800610100181010054002014088004900021208)]),
  (49186456873776, [(3,0x98100405100041300)])]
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_3200


namespace E19OutsideThreePart52_2336_2562_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (24241409370627, [(5,0x388001050800414101004880081208)]),
  (11203894055557, [(8,0x26200009808008520020142008050402014022004a00003204)]),
  (93597559071878, [(11,0x4188010060404418040085200041420008504000d4020804a000052204004840003208)]),
  (3651464265996, [(3,0x218080025040201220)]),
  (73865973956751, [(8,0x1006040003808400508000540440050081012801004840021204)]),
  (79943712703382, [(7,0x11880400604000980408052000034080044a00009204)]),
  (81040862479000, [(11,0x588040060200098040015200201420004502002140400850080032202004840003208)]),
  (38260159570201, [(3,0x1018100105020081220)]),
  (74407097866300, [(4,0x160400034040044880011208)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4416


namespace E19OutsideThreePart52_2336_2562_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4612


namespace E19OutsideThreePart52_2336_2562_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4616


namespace E19OutsideThreePart52_2336_2562_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4624


namespace E19OutsideThreePart52_2336_2562_4640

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4640


namespace E19OutsideThreePart52_2336_2562_4672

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4672


namespace E19OutsideThreePart52_2336_2562_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4736


namespace E19OutsideThreePart52_2336_2562_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_4864


namespace E19OutsideThreePart52_2336_2562_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5122


namespace E19OutsideThreePart52_2336_2562_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5124


namespace E19OutsideThreePart52_2336_2562_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5128


namespace E19OutsideThreePart52_2336_2562_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5136


namespace E19OutsideThreePart52_2336_2562_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5152


namespace E19OutsideThreePart52_2336_2562_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5184


namespace E19OutsideThreePart52_2336_2562_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5248


namespace E19OutsideThreePart52_2336_2562_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_5376


namespace E19OutsideThreePart52_2336_2562_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_6148


namespace E19OutsideThreePart52_2336_2562_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_6152


namespace E19OutsideThreePart52_2336_2562_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_6160


namespace E19OutsideThreePart52_2336_2562_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_6208


namespace E19OutsideThreePart52_2336_2562_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_6272


namespace E19OutsideThreePart52_2336_2562_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2562, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2562, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2562_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.H1 := by
  intro xs hx
  change xs ∈ [[52, 2336, 2562, 3076], [52, 2336, 2562, 3080], [52, 2336, 2562, 3088], [52, 2336, 2562, 3136], [52, 2336, 2562, 3200], [52, 2336, 2562, 4416], [52, 2336, 2562, 4612], [52, 2336, 2562, 4616], [52, 2336, 2562, 4624], [52, 2336, 2562, 4640], [52, 2336, 2562, 4672], [52, 2336, 2562, 4736], [52, 2336, 2562, 4864], [52, 2336, 2562, 5122], [52, 2336, 2562, 5124], [52, 2336, 2562, 5128], [52, 2336, 2562, 5136], [52, 2336, 2562, 5152], [52, 2336, 2562, 5184], [52, 2336, 2562, 5248], [52, 2336, 2562, 5376], [52, 2336, 2562, 6148], [52, 2336, 2562, 6152], [52, 2336, 2562, 6160], [52, 2336, 2562, 6208], [52, 2336, 2562, 6272], [52, 2336, 2562, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2336_2562_3076.close
  · exact E19OutsideThreePart52_2336_2562_3080.close
  · exact E19OutsideThreePart52_2336_2562_3088.close
  · exact E19OutsideThreePart52_2336_2562_3136.close
  · exact E19OutsideThreePart52_2336_2562_3200.close
  · exact E19OutsideThreePart52_2336_2562_4416.close
  · exact E19OutsideThreePart52_2336_2562_4612.close
  · exact E19OutsideThreePart52_2336_2562_4616.close
  · exact E19OutsideThreePart52_2336_2562_4624.close
  · exact E19OutsideThreePart52_2336_2562_4640.close
  · exact E19OutsideThreePart52_2336_2562_4672.close
  · exact E19OutsideThreePart52_2336_2562_4736.close
  · exact E19OutsideThreePart52_2336_2562_4864.close
  · exact E19OutsideThreePart52_2336_2562_5122.close
  · exact E19OutsideThreePart52_2336_2562_5124.close
  · exact E19OutsideThreePart52_2336_2562_5128.close
  · exact E19OutsideThreePart52_2336_2562_5136.close
  · exact E19OutsideThreePart52_2336_2562_5152.close
  · exact E19OutsideThreePart52_2336_2562_5184.close
  · exact E19OutsideThreePart52_2336_2562_5248.close
  · exact E19OutsideThreePart52_2336_2562_5376.close
  · exact E19OutsideThreePart52_2336_2562_6148.close
  · exact E19OutsideThreePart52_2336_2562_6152.close
  · exact E19OutsideThreePart52_2336_2562_6160.close
  · exact E19OutsideThreePart52_2336_2562_6208.close
  · exact E19OutsideThreePart52_2336_2562_6272.close
  · exact E19OutsideThreePart52_2336_2562_7168.close

end RangeProof1

namespace RangeProof2

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2336_2564_3088

private def tables : List (Nat × List (Nat × Nat)) := [
  (73683271031808, [(4,0x260200814800104901001220)]),
  (107839122582019, [(11,0x38800806008041500010520000944001050804012801004880081208100480a001140)]),
  (32059811834117, [(8,0x206200021840020520020142008050102014020044820005140)]),
  (23992795825286, [(7,0x24188001060088014400105082001408000c840009202)]),
  (38827925743881, [(5,0x1018080104a000412200104840003140)]),
  (38559197009163, [(6,0x40620020180800451010014040014880009210)]),
  (101166831229838, [(10,0x4620010184002060204018022005080009404000c840081208100480a001140)]),
  (56941038252309, [(11,0x2188000261000218080086009001500040520000340810048400812081004808009140)]),
  (53076566446615, [(8,0x26200021840002602004180204054001014800084900005220)]),
  (79891361483556, [(4,0xe1000118080085400101280)]),
  (80408688002085, [(3,0x10018080805100021202)])]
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(8,0x1a001a)] []), .inr (ends [(7,0x1a1a1a)] []), .inr (ends [(6,0x1a1a1a1a)] []), .inl 25, .inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [] []), .inl 25, .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inr (ends [(4,0x1a00)] []), .inl 25, .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inl 25, .inl 25, .inl 25, .inl 25, .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 3088]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 3088] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_3088


namespace E19OutsideThreePart52_2336_2564_3136

private def tables : List (Nat × List (Nat × Nat)) := [
  (29702805920768, [(10,0x2006200801808020520040142010050410014020804c000412404004880201210)]),
  (58448360777989, [(10,0x10060082014800805080201410004502000340408050080412800044820005140)]),
  (76769890675846, [(10,0x106200441810010602004142000250082012800104900003220000c808005140)]),
  (107858801836938, [(9,0x58800026020401802010508008141001050200052800204840021140)]),
  (23656715399314, [(11,0x841810100520008142000150104014020104c0004128008049000412200084820201202)]),
  (83226232336661, [(15,0x21880800604002180800860090015000405200081410000d0200034021004c0040122010048404812081004808009140)]),
  (71353781257110, [(12,0x400620100181042060210018020085040003408040501080128000449000812200204820081140)]),
  (48055513669656, [(6,0x1620100180800850100033002004840401140)]),
  (63430846335522, [(5,0x2181000260200418020805400441280)]),
  (19246307368099, [(6,0x4062001018080105400401404000c900003202)]),
  (80525320586277, [(7,0x3880400602000942002050100112080084808201140)]),
  (91399267701414, [(7,0x1001802000d20000342000850100413000084900041210)]),
  (22886483067945, [(4,0x40060400058020205400101240)]),
  (89449215702352, [(3,0x214040014880201140)])]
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
  .inr [.inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(9,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 3136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 3136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_3136


namespace E19OutsideThreePart52_2336_2564_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (41827656279555, [(13,0x98400206020201802002510100142001050084013001004a0040122000848400812081004808009140)]),
  (40856366098693, [(8,0x4006040201420080504000340408050080412800104820005140)]),
  (111953713835142, [(10,0x11060400418080085400041420040501000940201049000032208004820003202)]),
  (40861121563911, [(12,0x206020101802100540020142000150404014080084c0004124040048810012100204821001202)]),
  (108956151752969, [(11,0x80181004060200218020805021001404000cc0004128001049000412200104840003140)]),
  (75972159322634, [(8,0x406100009808100600808141001050200052800204840021140)]),
  (58841096401042, [(10,0x2106042001802400510000540410050082013000804a000412200084820201202)]),
  (100818424148245, [(10,0x26102001810000d080081410000d02040130010048804012081004808009140)]),
  (985037079446, [(11,0x118404006041081808400600840150004050100814022004a000112400204880081208)]),
  (105853124579863, [(9,0x218400046040101500002508010140400849000092100014808009140)]),
  (94047974598063, [(3,0x20018400045010021300)])]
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
  .inr [.inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(6,0x0)] []), .inr (ends [(7,0x0)] []), .inr (ends [(8,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_3200


namespace E19OutsideThreePart52_2336_2564_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (24241409370627, [(8,0xe200021810010520004142001050404012200204820201202)]),
  (14468069206277, [(10,0x2062000218100086020201420080504020140408050080412800104820021202)]),
  (94147314885766, [(9,0x418801006040041802008520002141000250082012800014880003208)]),
  (3643511712009, [(7,0x101808009600800542008050200452800104880041210)]),
  (21653586948373, [(14,0x86202001810008602002180204052000034200205040003408000d00900128010048804012100204820401202)]),
  (79943712703382, [(4,0x40060081114040044a00081208)]),
  (17720368402967, [(8,0x106200021810010602004180204850100052200084840005202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4416


namespace E19OutsideThreePart52_2336_2564_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4610


namespace E19OutsideThreePart52_2336_2564_4616

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4616]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4616] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4616


namespace E19OutsideThreePart52_2336_2564_4624

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4624]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4624] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4624


namespace E19OutsideThreePart52_2336_2564_4640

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4640


namespace E19OutsideThreePart52_2336_2564_4672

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4672


namespace E19OutsideThreePart52_2336_2564_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4736


namespace E19OutsideThreePart52_2336_2564_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_4864


namespace E19OutsideThreePart52_2336_2564_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5122


namespace E19OutsideThreePart52_2336_2564_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5124


namespace E19OutsideThreePart52_2336_2564_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5128


namespace E19OutsideThreePart52_2336_2564_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5136


namespace E19OutsideThreePart52_2336_2564_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5152


namespace E19OutsideThreePart52_2336_2564_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5184


namespace E19OutsideThreePart52_2336_2564_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5248


namespace E19OutsideThreePart52_2336_2564_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_5376


namespace E19OutsideThreePart52_2336_2564_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_6146


namespace E19OutsideThreePart52_2336_2564_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_6152


namespace E19OutsideThreePart52_2336_2564_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_6160


namespace E19OutsideThreePart52_2336_2564_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_6208


namespace E19OutsideThreePart52_2336_2564_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_6272


namespace E19OutsideThreePart52_2336_2564_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2564, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2564, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2564_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 2336, 2564, 3088], [52, 2336, 2564, 3136], [52, 2336, 2564, 3200], [52, 2336, 2564, 4416], [52, 2336, 2564, 4610], [52, 2336, 2564, 4616], [52, 2336, 2564, 4624], [52, 2336, 2564, 4640], [52, 2336, 2564, 4672], [52, 2336, 2564, 4736], [52, 2336, 2564, 4864], [52, 2336, 2564, 5122], [52, 2336, 2564, 5124], [52, 2336, 2564, 5128], [52, 2336, 2564, 5136], [52, 2336, 2564, 5152], [52, 2336, 2564, 5184], [52, 2336, 2564, 5248], [52, 2336, 2564, 5376], [52, 2336, 2564, 6146], [52, 2336, 2564, 6152], [52, 2336, 2564, 6160], [52, 2336, 2564, 6208], [52, 2336, 2564, 6272], [52, 2336, 2564, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2336_2564_3088.close
  · exact E19OutsideThreePart52_2336_2564_3136.close
  · exact E19OutsideThreePart52_2336_2564_3200.close
  · exact E19OutsideThreePart52_2336_2564_4416.close
  · exact E19OutsideThreePart52_2336_2564_4610.close
  · exact E19OutsideThreePart52_2336_2564_4616.close
  · exact E19OutsideThreePart52_2336_2564_4624.close
  · exact E19OutsideThreePart52_2336_2564_4640.close
  · exact E19OutsideThreePart52_2336_2564_4672.close
  · exact E19OutsideThreePart52_2336_2564_4736.close
  · exact E19OutsideThreePart52_2336_2564_4864.close
  · exact E19OutsideThreePart52_2336_2564_5122.close
  · exact E19OutsideThreePart52_2336_2564_5124.close
  · exact E19OutsideThreePart52_2336_2564_5128.close
  · exact E19OutsideThreePart52_2336_2564_5136.close
  · exact E19OutsideThreePart52_2336_2564_5152.close
  · exact E19OutsideThreePart52_2336_2564_5184.close
  · exact E19OutsideThreePart52_2336_2564_5248.close
  · exact E19OutsideThreePart52_2336_2564_5376.close
  · exact E19OutsideThreePart52_2336_2564_6146.close
  · exact E19OutsideThreePart52_2336_2564_6152.close
  · exact E19OutsideThreePart52_2336_2564_6160.close
  · exact E19OutsideThreePart52_2336_2564_6208.close
  · exact E19OutsideThreePart52_2336_2564_6272.close
  · exact E19OutsideThreePart52_2336_2564_7168.close

end RangeProof2

namespace RangeProof3

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2336_2624_3200

private def tables : List (Nat × List (Nat × Nat)) := [
  (108655191010438, [(9,0x40181010060100414200405010009402000c880003204000c808005140)]),
  (85771479423752, [(12,0x106040201804008600800950020051000814040085008009300000ca010012201004811001202)]),
  (111704930822409, [(8,0x4060208018040086009001404000cc000412800104880003140)]),
  (106389511988110, [(9,0x81808004601040180200150800054100025010003300100480a001140)]),
  (97323994466450, [(4,0x20060120018020205080041280)]),
  (97073159256341, [(9,0x20018100086020081804000d080003408000d0081012800104808009140)]),
  (62349198385176, [(7,0x100180808050808014100085008003300000c810401140)]),
  (38500181434649, [(3,0x1018100105020005204)]),
  (48691401524640, [(6,0x200602008950002050080032200024810005202)]),
  (17818293639714, [(3,0x41802000d080801204)]),
  (44137556608037, [(4,0x460200814400804810021202)]),
  (70438139241138, [(4,0x2060080094104004810801140)]),
  (38664370076092, [(3,0x34080044810201140)]),
  (36628584961472, [(3,0x118022005020401204)])]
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
  .inr [.inr (ends [(7,0x0)] []), .inr (ends [(7,0x0)] []), .inl 23, .inl 23, .inr (ends [(8,0x1818000018180000)] []), .inr (ends [(9,0x181800000018180000)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 3200]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 3200] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_3200


namespace E19OutsideThreePart52_2336_2624_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (18331467262467, [(9,0x38808006022001804800600804148001050404012208004810201202)]),
  (11898704637062, [(8,0x100604040180401050800094020804a00003220000c810003202)]),
  (24198156655368, [(8,0x1060400058080405080081404000ca001012201004811001202)]),
  (6254851827977, [(3,0x218020015080041280)]),
  (32452817340562, [(4,0x1060404014800014810201202)]),
  (17839602579733, [(14,0x8620200181000860200818040086008101480000d080081410000d0200034020404a004012204004810041202)]),
  (81043226952598, [(5,0x20188040060080114042004a00005220)]),
  (79838269562904, [(3,0x10018800085010011202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(4,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(4,0x0)] []), .inr (ends [(4,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_4416


namespace E19OutsideThreePart52_2336_2624_4610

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_4610


namespace E19OutsideThreePart52_2336_2624_4612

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_4612


namespace E19OutsideThreePart52_2336_2624_4640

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_4640


namespace E19OutsideThreePart52_2336_2624_4736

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_4736


namespace E19OutsideThreePart52_2336_2624_4864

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_4864


namespace E19OutsideThreePart52_2336_2624_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_5122


namespace E19OutsideThreePart52_2336_2624_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_5124


namespace E19OutsideThreePart52_2336_2624_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_5152


namespace E19OutsideThreePart52_2336_2624_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_5184


namespace E19OutsideThreePart52_2336_2624_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_5248


namespace E19OutsideThreePart52_2336_2624_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_5376


namespace E19OutsideThreePart52_2336_2624_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_6146


namespace E19OutsideThreePart52_2336_2624_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_6148


namespace E19OutsideThreePart52_2336_2624_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_6272


namespace E19OutsideThreePart52_2336_2624_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2624, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2624, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2624_7168


namespace E19OutsideThreePart52_2336_4612_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_5136


namespace E19OutsideThreePart52_2336_4612_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_5152


namespace E19OutsideThreePart52_2336_4612_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_5184


namespace E19OutsideThreePart52_2336_4612_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_5248


namespace E19OutsideThreePart52_2336_4612_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_5376


namespace E19OutsideThreePart52_2336_4612_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_6146


namespace E19OutsideThreePart52_2336_4612_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_6152


namespace E19OutsideThreePart52_2336_4612_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_6160


namespace E19OutsideThreePart52_2336_4612_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_6208


namespace E19OutsideThreePart52_2336_4612_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_6272


namespace E19OutsideThreePart52_2336_4612_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4612, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4612, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4612_7168


namespace E19OutsideThreePart52_2336_4640_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_5184


namespace E19OutsideThreePart52_2336_4640_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_5248


namespace E19OutsideThreePart52_2336_4640_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_5376


namespace E19OutsideThreePart52_2336_4640_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_6146


namespace E19OutsideThreePart52_2336_4640_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_6148


namespace E19OutsideThreePart52_2336_4640_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_6208


namespace E19OutsideThreePart52_2336_4640_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_6272


namespace E19OutsideThreePart52_2336_4640_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4640, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4640, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4640_7168


namespace E19OutsideThreePart52_2336_4736_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4736_5376


namespace E19OutsideThreePart52_2336_4736_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4736, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4736, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4736_6146


namespace E19OutsideThreePart52_2336_4736_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4736, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4736, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4736_6148


namespace E19OutsideThreePart52_2336_4736_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4736, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4736, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4736_6208


namespace E19OutsideThreePart52_2336_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4736_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2336, 2624, 3200], [52, 2336, 2624, 4416], [52, 2336, 2624, 4610], [52, 2336, 2624, 4612], [52, 2336, 2624, 4640], [52, 2336, 2624, 4736], [52, 2336, 2624, 4864], [52, 2336, 2624, 5122], [52, 2336, 2624, 5124], [52, 2336, 2624, 5152], [52, 2336, 2624, 5184], [52, 2336, 2624, 5248], [52, 2336, 2624, 5376], [52, 2336, 2624, 6146], [52, 2336, 2624, 6148], [52, 2336, 2624, 6272], [52, 2336, 2624, 7168], [52, 2336, 4612, 5136], [52, 2336, 4612, 5152], [52, 2336, 4612, 5184], [52, 2336, 4612, 5248], [52, 2336, 4612, 5376], [52, 2336, 4612, 6146], [52, 2336, 4612, 6152], [52, 2336, 4612, 6160], [52, 2336, 4612, 6208], [52, 2336, 4612, 6272], [52, 2336, 4612, 7168], [52, 2336, 4640, 5184], [52, 2336, 4640, 5248], [52, 2336, 4640, 5376], [52, 2336, 4640, 6146], [52, 2336, 4640, 6148], [52, 2336, 4640, 6208], [52, 2336, 4640, 6272], [52, 2336, 4640, 7168], [52, 2336, 4736, 5376], [52, 2336, 4736, 6146], [52, 2336, 4736, 6148], [52, 2336, 4736, 6208], [52, 2336, 4736, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2336_2624_3200.close
  · exact E19OutsideThreePart52_2336_2624_4416.close
  · exact E19OutsideThreePart52_2336_2624_4610.close
  · exact E19OutsideThreePart52_2336_2624_4612.close
  · exact E19OutsideThreePart52_2336_2624_4640.close
  · exact E19OutsideThreePart52_2336_2624_4736.close
  · exact E19OutsideThreePart52_2336_2624_4864.close
  · exact E19OutsideThreePart52_2336_2624_5122.close
  · exact E19OutsideThreePart52_2336_2624_5124.close
  · exact E19OutsideThreePart52_2336_2624_5152.close
  · exact E19OutsideThreePart52_2336_2624_5184.close
  · exact E19OutsideThreePart52_2336_2624_5248.close
  · exact E19OutsideThreePart52_2336_2624_5376.close
  · exact E19OutsideThreePart52_2336_2624_6146.close
  · exact E19OutsideThreePart52_2336_2624_6148.close
  · exact E19OutsideThreePart52_2336_2624_6272.close
  · exact E19OutsideThreePart52_2336_2624_7168.close
  · exact E19OutsideThreePart52_2336_4612_5136.close
  · exact E19OutsideThreePart52_2336_4612_5152.close
  · exact E19OutsideThreePart52_2336_4612_5184.close
  · exact E19OutsideThreePart52_2336_4612_5248.close
  · exact E19OutsideThreePart52_2336_4612_5376.close
  · exact E19OutsideThreePart52_2336_4612_6146.close
  · exact E19OutsideThreePart52_2336_4612_6152.close
  · exact E19OutsideThreePart52_2336_4612_6160.close
  · exact E19OutsideThreePart52_2336_4612_6208.close
  · exact E19OutsideThreePart52_2336_4612_6272.close
  · exact E19OutsideThreePart52_2336_4612_7168.close
  · exact E19OutsideThreePart52_2336_4640_5184.close
  · exact E19OutsideThreePart52_2336_4640_5248.close
  · exact E19OutsideThreePart52_2336_4640_5376.close
  · exact E19OutsideThreePart52_2336_4640_6146.close
  · exact E19OutsideThreePart52_2336_4640_6148.close
  · exact E19OutsideThreePart52_2336_4640_6208.close
  · exact E19OutsideThreePart52_2336_4640_6272.close
  · exact E19OutsideThreePart52_2336_4640_7168.close
  · exact E19OutsideThreePart52_2336_4736_5376.close
  · exact E19OutsideThreePart52_2336_4736_6146.close
  · exact E19OutsideThreePart52_2336_4736_6148.close
  · exact E19OutsideThreePart52_2336_4736_6208.close
  · exact E19OutsideThreePart52_2336_4736_7168.close

end RangeProof3

namespace RangeProof4

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2336_2688_4416

private def tables : List (Nat × List (Nat × Nat)) := [
  (20942606051843, [(8,0x8006022001804800600804148001050800214101004880201202)]),
  (14502428938885, [(8,0x408604000980802852002014200805040201402000c810021202)]),
  (90582491868294, [(5,0x4181001060204018040015008003220)]),
  (40793964856202, [(5,0x40180201050800814100105020003204)]),
  (106404485190542, [(6,0x460400118081006008009404000c880401202)]),
  (44037039065744, [(6,0x20601008180220052000054080024810011202)]),
  (80493468517270, [(3,0x1001810000d020081204)]),
  (38809353543961, [(3,0x1018100105020005202)])]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(2,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
  .inr [.inr (ends [(3,0x0)] []), .inr (ends [(3,0x0)] []), .inl 23, .inl 23, .inr (ends [(4,0x18180000)] []), .inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inl 23,
  .inl 23,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 4416]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 4416] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_4416


namespace E19OutsideThreePart52_2336_2688_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_4610


namespace E19OutsideThreePart52_2336_2688_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_4612


namespace E19OutsideThreePart52_2336_2688_4640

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_4640


namespace E19OutsideThreePart52_2336_2688_4672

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 4672]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 4672] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_4672


namespace E19OutsideThreePart52_2336_2688_4864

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_4864


namespace E19OutsideThreePart52_2336_2688_5122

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 5122]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 5122] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_5122


namespace E19OutsideThreePart52_2336_2688_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_5124


namespace E19OutsideThreePart52_2336_2688_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_5152


namespace E19OutsideThreePart52_2336_2688_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_5184


namespace E19OutsideThreePart52_2336_2688_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_5248


namespace E19OutsideThreePart52_2336_2688_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_5376


namespace E19OutsideThreePart52_2336_2688_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_6146


namespace E19OutsideThreePart52_2336_2688_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_6148


namespace E19OutsideThreePart52_2336_2688_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_6208


namespace E19OutsideThreePart52_2336_2688_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 2688, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 2688, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_2688_7168


namespace E19OutsideThreePart52_2336_4416_4610

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inl 25, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 4610]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 4610] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_4610


namespace E19OutsideThreePart52_2336_4416_4612

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 25,
  .inr [.inr (ends [] []), .inl 25, .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [.inr (ends [] []), .inr (ends [] []), .inr (ends [] [])],
  .inr [],
  .inr [],
  .inr [],
  .inr [],
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 4612]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 4612] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_4612


namespace E19OutsideThreePart52_2336_4416_4640

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 4640]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 4640] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_4640


namespace E19OutsideThreePart52_2336_4416_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inl 1,
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_4736


namespace E19OutsideThreePart52_2336_4416_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_6146


namespace E19OutsideThreePart52_2336_4416_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_6148


namespace E19OutsideThreePart52_2336_4416_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_6272


namespace E19OutsideThreePart52_2336_4416_6656

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4416, 6656]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4416, 6656] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4416_6656


namespace E19OutsideThreePart52_2336_4610_5124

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5124]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5124] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5124


namespace E19OutsideThreePart52_2336_4610_5128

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5128]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5128] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5128


namespace E19OutsideThreePart52_2336_4610_5136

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5136]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5136] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5136


namespace E19OutsideThreePart52_2336_4610_5152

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5152


namespace E19OutsideThreePart52_2336_4610_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5184


namespace E19OutsideThreePart52_2336_4610_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5248


namespace E19OutsideThreePart52_2336_4610_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_5376


namespace E19OutsideThreePart52_2336_4610_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_6148


namespace E19OutsideThreePart52_2336_4610_6152

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 6152]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 6152] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_6152


namespace E19OutsideThreePart52_2336_4610_6160

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 6160]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 6160] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_6160


namespace E19OutsideThreePart52_2336_4610_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_6208


namespace E19OutsideThreePart52_2336_4610_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_6272


namespace E19OutsideThreePart52_2336_4610_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4610, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4610, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4610_7168


namespace E19OutsideThreePart52_2336_4672_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4672, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4672, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4672_5248


namespace E19OutsideThreePart52_2336_4672_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4672, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4672, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4672_5376


namespace E19OutsideThreePart52_2336_4672_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4672, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4672, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4672_6146


namespace E19OutsideThreePart52_2336_4672_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4672, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4672, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4672_6148


namespace E19OutsideThreePart52_2336_4672_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4672, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4672, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4672_6272


namespace E19OutsideThreePart52_2336_4672_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4672, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4672, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4672_7168


namespace E19OutsideThreePart52_2336_4864_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4864, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4864, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4864_6146


namespace E19OutsideThreePart52_2336_4864_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4864, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4864, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4864_6148


namespace E19OutsideThreePart52_2336_4864_6208

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4864, 6208]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4864, 6208] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4864_6208


namespace E19OutsideThreePart52_2336_4864_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4864, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4864, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4864_6272


namespace E19OutsideThreePart52_2336_4864_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2336, 4864, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2336, 4864, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2336_4864_7168

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.H4 := by
  intro xs hx
  change xs ∈ [[52, 2336, 2688, 4416], [52, 2336, 2688, 4610], [52, 2336, 2688, 4612], [52, 2336, 2688, 4640], [52, 2336, 2688, 4672], [52, 2336, 2688, 4864], [52, 2336, 2688, 5122], [52, 2336, 2688, 5124], [52, 2336, 2688, 5152], [52, 2336, 2688, 5184], [52, 2336, 2688, 5248], [52, 2336, 2688, 5376], [52, 2336, 2688, 6146], [52, 2336, 2688, 6148], [52, 2336, 2688, 6208], [52, 2336, 2688, 7168], [52, 2336, 4416, 4610], [52, 2336, 4416, 4612], [52, 2336, 4416, 4640], [52, 2336, 4416, 4736], [52, 2336, 4416, 6146], [52, 2336, 4416, 6148], [52, 2336, 4416, 6272], [52, 2336, 4416, 6656], [52, 2336, 4610, 5124], [52, 2336, 4610, 5128], [52, 2336, 4610, 5136], [52, 2336, 4610, 5152], [52, 2336, 4610, 5184], [52, 2336, 4610, 5248], [52, 2336, 4610, 5376], [52, 2336, 4610, 6148], [52, 2336, 4610, 6152], [52, 2336, 4610, 6160], [52, 2336, 4610, 6208], [52, 2336, 4610, 6272], [52, 2336, 4610, 7168], [52, 2336, 4672, 5248], [52, 2336, 4672, 5376], [52, 2336, 4672, 6146], [52, 2336, 4672, 6148], [52, 2336, 4672, 6272], [52, 2336, 4672, 7168], [52, 2336, 4864, 6146], [52, 2336, 4864, 6148], [52, 2336, 4864, 6208], [52, 2336, 4864, 6272], [52, 2336, 4864, 7168]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2336_2688_4416.close
  · exact E19OutsideThreePart52_2336_2688_4610.close
  · exact E19OutsideThreePart52_2336_2688_4612.close
  · exact E19OutsideThreePart52_2336_2688_4640.close
  · exact E19OutsideThreePart52_2336_2688_4672.close
  · exact E19OutsideThreePart52_2336_2688_4864.close
  · exact E19OutsideThreePart52_2336_2688_5122.close
  · exact E19OutsideThreePart52_2336_2688_5124.close
  · exact E19OutsideThreePart52_2336_2688_5152.close
  · exact E19OutsideThreePart52_2336_2688_5184.close
  · exact E19OutsideThreePart52_2336_2688_5248.close
  · exact E19OutsideThreePart52_2336_2688_5376.close
  · exact E19OutsideThreePart52_2336_2688_6146.close
  · exact E19OutsideThreePart52_2336_2688_6148.close
  · exact E19OutsideThreePart52_2336_2688_6208.close
  · exact E19OutsideThreePart52_2336_2688_7168.close
  · exact E19OutsideThreePart52_2336_4416_4610.close
  · exact E19OutsideThreePart52_2336_4416_4612.close
  · exact E19OutsideThreePart52_2336_4416_4640.close
  · exact E19OutsideThreePart52_2336_4416_4736.close
  · exact E19OutsideThreePart52_2336_4416_6146.close
  · exact E19OutsideThreePart52_2336_4416_6148.close
  · exact E19OutsideThreePart52_2336_4416_6272.close
  · exact E19OutsideThreePart52_2336_4416_6656.close
  · exact E19OutsideThreePart52_2336_4610_5124.close
  · exact E19OutsideThreePart52_2336_4610_5128.close
  · exact E19OutsideThreePart52_2336_4610_5136.close
  · exact E19OutsideThreePart52_2336_4610_5152.close
  · exact E19OutsideThreePart52_2336_4610_5184.close
  · exact E19OutsideThreePart52_2336_4610_5248.close
  · exact E19OutsideThreePart52_2336_4610_5376.close
  · exact E19OutsideThreePart52_2336_4610_6148.close
  · exact E19OutsideThreePart52_2336_4610_6152.close
  · exact E19OutsideThreePart52_2336_4610_6160.close
  · exact E19OutsideThreePart52_2336_4610_6208.close
  · exact E19OutsideThreePart52_2336_4610_6272.close
  · exact E19OutsideThreePart52_2336_4610_7168.close
  · exact E19OutsideThreePart52_2336_4672_5248.close
  · exact E19OutsideThreePart52_2336_4672_5376.close
  · exact E19OutsideThreePart52_2336_4672_6146.close
  · exact E19OutsideThreePart52_2336_4672_6148.close
  · exact E19OutsideThreePart52_2336_4672_6272.close
  · exact E19OutsideThreePart52_2336_4672_7168.close
  · exact E19OutsideThreePart52_2336_4864_6146.close
  · exact E19OutsideThreePart52_2336_4864_6148.close
  · exact E19OutsideThreePart52_2336_4864_6208.close
  · exact E19OutsideThreePart52_2336_4864_6272.close
  · exact E19OutsideThreePart52_2336_4864_7168.close

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H2_R1_H2_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4

/-! Erdős 19 degree-five star branch. -/
