import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1

private def keys1 : List (List Nat) := [[52, 2306, 2564, 3080], [52, 2306, 2564, 3088], [52, 2306, 2564, 3104], [52, 2306, 2564, 3136], [52, 2306, 2564, 3200], [52, 2306, 2564, 4356], [52, 2306, 2564, 4360], [52, 2306, 2564, 4368], [52, 2306, 2564, 4384], [52, 2306, 2564, 4416], [52, 2306, 2564, 4610], [52, 2306, 2564, 4616], [52, 2306, 2564, 4624], [52, 2306, 2564, 4640], [52, 2306, 2564, 4672], [52, 2306, 2564, 4736], [52, 2306, 2564, 4864], [52, 2306, 2564, 5122], [52, 2306, 2564, 5124], [52, 2306, 2564, 5128], [52, 2306, 2564, 5136], [52, 2306, 2564, 5152], [52, 2306, 2564, 5184], [52, 2306, 2564, 5248], [52, 2306, 2564, 5376], [52, 2306, 2564, 6152], [52, 2306, 2564, 6160], [52, 2306, 2564, 6176], [52, 2306, 2564, 6208], [52, 2306, 2564, 6272], [52, 2306, 2564, 7168], [52, 2306, 4360, 6148], [52, 2306, 4360, 6176], [52, 2306, 4360, 6208], [52, 2306, 4360, 6272], [52, 2306, 4360, 6656], [52, 2306, 4368, 4610], [52, 2306, 4368, 4612], [52, 2306, 4368, 4616], [52, 2306, 4368, 4640], [52, 2306, 4368, 4672], [52, 2306, 4368, 4736], [52, 2306, 4368, 6148], [52, 2306, 4368, 6152], [52, 2306, 4368, 6176], [52, 2306, 4368, 6208], [52, 2306, 4368, 6272], [52, 2306, 4368, 6656], [52, 2306, 4416, 4610], [52, 2306, 4416, 4612], [52, 2306, 4416, 4616], [52, 2306, 4416, 4624], [52, 2306, 4416, 4640], [52, 2306, 4416, 4736], [52, 2306, 4416, 6148], [52, 2306, 4416, 6152], [52, 2306, 4416, 6160], [52, 2306, 4416, 6176], [52, 2306, 4416, 6272], [52, 2306, 4416, 6656], [52, 2306, 4736, 5376], [52, 2306, 4736, 6148], [52, 2306, 4736, 6152], [52, 2306, 4736, 6160], [52, 2306, 4736, 6176], [52, 2306, 4736, 6208], [52, 2306, 4736, 7168]]
private def keys2 : List (List Nat) := [[52, 2306, 2568, 3088], [52, 2306, 2568, 3104], [52, 2306, 2568, 3136], [52, 2306, 2568, 3200], [52, 2306, 2568, 4356], [52, 2306, 2568, 4360], [52, 2306, 2568, 4368], [52, 2306, 2568, 4384], [52, 2306, 2568, 4416], [52, 2306, 2568, 4610], [52, 2306, 2568, 4612], [52, 2306, 2568, 4624], [52, 2306, 2568, 4640], [52, 2306, 2568, 4672], [52, 2306, 2568, 4736], [52, 2306, 2568, 4864], [52, 2306, 2568, 5122], [52, 2306, 2568, 5124], [52, 2306, 2568, 5128], [52, 2306, 2568, 5136], [52, 2306, 2568, 5152], [52, 2306, 2568, 5184], [52, 2306, 2568, 5248], [52, 2306, 2568, 5376], [52, 2306, 2568, 6148], [52, 2306, 2568, 6160], [52, 2306, 2568, 6176], [52, 2306, 2568, 6208], [52, 2306, 2568, 6272], [52, 2306, 2568, 7168], [52, 2306, 4356, 4610], [52, 2306, 4356, 4616], [52, 2306, 4356, 4624], [52, 2306, 4356, 4640], [52, 2306, 4356, 4672], [52, 2306, 4356, 4736], [52, 2306, 4356, 6152], [52, 2306, 4356, 6160], [52, 2306, 4356, 6176], [52, 2306, 4356, 6208], [52, 2306, 4356, 6272], [52, 2306, 4356, 6656], [52, 2306, 4384, 4610], [52, 2306, 4384, 4612], [52, 2306, 4384, 4616], [52, 2306, 4384, 4624], [52, 2306, 4384, 4672], [52, 2306, 4384, 4736], [52, 2306, 4384, 6148], [52, 2306, 4384, 6152], [52, 2306, 4384, 6160], [52, 2306, 4384, 6208], [52, 2306, 4384, 6272], [52, 2306, 4384, 6656], [52, 2306, 4610, 5124], [52, 2306, 4610, 5128], [52, 2306, 4610, 5136], [52, 2306, 4610, 5152], [52, 2306, 4610, 5184], [52, 2306, 4610, 5248], [52, 2306, 4610, 5376], [52, 2306, 4610, 6148], [52, 2306, 4610, 6152], [52, 2306, 4610, 6160], [52, 2306, 4610, 6176], [52, 2306, 4610, 6208], [52, 2306, 4610, 6272], [52, 2306, 4610, 7168], [52, 2306, 4624, 5152], [52, 2306, 4624, 5184], [52, 2306, 4624, 5248], [52, 2306, 4624, 5376], [52, 2306, 4624, 6148], [52, 2306, 4624, 6152], [52, 2306, 4624, 6176], [52, 2306, 4624, 6208], [52, 2306, 4624, 6272], [52, 2306, 4624, 7168], [52, 2306, 4864, 6148], [52, 2306, 4864, 6152], [52, 2306, 4864, 6160], [52, 2306, 4864, 6176], [52, 2306, 4864, 6208], [52, 2306, 4864, 6272], [52, 2306, 4864, 7168]]
private def keys3 : List (List Nat) := [[52, 2306, 2576, 3104], [52, 2306, 2576, 3136], [52, 2306, 2576, 3200], [52, 2306, 2576, 4356], [52, 2306, 2576, 4360], [52, 2306, 2576, 4368], [52, 2306, 2576, 4384], [52, 2306, 2576, 4416], [52, 2306, 2576, 4610], [52, 2306, 2576, 4612], [52, 2306, 2576, 4616], [52, 2306, 2576, 4640], [52, 2306, 2576, 4672], [52, 2306, 2576, 4736], [52, 2306, 2576, 4864], [52, 2306, 2576, 5122], [52, 2306, 2576, 5124], [52, 2306, 2576, 5128], [52, 2306, 2576, 5136], [52, 2306, 2576, 5152], [52, 2306, 2576, 5184], [52, 2306, 2576, 5248], [52, 2306, 2576, 5376], [52, 2306, 2576, 6148], [52, 2306, 2576, 6152], [52, 2306, 2576, 6176], [52, 2306, 2576, 6208], [52, 2306, 2576, 6272], [52, 2306, 2576, 7168], [52, 2306, 2688, 4356], [52, 2306, 2688, 4360], [52, 2306, 2688, 4368], [52, 2306, 2688, 4384], [52, 2306, 2688, 4416], [52, 2306, 2688, 4610], [52, 2306, 2688, 4612], [52, 2306, 2688, 4616], [52, 2306, 2688, 4624], [52, 2306, 2688, 4640], [52, 2306, 2688, 4672], [52, 2306, 2688, 4864], [52, 2306, 2688, 5122], [52, 2306, 2688, 5124], [52, 2306, 2688, 5128], [52, 2306, 2688, 5136], [52, 2306, 2688, 5152], [52, 2306, 2688, 5184], [52, 2306, 2688, 5248], [52, 2306, 2688, 5376], [52, 2306, 2688, 6148], [52, 2306, 2688, 6152], [52, 2306, 2688, 6160], [52, 2306, 2688, 6176], [52, 2306, 2688, 6208], [52, 2306, 2688, 7168], [52, 2306, 4616, 5136], [52, 2306, 4616, 5152], [52, 2306, 4616, 5184], [52, 2306, 4616, 5248], [52, 2306, 4616, 5376], [52, 2306, 4616, 6148], [52, 2306, 4616, 6160], [52, 2306, 4616, 6176], [52, 2306, 4616, 6208], [52, 2306, 4616, 6272], [52, 2306, 4616, 7168], [52, 2306, 4640, 5184], [52, 2306, 4640, 5248], [52, 2306, 4640, 5376], [52, 2306, 4640, 6148], [52, 2306, 4640, 6152], [52, 2306, 4640, 6160], [52, 2306, 4640, 6208], [52, 2306, 4640, 6272], [52, 2306, 4640, 7168]]
private def keys4 : List (List Nat) := [[52, 2306, 2592, 3136], [52, 2306, 2592, 3200], [52, 2306, 2592, 4356], [52, 2306, 2592, 4360], [52, 2306, 2592, 4368], [52, 2306, 2592, 4384], [52, 2306, 2592, 4416], [52, 2306, 2592, 4610], [52, 2306, 2592, 4612], [52, 2306, 2592, 4616], [52, 2306, 2592, 4624], [52, 2306, 2592, 4672], [52, 2306, 2592, 4736], [52, 2306, 2592, 4864], [52, 2306, 2592, 5122], [52, 2306, 2592, 5124], [52, 2306, 2592, 5128], [52, 2306, 2592, 5136], [52, 2306, 2592, 5152], [52, 2306, 2592, 5184], [52, 2306, 2592, 5248], [52, 2306, 2592, 5376], [52, 2306, 2592, 6148], [52, 2306, 2592, 6152], [52, 2306, 2592, 6160], [52, 2306, 2592, 6208], [52, 2306, 2592, 6272], [52, 2306, 2592, 7168], [52, 2306, 2624, 3200], [52, 2306, 2624, 4356], [52, 2306, 2624, 4360], [52, 2306, 2624, 4368], [52, 2306, 2624, 4384], [52, 2306, 2624, 4416], [52, 2306, 2624, 4610], [52, 2306, 2624, 4612], [52, 2306, 2624, 4616], [52, 2306, 2624, 4624], [52, 2306, 2624, 4640], [52, 2306, 2624, 4736], [52, 2306, 2624, 4864], [52, 2306, 2624, 5122], [52, 2306, 2624, 5124], [52, 2306, 2624, 5128], [52, 2306, 2624, 5136], [52, 2306, 2624, 5152], [52, 2306, 2624, 5184], [52, 2306, 2624, 5248], [52, 2306, 2624, 5376], [52, 2306, 2624, 6148], [52, 2306, 2624, 6152], [52, 2306, 2624, 6160], [52, 2306, 2624, 6176], [52, 2306, 2624, 6272], [52, 2306, 2624, 7168], [52, 2306, 4612, 5128], [52, 2306, 4612, 5136], [52, 2306, 4612, 5152], [52, 2306, 4612, 5184], [52, 2306, 4612, 5248], [52, 2306, 4612, 5376], [52, 2306, 4612, 6152], [52, 2306, 4612, 6160], [52, 2306, 4612, 6176], [52, 2306, 4612, 6208], [52, 2306, 4612, 6272], [52, 2306, 4612, 7168], [52, 2306, 4672, 5248], [52, 2306, 4672, 5376], [52, 2306, 4672, 6148], [52, 2306, 4672, 6152], [52, 2306, 4672, 6160], [52, 2306, 4672, 6176], [52, 2306, 4672, 6272], [52, 2306, 4672, 7168]]

def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2306])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2306])).mp
    (from_cover_form_goal 0 4 [52,2306] [2564, 2568, 2576, 2592, 2624, 2688, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6152, 6160, 6176, 6208, 6272, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2306] [2564, 2568, 2576, 2592, 2624, 2688, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6152, 6160, 6176, 6208, 6272, 6656])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,2564])).mp
      (from_cover_form_goal 0 3 [52,2306,2564] [3080, 3088, 3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 7168] [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,2564] [3080, 3088, 3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3080, 3088, 3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2306,2564,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,2564,a])).mp
      (h1 [52,2306,2564,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,2568])).mp
      (from_cover_form_goal 0 3 [52,2306,2568] [3088, 3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6176, 6208, 6272, 7168] [2, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,2568] [3088, 3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3088, 3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2306,2568,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,2568,a])).mp
      (h2 [52,2306,2568,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,2576])).mp
      (from_cover_form_goal 0 3 [52,2306,2576] [3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 7168] [2, 2, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,2576] [3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3104, 3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2306,2576,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,2576,a])).mp
      (h3 [52,2306,2576,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,2592])).mp
      (from_cover_form_goal 0 3 [52,2306,2592] [3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] [2, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,2592] [3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3136, 3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2306,2592,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,2592,a])).mp
      (h4 [52,2306,2592,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,2624])).mp
      (from_cover_form_goal 0 3 [52,2306,2624] [3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] [2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,2624] [3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([3200, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2306,2624,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,2624,a])).mp
      (h4 [52,2306,2624,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,2688])).mp
      (from_cover_form_goal 0 3 [52,2306,2688] [4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 7168] [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,2688] [4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 7168])).mpr
    intro a ha ht
    have hkeys : ([4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2306,2688,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,2688,a])).mp
      (h3 [52,2306,2688,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4356])).mp
      (from_cover_form_goal 0 3 [52,2306,4356] [4610, 4616, 4624, 4640, 4672, 4736, 6152, 6160, 6176, 6208, 6272, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4356] [4610, 4616, 4624, 4640, 4672, 4736, 6152, 6160, 6176, 6208, 6272, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4616, 4624, 4640, 4672, 4736, 6152, 6160, 6176, 6208, 6272, 6656] : List Nat).all (fun x =>
        keys2.contains [52,2306,4356,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4356,a])).mp
      (h2 [52,2306,4356,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4360])).mp
      (from_cover_form_goal 0 3 [52,2306,4360] [6148, 6176, 6208, 6272, 6656] [25, 25, 25, 25, 25, 25, 2, 2, 2, 2, 2, 2, 0, 25, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4360] [6148, 6176, 6208, 6272, 6656])).mpr
    intro a ha ht
    have hkeys : ([6148, 6176, 6208, 6272, 6656] : List Nat).all (fun x =>
        keys1.contains [52,2306,4360,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4360,a])).mp
      (h1 [52,2306,4360,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4368])).mp
      (from_cover_form_goal 0 3 [52,2306,4368] [4610, 4612, 4616, 4640, 4672, 4736, 6148, 6152, 6176, 6208, 6272, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4368] [4610, 4612, 4616, 4640, 4672, 4736, 6148, 6152, 6176, 6208, 6272, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4616, 4640, 4672, 4736, 6148, 6152, 6176, 6208, 6272, 6656] : List Nat).all (fun x =>
        keys1.contains [52,2306,4368,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4368,a])).mp
      (h1 [52,2306,4368,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4384])).mp
      (from_cover_form_goal 0 3 [52,2306,4384] [4610, 4612, 4616, 4624, 4672, 4736, 6148, 6152, 6160, 6208, 6272, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4384] [4610, 4612, 4616, 4624, 4672, 4736, 6148, 6152, 6160, 6208, 6272, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4616, 4624, 4672, 4736, 6148, 6152, 6160, 6208, 6272, 6656] : List Nat).all (fun x =>
        keys2.contains [52,2306,4384,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4384,a])).mp
      (h2 [52,2306,4384,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4416])).mp
      (from_cover_form_goal 0 3 [52,2306,4416] [4610, 4612, 4616, 4624, 4640, 4736, 6148, 6152, 6160, 6176, 6272, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4416] [4610, 4612, 4616, 4624, 4640, 4736, 6148, 6152, 6160, 6176, 6272, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4616, 4624, 4640, 4736, 6148, 6152, 6160, 6176, 6272, 6656] : List Nat).all (fun x =>
        keys1.contains [52,2306,4416,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4416,a])).mp
      (h1 [52,2306,4416,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4610])).mp
      (from_cover_form_goal 0 3 [52,2306,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 6272, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2306,4610,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4610,a])).mp
      (h2 [52,2306,4610,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4612])).mp
      (from_cover_form_goal 0 3 [52,2306,4612] [5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 7168] [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4612] [5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5128, 5136, 5152, 5184, 5248, 5376, 6152, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2306,4612,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4612,a])).mp
      (h4 [52,2306,4612,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4616])).mp
      (from_cover_form_goal 0 3 [52,2306,4616] [5136, 5152, 5184, 5248, 5376, 6148, 6160, 6176, 6208, 6272, 7168] [2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4616] [5136, 5152, 5184, 5248, 5376, 6148, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5136, 5152, 5184, 5248, 5376, 6148, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2306,4616,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4616,a])).mp
      (h3 [52,2306,4616,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4624])).mp
      (from_cover_form_goal 0 3 [52,2306,4624] [5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 7168] [2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4624] [5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5152, 5184, 5248, 5376, 6148, 6152, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2306,4624,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4624,a])).mp
      (h2 [52,2306,4624,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4640])).mp
      (from_cover_form_goal 0 3 [52,2306,4640] [5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] [2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4640] [5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5184, 5248, 5376, 6148, 6152, 6160, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2306,4640,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4640,a])).mp
      (h3 [52,2306,4640,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4672])).mp
      (from_cover_form_goal 0 3 [52,2306,4672] [5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] [2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4672] [5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5248, 5376, 6148, 6152, 6160, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2306,4672,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4672,a])).mp
      (h4 [52,2306,4672,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4736])).mp
      (from_cover_form_goal 0 3 [52,2306,4736] [5376, 6148, 6152, 6160, 6176, 6208, 7168] [2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4736] [5376, 6148, 6152, 6160, 6176, 6208, 7168])).mpr
    intro a ha ht
    have hkeys : ([5376, 6148, 6152, 6160, 6176, 6208, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2306,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4736,a])).mp
      (h1 [52,2306,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,4864])).mp
      (from_cover_form_goal 0 3 [52,2306,4864] [6148, 6152, 6160, 6176, 6208, 6272, 7168] [2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,4864] [6148, 6152, 6160, 6176, 6208, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([6148, 6152, 6160, 6176, 6208, 6272, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2306,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2306,4864,a])).mp
      (h2 [52,2306,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6148])).mp
      (from_cover_form_goal 0 3 [52,2306,6148] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6148] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6152])).mp
      (from_cover_form_goal 0 3 [52,2306,6152] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6152] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6160])).mp
      (from_cover_form_goal 0 3 [52,2306,6160] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6160] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6176])).mp
      (from_cover_form_goal 0 3 [52,2306,6176] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6176] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6208])).mp
      (from_cover_form_goal 0 3 [52,2306,6208] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6208] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6272])).mp
      (from_cover_form_goal 0 3 [52,2306,6272] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6272] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2306,6656])).mp
      (from_cover_form_goal 0 3 [52,2306,6656] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2306,6656] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H1_R1_H2_R1

/-! Erdős 19 degree-five star branch. -/
