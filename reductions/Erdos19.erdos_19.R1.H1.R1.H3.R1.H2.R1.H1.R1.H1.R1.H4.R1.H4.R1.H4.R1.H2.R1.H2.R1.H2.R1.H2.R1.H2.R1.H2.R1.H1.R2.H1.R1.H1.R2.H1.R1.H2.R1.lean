import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1

private def keys1 : List (List Nat) := [[52, 2240, 2562, 3076], [52, 2240, 2562, 3080], [52, 2240, 2562, 3088], [52, 2240, 2562, 3104], [52, 2240, 2562, 3328], [52, 2240, 2562, 4354], [52, 2240, 2562, 4356], [52, 2240, 2562, 4360], [52, 2240, 2562, 4368], [52, 2240, 2562, 4384], [52, 2240, 2562, 4416], [52, 2240, 2562, 4612], [52, 2240, 2562, 4616], [52, 2240, 2562, 4624], [52, 2240, 2562, 4640], [52, 2240, 2562, 4672], [52, 2240, 2562, 4736], [52, 2240, 2562, 4864], [52, 2240, 2562, 5122], [52, 2240, 2562, 5124], [52, 2240, 2562, 5128], [52, 2240, 2562, 5136], [52, 2240, 2562, 5152], [52, 2240, 2562, 5184], [52, 2240, 2562, 5248], [52, 2240, 2562, 5376], [52, 2240, 2562, 6148], [52, 2240, 2562, 6152], [52, 2240, 2562, 6160], [52, 2240, 2562, 6176], [52, 2240, 2562, 6400], [52, 2240, 2562, 7168], [52, 2240, 4354, 4612], [52, 2240, 4354, 4616], [52, 2240, 4354, 4624], [52, 2240, 4354, 4640], [52, 2240, 4354, 4672], [52, 2240, 4354, 4736], [52, 2240, 4354, 6148], [52, 2240, 4354, 6152], [52, 2240, 4354, 6160], [52, 2240, 4354, 6176], [52, 2240, 4354, 6656], [52, 2240, 4610, 5124], [52, 2240, 4610, 5128], [52, 2240, 4610, 5136], [52, 2240, 4610, 5152], [52, 2240, 4610, 5184], [52, 2240, 4610, 5248], [52, 2240, 4610, 5376], [52, 2240, 4610, 6148], [52, 2240, 4610, 6152], [52, 2240, 4610, 6160], [52, 2240, 4610, 6176], [52, 2240, 4610, 6400], [52, 2240, 4610, 7168], [52, 2240, 4612, 5136], [52, 2240, 4612, 5152], [52, 2240, 4612, 5184], [52, 2240, 4612, 5248], [52, 2240, 4612, 5376], [52, 2240, 4612, 6146], [52, 2240, 4612, 6152], [52, 2240, 4612, 6160], [52, 2240, 4612, 6176], [52, 2240, 4612, 6400], [52, 2240, 4612, 7168], [52, 2240, 4672, 5248], [52, 2240, 4672, 5376], [52, 2240, 4672, 6146], [52, 2240, 4672, 6148], [52, 2240, 4672, 6176], [52, 2240, 4672, 6400], [52, 2240, 4672, 7168]]
private def keys2 : List (List Nat) := [[52, 2240, 2308, 2562], [52, 2240, 2308, 2568], [52, 2240, 2308, 2576], [52, 2240, 2308, 2592], [52, 2240, 2308, 4354], [52, 2240, 2308, 4360], [52, 2240, 2308, 4368], [52, 2240, 2308, 4384], [52, 2240, 2308, 4416], [52, 2240, 2308, 4610], [52, 2240, 2308, 4612], [52, 2240, 2308, 4616], [52, 2240, 2308, 4624], [52, 2240, 2308, 4640], [52, 2240, 2308, 4672], [52, 2240, 2308, 4736], [52, 2240, 2308, 4864], [52, 2240, 2308, 6146], [52, 2240, 2308, 6152], [52, 2240, 2308, 6160], [52, 2240, 2308, 6176], [52, 2240, 2308, 6656], [52, 2240, 2816, 4354], [52, 2240, 2816, 4356], [52, 2240, 2816, 4384], [52, 2240, 2816, 4416], [52, 2240, 2816, 4610], [52, 2240, 2816, 4612], [52, 2240, 2816, 4640], [52, 2240, 2816, 4672], [52, 2240, 2816, 4736], [52, 2240, 2816, 5122], [52, 2240, 2816, 5124], [52, 2240, 2816, 5152], [52, 2240, 2816, 5184], [52, 2240, 2816, 5248], [52, 2240, 2816, 5376], [52, 2240, 2816, 6146], [52, 2240, 2816, 6148], [52, 2240, 2816, 6176], [52, 2240, 2816, 7168], [52, 2240, 4356, 4610], [52, 2240, 4356, 4616], [52, 2240, 4356, 4624], [52, 2240, 4356, 4640], [52, 2240, 4356, 4672], [52, 2240, 4356, 4736], [52, 2240, 4356, 6146], [52, 2240, 4356, 6152], [52, 2240, 4356, 6160], [52, 2240, 4356, 6176], [52, 2240, 4356, 6656], [52, 2240, 4640, 5184], [52, 2240, 4640, 5248], [52, 2240, 4640, 5376], [52, 2240, 4640, 6146], [52, 2240, 4640, 6148], [52, 2240, 4640, 6400], [52, 2240, 4640, 7168]]
private def keys3 : List (List Nat) := [[52, 2240, 2306, 2564], [52, 2240, 2306, 2568], [52, 2240, 2306, 2576], [52, 2240, 2306, 2592], [52, 2240, 2306, 4356], [52, 2240, 2306, 4360], [52, 2240, 2306, 4368], [52, 2240, 2306, 4384], [52, 2240, 2306, 4416], [52, 2240, 2306, 4610], [52, 2240, 2306, 4612], [52, 2240, 2306, 4616], [52, 2240, 2306, 4624], [52, 2240, 2306, 4640], [52, 2240, 2306, 4672], [52, 2240, 2306, 4736], [52, 2240, 2306, 4864], [52, 2240, 2306, 6148], [52, 2240, 2306, 6152], [52, 2240, 2306, 6160], [52, 2240, 2306, 6176], [52, 2240, 2306, 6656], [52, 2240, 2592, 3328], [52, 2240, 2592, 4354], [52, 2240, 2592, 4356], [52, 2240, 2592, 4384], [52, 2240, 2592, 4416], [52, 2240, 2592, 4610], [52, 2240, 2592, 4612], [52, 2240, 2592, 4672], [52, 2240, 2592, 4736], [52, 2240, 2592, 4864], [52, 2240, 2592, 5122], [52, 2240, 2592, 5124], [52, 2240, 2592, 5152], [52, 2240, 2592, 5184], [52, 2240, 2592, 5248], [52, 2240, 2592, 5376], [52, 2240, 2592, 6146], [52, 2240, 2592, 6148], [52, 2240, 2592, 6400], [52, 2240, 2592, 7168], [52, 2240, 4384, 4610], [52, 2240, 4384, 4612], [52, 2240, 4384, 4672], [52, 2240, 4384, 4736], [52, 2240, 4384, 6146], [52, 2240, 4384, 6148], [52, 2240, 4384, 6656], [52, 2240, 4864, 6146], [52, 2240, 4864, 6148], [52, 2240, 4864, 6176], [52, 2240, 4864, 7168]]
private def keys4 : List (List Nat) := [[52, 2240, 2336, 2562], [52, 2240, 2336, 2564], [52, 2240, 2336, 4354], [52, 2240, 2336, 4356], [52, 2240, 2336, 4416], [52, 2240, 2336, 4610], [52, 2240, 2336, 4612], [52, 2240, 2336, 4640], [52, 2240, 2336, 4672], [52, 2240, 2336, 4736], [52, 2240, 2336, 4864], [52, 2240, 2336, 6146], [52, 2240, 2336, 6148], [52, 2240, 2336, 6656], [52, 2240, 2564, 3088], [52, 2240, 2564, 3104], [52, 2240, 2564, 3328], [52, 2240, 2564, 4354], [52, 2240, 2564, 4356], [52, 2240, 2564, 4360], [52, 2240, 2564, 4368], [52, 2240, 2564, 4384], [52, 2240, 2564, 4416], [52, 2240, 2564, 4610], [52, 2240, 2564, 4616], [52, 2240, 2564, 4624], [52, 2240, 2564, 4640], [52, 2240, 2564, 4672], [52, 2240, 2564, 4736], [52, 2240, 2564, 4864], [52, 2240, 2564, 5122], [52, 2240, 2564, 5124], [52, 2240, 2564, 5128], [52, 2240, 2564, 5136], [52, 2240, 2564, 5152], [52, 2240, 2564, 5184], [52, 2240, 2564, 5248], [52, 2240, 2564, 5376], [52, 2240, 2564, 6146], [52, 2240, 2564, 6152], [52, 2240, 2564, 6160], [52, 2240, 2564, 6176], [52, 2240, 2564, 6400], [52, 2240, 2564, 7168], [52, 2240, 4416, 4610], [52, 2240, 4416, 4612], [52, 2240, 4416, 4640], [52, 2240, 4416, 4736], [52, 2240, 4416, 6146], [52, 2240, 4416, 6148], [52, 2240, 4416, 6176], [52, 2240, 4416, 6656], [52, 2240, 4736, 5376], [52, 2240, 4736, 6146], [52, 2240, 4736, 6148], [52, 2240, 4736, 6176], [52, 2240, 4736, 6400], [52, 2240, 4736, 7168]]

def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1.H2 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2240])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2240])).mp
    (from_cover_form_goal 0 4 [52,2240] [2306, 2308, 2336, 2562, 2564, 2592, 2816, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6176, 6400, 6656] [0, 0, 24, 24, 0, 0, 0, 24, 24, 0, 0, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 0, 2] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2240] [2306, 2308, 2336, 2562, 2564, 2592, 2816, 4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6176, 6400, 6656])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2306])).mp
      (from_cover_form_goal 0 3 [52,2240,2306] [2564, 2568, 2576, 2592, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6152, 6160, 6176, 6656] [0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2306] [2564, 2568, 2576, 2592, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6152, 6160, 6176, 6656])).mpr
    intro a ha ht
    have hkeys : ([2564, 2568, 2576, 2592, 4356, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6148, 6152, 6160, 6176, 6656] : List Nat).all (fun x =>
        keys3.contains [52,2240,2306,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2306,a])).mp
      (h3 [52,2240,2306,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2308])).mp
      (from_cover_form_goal 0 3 [52,2240,2308] [2562, 2568, 2576, 2592, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6146, 6152, 6160, 6176, 6656] [0, 0, 0, 0, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2308] [2562, 2568, 2576, 2592, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6146, 6152, 6160, 6176, 6656])).mpr
    intro a ha ht
    have hkeys : ([2562, 2568, 2576, 2592, 4354, 4360, 4368, 4384, 4416, 4610, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 6146, 6152, 6160, 6176, 6656] : List Nat).all (fun x =>
        keys2.contains [52,2240,2308,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2308,a])).mp
      (h2 [52,2240,2308,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2336])).mp
      (from_cover_form_goal 0 3 [52,2240,2336] [2562, 2564, 4354, 4356, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6656] [0, 0, 24, 24, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 24, 24, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2336] [2562, 2564, 4354, 4356, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6656])).mpr
    intro a ha ht
    have hkeys : ([2562, 2564, 4354, 4356, 4416, 4610, 4612, 4640, 4672, 4736, 4864, 6146, 6148, 6656] : List Nat).all (fun x =>
        keys4.contains [52,2240,2336,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2336,a])).mp
      (h4 [52,2240,2336,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2562])).mp
      (from_cover_form_goal 0 3 [52,2240,2562] [3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6400, 7168] [0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2562] [3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4612, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2240,2562,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2562,a])).mp
      (h1 [52,2240,2562,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2564])).mp
      (from_cover_form_goal 0 3 [52,2240,2564] [3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6400, 7168] [2, 26, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2564] [3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4616, 4624, 4640, 4672, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2240,2564,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2564,a])).mp
      (h4 [52,2240,2564,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2592])).mp
      (from_cover_form_goal 0 3 [52,2240,2592] [3328, 4354, 4356, 4384, 4416, 4610, 4612, 4672, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6400, 7168] [2, 2, 2, 2, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2592] [3328, 4354, 4356, 4384, 4416, 4610, 4612, 4672, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([3328, 4354, 4356, 4384, 4416, 4610, 4612, 4672, 4736, 4864, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6400, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2240,2592,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2592,a])).mp
      (h3 [52,2240,2592,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,2816])).mp
      (from_cover_form_goal 0 3 [52,2240,2816] [4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6176, 7168] [2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 24, 24, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,2816] [4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6176, 7168])).mpr
    intro a ha ht
    have hkeys : ([4354, 4356, 4384, 4416, 4610, 4612, 4640, 4672, 4736, 5122, 5124, 5152, 5184, 5248, 5376, 6146, 6148, 6176, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2240,2816,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,2816,a])).mp
      (h2 [52,2240,2816,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4354])).mp
      (from_cover_form_goal 0 3 [52,2240,4354] [4612, 4616, 4624, 4640, 4672, 4736, 6148, 6152, 6160, 6176, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4354] [4612, 4616, 4624, 4640, 4672, 4736, 6148, 6152, 6160, 6176, 6656])).mpr
    intro a ha ht
    have hkeys : ([4612, 4616, 4624, 4640, 4672, 4736, 6148, 6152, 6160, 6176, 6656] : List Nat).all (fun x =>
        keys1.contains [52,2240,4354,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4354,a])).mp
      (h1 [52,2240,4354,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4356])).mp
      (from_cover_form_goal 0 3 [52,2240,4356] [4610, 4616, 4624, 4640, 4672, 4736, 6146, 6152, 6160, 6176, 6656] [0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 0, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4356] [4610, 4616, 4624, 4640, 4672, 4736, 6146, 6152, 6160, 6176, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4616, 4624, 4640, 4672, 4736, 6146, 6152, 6160, 6176, 6656] : List Nat).all (fun x =>
        keys2.contains [52,2240,4356,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4356,a])).mp
      (h2 [52,2240,4356,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4384])).mp
      (from_cover_form_goal 0 3 [52,2240,4384] [4610, 4612, 4672, 4736, 6146, 6148, 6656] [0, 0, 24, 24, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4384] [4610, 4612, 4672, 4736, 6146, 6148, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4672, 4736, 6146, 6148, 6656] : List Nat).all (fun x =>
        keys3.contains [52,2240,4384,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4384,a])).mp
      (h3 [52,2240,4384,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4416])).mp
      (from_cover_form_goal 0 3 [52,2240,4416] [4610, 4612, 4640, 4736, 6146, 6148, 6176, 6656] [0, 0, 24, 24, 0, 0, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0, 2] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4416] [4610, 4612, 4640, 4736, 6146, 6148, 6176, 6656])).mpr
    intro a ha ht
    have hkeys : ([4610, 4612, 4640, 4736, 6146, 6148, 6176, 6656] : List Nat).all (fun x =>
        keys4.contains [52,2240,4416,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4416,a])).mp
      (h4 [52,2240,4416,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4610])).mp
      (from_cover_form_goal 0 3 [52,2240,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6400, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4610] [5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5124, 5128, 5136, 5152, 5184, 5248, 5376, 6148, 6152, 6160, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2240,4610,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4610,a])).mp
      (h1 [52,2240,4610,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4612])).mp
      (from_cover_form_goal 0 3 [52,2240,4612] [5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6400, 7168] [2, 26, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4612] [5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5136, 5152, 5184, 5248, 5376, 6146, 6152, 6160, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2240,4612,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4612,a])).mp
      (h1 [52,2240,4612,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4640])).mp
      (from_cover_form_goal 0 3 [52,2240,4640] [5184, 5248, 5376, 6146, 6148, 6400, 7168] [2, 2, 2, 2, 0, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4640] [5184, 5248, 5376, 6146, 6148, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5184, 5248, 5376, 6146, 6148, 6400, 7168] : List Nat).all (fun x =>
        keys2.contains [52,2240,4640,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4640,a])).mp
      (h2 [52,2240,4640,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4672])).mp
      (from_cover_form_goal 0 3 [52,2240,4672] [5248, 5376, 6146, 6148, 6176, 6400, 7168] [2, 2, 2, 2, 2, 0, 0, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4672] [5248, 5376, 6146, 6148, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5248, 5376, 6146, 6148, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys1.contains [52,2240,4672,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4672,a])).mp
      (h1 [52,2240,4672,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4736])).mp
      (from_cover_form_goal 0 3 [52,2240,4736] [5376, 6146, 6148, 6176, 6400, 7168] [2, 2, 2, 2, 2, 2, 0, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4736] [5376, 6146, 6148, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5376, 6146, 6148, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2240,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4736,a])).mp
      (h4 [52,2240,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,4864])).mp
      (from_cover_form_goal 0 3 [52,2240,4864] [6146, 6148, 6176, 7168] [2, 2, 2, 2, 2, 2, 2, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,4864] [6146, 6148, 6176, 7168])).mpr
    intro a ha ht
    have hkeys : ([6146, 6148, 6176, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2240,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2240,4864,a])).mp
      (h3 [52,2240,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,6146])).mp
      (from_cover_form_goal 0 3 [52,2240,6146] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,6146] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,6148])).mp
      (from_cover_form_goal 0 3 [52,2240,6148] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,6148] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,6176])).mp
      (from_cover_form_goal 0 3 [52,2240,6176] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,6176] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,6400])).mp
      (from_cover_form_goal 0 3 [52,2240,6400] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,6400] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2240,6656])).mp
      (from_cover_form_goal 0 3 [52,2240,6656] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2240,6656] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H1_R2_H1_R1_H2_R1

/-! Erdős 19 degree-five star branch. -/
