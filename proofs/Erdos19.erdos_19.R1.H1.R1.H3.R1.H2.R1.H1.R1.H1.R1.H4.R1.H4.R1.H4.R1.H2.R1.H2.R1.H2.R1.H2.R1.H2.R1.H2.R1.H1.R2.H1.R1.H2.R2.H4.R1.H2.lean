import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1

open E19OutsideBoundedTree

namespace OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1

private def keys1 : List (List Nat) := [[52, 2624, 3200, 4736], [52, 2624, 3200, 4864], [52, 2624, 3200, 5184], [52, 2624, 3200, 5376], [52, 2624, 3200, 6146], [52, 2624, 3200, 6148], [52, 2624, 3200, 6176], [52, 2624, 3200, 6400]]
private def keys2 : List (List Nat) := [[52, 2624, 3328, 4736], [52, 2624, 3328, 4864], [52, 2624, 3328, 5184], [52, 2624, 3328, 5248], [52, 2624, 3328, 6146], [52, 2624, 3328, 6148], [52, 2624, 3328, 6176], [52, 2624, 3328, 6272], [52, 2624, 5376, 6146], [52, 2624, 5376, 6148], [52, 2624, 5376, 6176], [52, 2624, 5376, 6272]]
private def keys3 : List (List Nat) := [[52, 2624, 4736, 5376], [52, 2624, 4736, 6146], [52, 2624, 4736, 6148], [52, 2624, 4736, 6176], [52, 2624, 4736, 6400], [52, 2624, 4736, 7168], [52, 2624, 5184, 6146], [52, 2624, 5184, 6148], [52, 2624, 5184, 6176], [52, 2624, 5184, 6272], [52, 2624, 5184, 6400]]
private def keys4 : List (List Nat) := [[52, 2624, 4864, 5248], [52, 2624, 4864, 6146], [52, 2624, 4864, 6148], [52, 2624, 4864, 6176], [52, 2624, 4864, 6272], [52, 2624, 4864, 7168], [52, 2624, 5248, 6146], [52, 2624, 5248, 6148], [52, 2624, 5248, 6176], [52, 2624, 5248, 6400]]

private def H1 : Prop := ∀ xs ∈ keys1, Classical.choose (branch_form_goal 0 3 xs)
private def H2 : Prop := ∀ xs ∈ keys2, Classical.choose (branch_form_goal 0 3 xs)
private def H3 : Prop := ∀ xs ∈ keys3, Classical.choose (branch_form_goal 0 3 xs)
private def H4 : Prop := ∀ xs ∈ keys4, Classical.choose (branch_form_goal 0 3 xs)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 22000000 in
private theorem main : H1 → H2 → H3 → H4 → OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1.H2 := by
  intro h1 h2 h3 h4

  apply (Classical.choose_spec (cover_form_goal 0 5 [52] [2624])).mpr
  intro m hm ht
  obtain rfl := List.mem_singleton.mp hm
  refine (Classical.choose_spec (branch_form_goal 0 5 [52,2624])).mp
    (from_cover_form_goal 0 4 [52,2624] [3200, 3328, 4736, 4864, 5184, 5248, 5376, 6146, 6148, 6176, 6272, 6400, 7168] [2, 2, 2, 2, 2, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 0, 24, 24, 0, 0, 0, 0] (by decide +kernel) ?_) ht
  apply (Classical.choose_spec (cover_form_goal 0 4 [52,2624] [3200, 3328, 4736, 4864, 5184, 5248, 5376, 6146, 6148, 6176, 6272, 6400, 7168])).mpr
  intro m hm hz
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,3200])).mp
      (from_cover_form_goal 0 3 [52,2624,3200] [4736, 4864, 5184, 5376, 6146, 6148, 6176, 6400] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,3200] [4736, 4864, 5184, 5376, 6146, 6148, 6176, 6400])).mpr
    intro a ha ht
    have hkeys : ([4736, 4864, 5184, 5376, 6146, 6148, 6176, 6400] : List Nat).all (fun x =>
        keys1.contains [52,2624,3200,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,3200,a])).mp
      (h1 [52,2624,3200,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,3328])).mp
      (from_cover_form_goal 0 3 [52,2624,3328] [4736, 4864, 5184, 5248, 6146, 6148, 6176, 6272] [1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 3, 3, 3, 3, 3, 0, 0, 0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,3328] [4736, 4864, 5184, 5248, 6146, 6148, 6176, 6272])).mpr
    intro a ha ht
    have hkeys : ([4736, 4864, 5184, 5248, 6146, 6148, 6176, 6272] : List Nat).all (fun x =>
        keys2.contains [52,2624,3328,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,3328,a])).mp
      (h2 [52,2624,3328,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,4736])).mp
      (from_cover_form_goal 0 3 [52,2624,4736] [5376, 6146, 6148, 6176, 6400, 7168] [3, 3, 3, 3, 3, 3, 0, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,4736] [5376, 6146, 6148, 6176, 6400, 7168])).mpr
    intro a ha ht
    have hkeys : ([5376, 6146, 6148, 6176, 6400, 7168] : List Nat).all (fun x =>
        keys3.contains [52,2624,4736,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,4736,a])).mp
      (h3 [52,2624,4736,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,4864])).mp
      (from_cover_form_goal 0 3 [52,2624,4864] [5248, 6146, 6148, 6176, 6272, 7168] [3, 3, 3, 3, 3, 3, 0, 0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,4864] [5248, 6146, 6148, 6176, 6272, 7168])).mpr
    intro a ha ht
    have hkeys : ([5248, 6146, 6148, 6176, 6272, 7168] : List Nat).all (fun x =>
        keys4.contains [52,2624,4864,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,4864,a])).mp
      (h4 [52,2624,4864,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,5184])).mp
      (from_cover_form_goal 0 3 [52,2624,5184] [6146, 6148, 6176, 6272, 6400] [0, 0, 24, 24, 0, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,5184] [6146, 6148, 6176, 6272, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6148, 6176, 6272, 6400] : List Nat).all (fun x =>
        keys3.contains [52,2624,5184,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,5184,a])).mp
      (h3 [52,2624,5184,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,5248])).mp
      (from_cover_form_goal 0 3 [52,2624,5248] [6146, 6148, 6176, 6400] [0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,5248] [6146, 6148, 6176, 6400])).mpr
    intro a ha ht
    have hkeys : ([6146, 6148, 6176, 6400] : List Nat).all (fun x =>
        keys4.contains [52,2624,5248,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,5248,a])).mp
      (h4 [52,2624,5248,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,5376])).mp
      (from_cover_form_goal 0 3 [52,2624,5376] [6146, 6148, 6176, 6272] [0, 0, 24, 24, 0, 0] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,5376] [6146, 6148, 6176, 6272])).mpr
    intro a ha ht
    have hkeys : ([6146, 6148, 6176, 6272] : List Nat).all (fun x =>
        keys2.contains [52,2624,5376,x]) = true := by decide +kernel
    have hm := List.contains_iff_mem.mp (List.all_eq_true.mp hkeys a ha)
    exact (Classical.choose_spec (branch_form_goal 0 3 [52,2624,5376,a])).mp
      (h2 [52,2624,5376,a] hm) ht
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,6146])).mp
      (from_cover_form_goal 0 3 [52,2624,6146] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,6146] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,6148])).mp
      (from_cover_form_goal 0 3 [52,2624,6148] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,6148] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,6176])).mp
      (from_cover_form_goal 0 3 [52,2624,6176] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,6176] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,6272])).mp
      (from_cover_form_goal 0 3 [52,2624,6272] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,6272] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,6400])).mp
      (from_cover_form_goal 0 3 [52,2624,6400] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,6400] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim
  · refine (Classical.choose_spec (branch_form_goal 0 4 [52,2624,7168])).mp
      (from_cover_form_goal 0 3 [52,2624,7168] [] [] (by decide +kernel) ?_) hz
    apply (Classical.choose_spec (cover_form_goal 0 3 [52,2624,7168] [])).mpr
    intro a ha
    exact (List.not_mem_nil ha).elim

end OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1

namespace RangeProof1

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2624_3200_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_4736


namespace E19OutsideThreePart52_2624_3200_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] [])],
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_4864


namespace E19OutsideThreePart52_2624_3200_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_5184


namespace E19OutsideThreePart52_2624_3200_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_5376


namespace E19OutsideThreePart52_2624_3200_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_6146


namespace E19OutsideThreePart52_2624_3200_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_6148


namespace E19OutsideThreePart52_2624_3200_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_6176


namespace E19OutsideThreePart52_2624_3200_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3200, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3200, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3200_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange1 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1.H1 := by
  intro xs hx
  change xs ∈ [[52, 2624, 3200, 4736], [52, 2624, 3200, 4864], [52, 2624, 3200, 5184], [52, 2624, 3200, 5376], [52, 2624, 3200, 6146], [52, 2624, 3200, 6148], [52, 2624, 3200, 6176], [52, 2624, 3200, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2624_3200_4736.close
  · exact E19OutsideThreePart52_2624_3200_4864.close
  · exact E19OutsideThreePart52_2624_3200_5184.close
  · exact E19OutsideThreePart52_2624_3200_5376.close
  · exact E19OutsideThreePart52_2624_3200_6146.close
  · exact E19OutsideThreePart52_2624_3200_6148.close
  · exact E19OutsideThreePart52_2624_3200_6176.close
  · exact E19OutsideThreePart52_2624_3200_6400.close

end RangeProof1

namespace RangeProof2

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2624_3328_4736

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inr [],
  .inr [],
  .inl 23,
  .inl 23,
  .inr []]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 4736]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 4736] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_4736


namespace E19OutsideThreePart52_2624_3328_4864

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inl 2,
  .inr [.inr (ends [] []), .inr (ends [] []), .inl 23, .inl 23, .inr (ends [] []), .inr (ends [] [])],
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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 4864]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 4864] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_4864


namespace E19OutsideThreePart52_2624_3328_5184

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 5184]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 5184] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_5184


namespace E19OutsideThreePart52_2624_3328_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_5248


namespace E19OutsideThreePart52_2624_3328_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_6146


namespace E19OutsideThreePart52_2624_3328_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_6148


namespace E19OutsideThreePart52_2624_3328_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_6176


namespace E19OutsideThreePart52_2624_3328_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 3328, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 3328, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_3328_6272


namespace E19OutsideThreePart52_2624_5376_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5376, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5376, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5376_6146


namespace E19OutsideThreePart52_2624_5376_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5376, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5376, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5376_6148


namespace E19OutsideThreePart52_2624_5376_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5376, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5376, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5376_6176


namespace E19OutsideThreePart52_2624_5376_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5376, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5376, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5376_6272

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange2 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1.H2 := by
  intro xs hx
  change xs ∈ [[52, 2624, 3328, 4736], [52, 2624, 3328, 4864], [52, 2624, 3328, 5184], [52, 2624, 3328, 5248], [52, 2624, 3328, 6146], [52, 2624, 3328, 6148], [52, 2624, 3328, 6176], [52, 2624, 3328, 6272], [52, 2624, 5376, 6146], [52, 2624, 5376, 6148], [52, 2624, 5376, 6176], [52, 2624, 5376, 6272]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2624_3328_4736.close
  · exact E19OutsideThreePart52_2624_3328_4864.close
  · exact E19OutsideThreePart52_2624_3328_5184.close
  · exact E19OutsideThreePart52_2624_3328_5248.close
  · exact E19OutsideThreePart52_2624_3328_6146.close
  · exact E19OutsideThreePart52_2624_3328_6148.close
  · exact E19OutsideThreePart52_2624_3328_6176.close
  · exact E19OutsideThreePart52_2624_3328_6272.close
  · exact E19OutsideThreePart52_2624_5376_6146.close
  · exact E19OutsideThreePart52_2624_5376_6148.close
  · exact E19OutsideThreePart52_2624_5376_6176.close
  · exact E19OutsideThreePart52_2624_5376_6272.close

end RangeProof2

namespace RangeProof3

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2624_4736_5376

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4736, 5376]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4736, 5376] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4736_5376


namespace E19OutsideThreePart52_2624_4736_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4736, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4736, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4736_6146


namespace E19OutsideThreePart52_2624_4736_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4736, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4736, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4736_6148


namespace E19OutsideThreePart52_2624_4736_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4736, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4736, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4736_6176


namespace E19OutsideThreePart52_2624_4736_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4736, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4736, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4736_6400


namespace E19OutsideThreePart52_2624_4736_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4736, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4736, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4736_7168


namespace E19OutsideThreePart52_2624_5184_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5184, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5184, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5184_6146


namespace E19OutsideThreePart52_2624_5184_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5184, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5184, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5184_6148


namespace E19OutsideThreePart52_2624_5184_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5184, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5184, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5184_6176


namespace E19OutsideThreePart52_2624_5184_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5184, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5184, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5184_6272


namespace E19OutsideThreePart52_2624_5184_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5184, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5184, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5184_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange3 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1.H3 := by
  intro xs hx
  change xs ∈ [[52, 2624, 4736, 5376], [52, 2624, 4736, 6146], [52, 2624, 4736, 6148], [52, 2624, 4736, 6176], [52, 2624, 4736, 6400], [52, 2624, 4736, 7168], [52, 2624, 5184, 6146], [52, 2624, 5184, 6148], [52, 2624, 5184, 6176], [52, 2624, 5184, 6272], [52, 2624, 5184, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2624_4736_5376.close
  · exact E19OutsideThreePart52_2624_4736_6146.close
  · exact E19OutsideThreePart52_2624_4736_6148.close
  · exact E19OutsideThreePart52_2624_4736_6176.close
  · exact E19OutsideThreePart52_2624_4736_6400.close
  · exact E19OutsideThreePart52_2624_4736_7168.close
  · exact E19OutsideThreePart52_2624_5184_6146.close
  · exact E19OutsideThreePart52_2624_5184_6148.close
  · exact E19OutsideThreePart52_2624_5184_6176.close
  · exact E19OutsideThreePart52_2624_5184_6272.close
  · exact E19OutsideThreePart52_2624_5184_6400.close

end RangeProof3

namespace RangeProof4

private def byteWords : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, value => value % 256 :: byteWords n (value >>> 8)

private def ends (chunks fallbacks : List (Nat × Nat)) : List (Sum Nat Nat) :=
  ((chunks.flatMap fun (n,value) => byteWords n value).zipIdx).map fun (tag,i) =>
    if tag == 255 then .inr ((fallbacks.lookup i).getD 0) else .inl tag

namespace E19OutsideThreePart52_2624_4864_5248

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
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4864, 5248]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4864, 5248] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4864_5248


namespace E19OutsideThreePart52_2624_4864_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4864, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4864, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4864_6146


namespace E19OutsideThreePart52_2624_4864_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4864, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4864, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4864_6148


namespace E19OutsideThreePart52_2624_4864_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4864, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4864, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4864_6176


namespace E19OutsideThreePart52_2624_4864_6272

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4864, 6272]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4864, 6272] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4864_6272


namespace E19OutsideThreePart52_2624_4864_7168

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 4864, 7168]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 4864, 7168] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_4864_7168


namespace E19OutsideThreePart52_2624_5248_6146

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5248, 6146]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5248, 6146] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5248_6146


namespace E19OutsideThreePart52_2624_5248_6148

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5248, 6148]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5248, 6148] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5248_6148


namespace E19OutsideThreePart52_2624_5248_6176

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5248, 6176]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5248, 6176] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5248_6176


namespace E19OutsideThreePart52_2624_5248_6400

private def tables : List (Nat × List (Nat × Nat)) := [
  ]
private def steps : List (Sum Nat (List (Sum Nat (List (Sum Nat Nat))))) := [
  ]

set_option maxRecDepth 24000 in
set_option maxHeartbeats 100000000 in
theorem close : Classical.choose
    (E19OutsideBoundedTree.branch_form_goal 0 3 [52, 2624, 5248, 6400]) :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.three_complete 0 [52, 2624, 5248, 6400] tables steps (by decide +kernel)

end E19OutsideThreePart52_2624_5248_6400

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem validatedRange4 : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1.H4 := by
  intro xs hx
  change xs ∈ [[52, 2624, 4864, 5248], [52, 2624, 4864, 6146], [52, 2624, 4864, 6148], [52, 2624, 4864, 6176], [52, 2624, 4864, 6272], [52, 2624, 4864, 7168], [52, 2624, 5248, 6146], [52, 2624, 5248, 6148], [52, 2624, 5248, 6176], [52, 2624, 5248, 6400]] at hx
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact E19OutsideThreePart52_2624_4864_5248.close
  · exact E19OutsideThreePart52_2624_4864_6146.close
  · exact E19OutsideThreePart52_2624_4864_6148.close
  · exact E19OutsideThreePart52_2624_4864_6176.close
  · exact E19OutsideThreePart52_2624_4864_6272.close
  · exact E19OutsideThreePart52_2624_4864_7168.close
  · exact E19OutsideThreePart52_2624_5248_6146.close
  · exact E19OutsideThreePart52_2624_5248_6148.close
  · exact E19OutsideThreePart52_2624_5248_6176.close
  · exact E19OutsideThreePart52_2624_5248_6400.close

end RangeProof4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1.H2 :=
  OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H1_R1_H2_R2_H4_R1_H2_R1.main RangeProof1.validatedRange1 RangeProof2.validatedRange2 RangeProof3.validatedRange3 RangeProof4.validatedRange4

/-! Erdős 19 degree-five star branch. -/
