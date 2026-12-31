import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1

/-! Separate one small part of the outside-star certificate. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3200 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x2198a43a4695568479578463a437287361a587a3512600120532140 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x37562714189a069486a2a48957895347651aa329856570123032140 (packedPaletteRows 0 0x0),
    share 0x0874012a75436894357265934896823879645364a91691210a51720 (packedPaletteRows 0 0x0),
    share 0x35a26a74187605975188496a82631a750469a328597640123932510 (packedPaletteRows 0 0x0),
    reject 7,
    reject 7,
    share 0x2695141894a6378a4a47365982379573a8569a68732560120032140 (packedPaletteRows 0 0x0),
    share 0x2180447243a69a3753489756a591685369878976251670120531240 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3200 : Classical.choose (branch_form_goal 0 4 [84, 644, 3200]) :=
  from_hybrid_multiple_tree 0 4 [84, 644, 3200] tree3200 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 4 [84, 644, 6656]) :=
  from_hybrid_multiple_tree 0 4 [84, 644, 6656] tree6656 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 644] [3200, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 644, 3200])).mp certify3200 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 644, 6656])).mp certify6656 ht
