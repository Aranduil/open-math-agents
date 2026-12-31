import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Verify one part of the outside-star certificate. -/

namespace E19OutsidePackedGroupfc60b3e6e16eN4

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def packedChoices {α : Type} (rejectZero exclude : α) :
    Nat → Nat → List α → List α
  | 0, _, _ => []
  | n+1, tags, values =>
    match tags &&& 3, values with
    | 0, _ => rejectZero :: packedChoices rejectZero exclude n (tags >>> 2) values
    | 1, _ => exclude :: packedChoices rejectZero exclude n (tags >>> 2) values
    | _, value :: rest => value :: packedChoices rejectZero exclude n (tags >>> 2) rest
    | _, [] => []

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3104 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch (packedChoices (reject 0) exclude 35 0x2aaaaa000000000000 [share 0x2157a236938679a364a8706459768443805784a9532500121412360 (packedPaletteRows 1 0x5880), share 0x41502393437a84567a50837697a986a95674867a592982121012430 (packedPaletteRows 1 0x9802), share 0x26392143a58a1793467a9836597243a681278549a62400150752130 (packedPaletteRows 0 0x0), share 0x64809177a32834926354259a8169653a54a68786a53a71210051420 (packedPaletteRows 0 0x0), share 0x687249673295a43084539874a561587935673951862a60121012340 (packedPaletteRows 0 0x0), share 0xa67036826418a539735479842a69764531875879a41941220051360 (packedPaletteRows 0 0x0), share 0x21862798a34576a4945393a76a948335806796a7582730121012540 (packedPaletteRows 0 0x0), share 0x2145736734897a535492738a6a6593458067896a2456a0121012430 (packedPaletteRows 0 0x0), share 0x47608127a84596235423a87569a657593a4765943a1a71210091420 (packedPaletteRows 0 0x0), share 0x425a9169364783a3647984125826795a26879857216a70110052340 (packedPaletteRows 0 0x0), share 0x7160824634835a137462a19858a5765983a6a396274970120452310 (packedPaletteRows 0 0x0)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3104 : Classical.choose (branch_form_goal 0 4 [84, 524, 3104]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 3104] tree3104 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3328 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch (packedChoices (reject 0) exclude 35 0x2aaa80000000000000 [share 0x60523394846a912a392852879a1942a88a351454736781060165320 (packedPaletteRows 0 0x0), share 0x106755834679832346a28a436714389a546791a2845a92010715230 (packedPaletteRows 0 0x0), share 0x9588323a6463719756a96a24718465375a81a279485041020152360 (packedPaletteRows 0 0x0), share 0x46408836227953a3519a8a592a87969a374679a3614561210014320 (packedPaletteRows 0 0x0), share 0x30346625476a91345324789a6a7954596a179a87251851020172340 (packedPaletteRows 0 0x0), share 0x975022a548a9368a373416579894a6a274954729658561310014230 (packedPaletteRows 0 0x0), share 0x268455457a0633689a897a36273698043875a5931249a1021124560 (packedPaletteRows 0 0x0), share 0x8067a28a2158319532289746a957a637a548614a795564310014320 (packedPaletteRows 0 0x0)])

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3328 : Classical.choose (branch_form_goal 0 4 [84, 524, 3328]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 3328] tree3328 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 4 [84, 524, 6148]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 6148] tree6148 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 0 4 [84, 524, 6160]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 6160] tree6160 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6272 : Classical.choose (branch_form_goal 0 4 [84, 524, 6272]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 6272] tree6272 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 4 [84, 524, 7168]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 7168] tree7168 (by decide +kernel)

private theorem checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [3104, 3328, 6148, 6160, 6272, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 3104])).mp certify3104 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 3328])).mp certify3328 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 6272])).mp certify6272 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 7168])).mp certify7168 ht

end E19OutsidePackedGroupfc60b3e6e16eN4

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := E19OutsidePackedGroupfc60b3e6e16eN4.checked
