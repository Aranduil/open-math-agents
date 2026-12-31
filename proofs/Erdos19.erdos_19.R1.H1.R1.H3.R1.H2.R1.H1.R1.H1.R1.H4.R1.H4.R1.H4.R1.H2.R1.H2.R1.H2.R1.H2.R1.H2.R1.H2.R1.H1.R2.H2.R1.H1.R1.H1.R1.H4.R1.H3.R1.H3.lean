import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3080 (α : Type) (reject color : Nat → α)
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
    share 0x279503a1a74a36819652889674653694507a9483725870112524310 (packedPaletteRows 0 0x0),
    share 0x42a6047a53858a39473790821356867a9043918427a031251612450 (packedPaletteRows 0 0x0),
    share 0x836279014783519a536798a245466a5837404267385900112452310 (packedPaletteRows 1 0x11820),
    share 0x46801a9378635747546a9586095a207459835a84321371221021460 (packedPaletteRows 0 0x0),
    share 0x7969464931358073a470568244568073596a52376a9a82112012340 (packedPaletteRows 1 0xf810),
    share 0x9a86051438905768a74398714535a42647198064329391223021650 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x479143a98a6269305a37829785643a85179682657a1670142021340 (packedPaletteRows 0 0x0),
    share 0xa380549745680741a835716939a6463782902367894691225025810 (packedPaletteRows 0 0x0),
    share 0xa7992064a6335198543289a74546635817a0362a785170112852390 (packedPaletteRows 0 0x0),
    share 0x3982094a6658a72546a0741537598653409aa315648491221081620 (packedPaletteRows 0 0x0),
    share 0x2693574a31a5798359a8247565649384607aa764239460112012350 (packedPaletteRows 0 0x0),
    share 0x92837397403465a478a8560216977014896aa452689561235012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3080 : Classical.choose (branch_form_goal 0 4 [524, 560, 3080]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 3080] tree3080 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [3080])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 3080])).mp certify3080 ht
