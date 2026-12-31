import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Verify one part of the outside-star certificate. -/

namespace E19OutsidePackedGroupfc60b3e6e16eN3

/- Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private def tree3074 (α : Type) (reject color : Nat → α)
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
    share 0xa12592074382893763659a80a54929768a365746357650141714320 (packedPaletteRows 2 0x2b4015880),
    share 0x70560a38a7919682456829429185a45398576436457a321a0417620 (packedPaletteRows 1 0xfa00),
    share 0x310657254a77a83922639a2846597286a8603746357890141514320 (packedPaletteRows 0 0x0),
    share 0x60450a1798621798353943987129a43587365a37465a81220524610 (packedPaletteRows 0 0x0),
    share 0x4102698953732a8582378279046a76597a836936475690141514320 (packedPaletteRows 0 0x0),
    shareMany (0x025410334a94875378967850a6484a566a387556931961212721340, (packedPaletteRows 2 0x30801804)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x94072126923986474a68a8231598539a564a73354766a0110731420 (packedPaletteRows 1 0x13804),
    share 0x26a18927531547809895473689a429264a458645367a70131063520 (packedPaletteRows 0 0x0),
    share 0x6470582845929a817731a956913a87a59a472535467a81260064210 (packedPaletteRows 0 0x0),
    share 0x2145762793842970a654a886352a6798985a47354678a0131013420 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x792a32114a698626853745870922765a86397a35476590141084320 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0x2a93574626a479897a421253896589a24376a836754860110013720 (packedPaletteRows 0 0x0),
    share 0x6870512a3942a35795822a86194a6798459a8637465580110461320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 4 [84, 524, 3074]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 3074] tree3074 (by decide +kernel)

private theorem checked : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [3074])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 3074])).mp certify3074 ht

end E19OutsidePackedGroupfc60b3e6e16eN3

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := E19OutsidePackedGroupfc60b3e6e16eN3.checked
