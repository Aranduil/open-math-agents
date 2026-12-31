import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3076 (α : Type) (reject color : Nat → α)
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
    share 0x2a008565a2771a8399463a8941265546678136849574713209123a0 (packedPaletteRows 1 0x5802),
    shareMany (0x31904932a357684a997a650a271587618763a257836654125012340, (packedPaletteRows 0 0x0)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x2314a20698753689446307a9835a6357965785947a2781021512430 (packedPaletteRows 1 0x5880),
    shareMany (0x312057a6a35872929684709438aa4861892797268a1564136013240, (packedPaletteRows 1 0x7802)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    share 0x6025187347938a52473935a9068a8436947a87956414a1012621730 (packedPaletteRows 1 0xd820),
    share 0x7a40629751387948a43546128a798546073651682a9653215012340 (packedPaletteRows 2 0x1f010f802),
    share 0x5370a42781926987342765892514a65a94a85964357941310061320 (packedPaletteRows 0 0x0),
    share 0x49705266a98a8143584637268597a5467a45397a824521320019360 (packedPaletteRows 0 0x0),
    share 0x367238a984275a8461a749635a8a197340768451697560251012430 (packedPaletteRows 0 0x0),
    share 0x8a90467763245709846362a3895239a692475a24137371051152460 (packedPaletteRows 0 0x0),
    share 0x71742a834694365951a768925a4a189720768a56397560351012340 (packedPaletteRows 0 0x0),
    share 0x875096856689a74537242649138473a2a3799a14537341210021560 (packedPaletteRows 0 0x0),
    share 0x6911a47a3a2754834589259481689476756a182639a560320021340 (packedPaletteRows 0 0x0),
    share 0xa2059643a79463845976087142a976818a7312857a9563125012340 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 4 [84, 524, 3076]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 3076] tree3076 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [3076])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 3076])).mp certify3076 ht
