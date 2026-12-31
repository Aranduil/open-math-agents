import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3088 (α : Type) (reject color : Nat → α)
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
    share 0x298802a47561a7392655680a94760384a579749538a653121014320 (packedPaletteRows 1 0x5808),
    share 0x2a347568967890215780a467a8259043a76864a8917563121014320 (packedPaletteRows 0 0x0),
    share 0x8344a7836068a349765617525967723059845147928a91021521360 (packedPaletteRows 1 0x11808),
    share 0x29487798a172503567a06484a52680456a39a368497653121014320 (packedPaletteRows 1 0x5880),
    share 0x6850624243aa87059978a39515a48273a1865456347491029173620 (packedPaletteRows 0 0x0),
    share 0x1852453674a9367054936783a387a1a79856a186945560212012430 (packedPaletteRows 0 0x0),
    share 0x297587a75a33284094391861a645a63981746a48372041052126350 (packedPaletteRows 0 0x0),
    share 0x7a638952a54538709646214493a10741865984297a5951032162830 (packedPaletteRows 0 0x0),
    share 0x6a72094924689a5157308a78a5724835706974a8615563121014320 (packedPaletteRows 0 0x0),
    share 0x3549a8657429803a947256178a360561478986294a7671032125430 (packedPaletteRows 0 0x0),
    share 0x67859a32527843694a28a79427653a97805419438a5560161041320 (packedPaletteRows 0 0x0),
    share 0x705694832104a87948a67a329a3682546970a794258563151012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3088 : Classical.choose (branch_form_goal 0 4 [524, 560, 3088]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 3088] tree3088 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [3088])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 3088])).mp certify3088 ht
