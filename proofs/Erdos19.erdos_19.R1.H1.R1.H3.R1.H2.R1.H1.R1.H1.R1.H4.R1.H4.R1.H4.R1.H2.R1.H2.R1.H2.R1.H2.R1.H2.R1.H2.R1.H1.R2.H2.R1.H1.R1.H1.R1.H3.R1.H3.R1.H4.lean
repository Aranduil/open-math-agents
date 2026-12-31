import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3136 (α : Type) (reject color : Nat → α)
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
    share 0x6a579a337491528450278469154a573068a93a98625841012627310 (packedPaletteRows 2 0x1b040d808),
    share 0x0341887a916a52a67658940a91577390685a9857632564212024310 (packedPaletteRows 0 0x0),
    share 0x7a852646589329424980921a7935a187301a54473564a1036176820 (packedPaletteRows 0 0x0),
    share 0x949a385246368458a397240891857a16937535a7216560712012340 (packedPaletteRows 0 0x0),
    share 0x438632074a69783598a275981645a531967082957a6061042152340 (packedPaletteRows 0 0x0),
    share 0x86428a3a7393a761a5945817596843605987917845a560221014320 (packedPaletteRows 0 0x0),
    share 0x494563aa38776196438506a6978227a948518a25749051023123460 (packedPaletteRows 0 0x0),
    share 0x45875833796a462590721633a64783a05179297a658a61042128540 (packedPaletteRows 0 0x0),
    share 0x84326926829537a38194a50a57983854a79664953a8560121014320 (packedPaletteRows 0 0x0),
    share 0x304634586978a1372802a96a89527a593064694a731562151014320 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3136 : Classical.choose (branch_form_goal 0 4 [524, 560, 3136]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 3136] tree3136 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [3136])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 3136])).mp certify3136 ht
