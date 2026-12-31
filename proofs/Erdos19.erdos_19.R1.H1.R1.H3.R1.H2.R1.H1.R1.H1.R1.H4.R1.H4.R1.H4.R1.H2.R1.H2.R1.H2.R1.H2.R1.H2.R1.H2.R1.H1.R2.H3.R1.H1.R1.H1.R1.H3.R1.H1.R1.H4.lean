import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1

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
    share 0x6023a8634a31621975946875a472958540735839471791012528360 (packedPaletteRows 2 0x1b040d808),
    share 0x042a773488a521829697654a365a9324785aa986271563110014230 (packedPaletteRows 0 0x0),
    share 0x7265429a3584a62986413587092629a507a84545376891031173420 (packedPaletteRows 0 0x0),
    share 0x71725986934460a8a1543489a57a8569678991a2376560231013240 (packedPaletteRows 0 0x0),
    share 0x29a6530a79883755376172a584954648693a3984a26061021124350 (packedPaletteRows 0 0x0),
    share 0x7846a932839450695127872a613a5739487aa761489560261013420 (packedPaletteRows 0 0x0),
    share 0x4562a89325a7859643a97068595a7684306768931a4071021142350 (packedPaletteRows 0 0x0),
    share 0x829a615543876672a848a09317394a54607392763150a1012329680 (packedPaletteRows 0 0x0),
    share 0x32447a2568a2997a3673698416a793459a72192856a560110014230 (packedPaletteRows 0 0x0),
    share 0xa8372285703a635489972a0316935870849a1295648564115012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3136 : Classical.choose (branch_form_goal 0 4 [84, 524, 3136]) :=
  from_hybrid_multiple_tree 0 4 [84, 524, 3136] tree3136 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [84, 524] [3136])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [84, 524, 3136])).mp certify3136 ht
