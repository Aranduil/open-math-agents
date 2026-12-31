import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def tree3104 (α : Type) (reject color : Nat → α)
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
    share 0x085429379867a033a1a765994a866347a590a837514562121014320 (packedPaletteRows 0 0x0),
    share 0x046519837276304a695876a745a16973584038a54928a1212025310 (packedPaletteRows 0 0x0),
    share 0x05a734859123697359460a87694a834a6097a974651652121014320 (packedPaletteRows 0 0x0),
    share 0x748a08793a12509683407134a54697864153a99a542691262321870 (packedPaletteRows 0 0x0),
    share 0x269847a15385a4706453769a1a251983726573a5684960124023810 (packedPaletteRows 0 0x0),
    share 0x6489013743a859621a436578086a074a23895379842291215057410 (packedPaletteRows 0 0x0),
    share 0x76329a4852914980747653a9a5823846a597a785369560121013420 (packedPaletteRows 0 0x0),
    share 0x8a23745243627a8964872a67a1891360758961a8935560514014320 (packedPaletteRows 0 0x0),
    share 0x758059a4720134aa3473698648199658374083a9752391212026510 (packedPaletteRows 0 0x0),
    share 0x65697134a8274a946a438519a2452781605938a9567790123023640 (packedPaletteRows 0 0x0),
    share 0x4028469379028a57918a627257368795a460a459713563151013420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3104 : Classical.choose (branch_form_goal 0 4 [524, 560, 3104]) :=
  from_hybrid_multiple_tree 0 4 [524, 560, 3104] tree3104 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [3104])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 3104])).mp certify3104 ht
