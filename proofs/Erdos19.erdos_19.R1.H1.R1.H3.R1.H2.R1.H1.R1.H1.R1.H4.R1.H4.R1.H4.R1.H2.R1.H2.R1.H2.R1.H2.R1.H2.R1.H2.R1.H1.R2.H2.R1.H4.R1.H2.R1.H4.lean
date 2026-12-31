import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1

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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x7408954716534268358a762a91304937849a2558a979a1261021830 (packedPaletteRows 0 0x0),
    share 0x6884a3a3742795084a579617532516759a68128a649560312021430 (packedPaletteRows 0 0x0),
    share 0x7260784759053a988425a4136293a78431703816547941265016820 (packedPaletteRows 0 0x0),
    share 0x6724833824597a193a592a80647561a976857365a81560412012340 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x03483157208394897255a9618747a6769a309831752654125021340 (packedPaletteRows 0 0x0)],
    branch [
    share 0x34854a4927205891576926273a19281660874976345781035163420 (packedPaletteRows 0 0x0),
    share 0xa4382926859756037543a271986654671a94497861a801032142350 (packedPaletteRows 0 0x0),
    share 0xa790582479469573643324615594a836a07875162a96a1021312740 (packedPaletteRows 0 0x0),
    share 0x927034a398536739172768405567920568a94865a91651241014320 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x0873476a1095438514916527a9326a6a58797a59268562341012430 (packedPaletteRows 0 0x0)],
    branch [
    share 0x75605837165281a48a109a438754a79687a09663492961232023150 (packedPaletteRows 0 0x0),
    share 0x382045753491a76839a07928a46795a39085895a731564121012340 (packedPaletteRows 0 0x0),
    share 0xa2807473a9071836935862597469a2398a609837654651241014320 (packedPaletteRows 0 0x0),
    share 0x738034329a52a898797a65403a57630976584865271561241014230 (packedPaletteRows 0 0x0),
    share 0x7960148554368a53908a13724475a18530a93248795931262027610 (packedPaletteRows 0 0x0),
    share 0x56a4289a145987132453706a97a653674058a948621973821016230 (packedPaletteRows 0 0x0),
    share 0x9678249361370a564a8652793798a53584704a59381530121a12460 (packedPaletteRows 0 0x0)],
    branch [
    share 0x28405a92346321a78915a6087928927a39876176354751045164320 (packedPaletteRows 0 0x0),
    share 0x403a2989474381a5781675a029464556a7989285761781032152340 (packedPaletteRows 0 0x0),
    share 0x7260542378798589132259406958720396584896a17561341014320 (packedPaletteRows 0 0x0),
    share 0x4685496472a76965328107a34378a4a0387993a8215701021312640 (packedPaletteRows 0 0x0),
    share 0x894a506476352685758a713243598a6974a0a312689701021321650 (packedPaletteRows 0 0x0),
    share 0xa329281702a5729830784539a85a7490a8564965871561341041230 (packedPaletteRows 0 0x0),
    share 0x38645739a7022486590537481791a609617aa378256651425013240 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3076 : Classical.choose (branch_form_goal 0 5 [524, 3076]) :=
  from_hybrid_multiple_tree 0 5 [524, 3076] tree3076 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x68568232470413959538409a1436a770946283a9786971251016250 (packedPaletteRows 0 0x0),
    share 0x83072a4a3275a461453391786a67938460756147892982101652430 (packedPaletteRows 0 0x0),
    share 0x680a47413254892a7597356127638693704a3964178932101a86420 (packedPaletteRows 0 0x0),
    share 0x8539469754a72383a6a8297427567a3085941469785560211014320 (packedPaletteRows 0 0x0),
    share 0x6208143550937a47579a4234972885437690375a941931261061520 (packedPaletteRows 0 0x0),
    share 0x97847436a352985a6682a7942756386a90758a95714560211014320 (packedPaletteRows 0 0x0),
    share 0xa023856a38975476802971a9276a79a420182419765561435012430 (packedPaletteRows 0 0x0)],
    branch [
    share 0x40245858493217a53676793a8768a98760a59175364391023164520 (packedPaletteRows 0 0x0),
    share 0x692847928341057a6858a6479472a99376121372985560315012340 (packedPaletteRows 0 0x0),
    share 0x63958246a8870389357a96541645342a7968719a362072101412350 (packedPaletteRows 0 0x0),
    share 0x5495478392a905763682a15295a606217849426a873a81303162750 (packedPaletteRows 0 0x0),
    share 0x9886537634a5253a450148764879476031893a47926a01022126350 (packedPaletteRows 0 0x0),
    share 0x245683a528765897a4927a69a28576849035176a398650311014320 (packedPaletteRows 0 0x0),
    share 0x02986a878259932a689a275275467963508415437a6564311014320 (packedPaletteRows 0 0x0)],
    reject 3,
    reject 3,
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    reject 3,
    reject 3,
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3088 : Classical.choose (branch_form_goal 0 5 [524, 3088]) :=
  from_hybrid_multiple_tree 0 5 [524, 3088] tree3088 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    reject 4,
    branch [
    share 0x60a956823581873a6295847a1754299461a75074563a81023134620 (packedPaletteRows 0 0x0),
    share 0x72736539162aa32853165a80984593a829642914657560481014230 (packedPaletteRows 0 0x0),
    share 0x6732759493868649a14786a0565458a42739398a752402011512360 (packedPaletteRows 0 0x0),
    share 0x98a369170452a34566208974259a30a75694749a135561271041320 (packedPaletteRows 0 0x0),
    share 0x96242948a31675654209a83438593a6810476837a41801052132650 (packedPaletteRows 0 0x0),
    reject 4,
    share 0xa23247980a89263106a892726745073986a578a5634654511014320 (packedPaletteRows 0 0x0)],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ],
    branch [
    ]]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3136 : Classical.choose (branch_form_goal 0 5 [524, 3136]) :=
  from_hybrid_multiple_tree 0 5 [524, 3136] tree3136 (by decide +kernel)

private def tree6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6148 : Classical.choose (branch_form_goal 0 5 [524, 6148]) :=
  from_hybrid_multiple_tree 0 5 [524, 6148] tree6148 (by decide +kernel)

private def tree6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6160 : Classical.choose (branch_form_goal 0 5 [524, 6160]) :=
  from_hybrid_multiple_tree 0 5 [524, 6160] tree6160 (by decide +kernel)

private def tree6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6208 : Classical.choose (branch_form_goal 0 5 [524, 6208]) :=
  from_hybrid_multiple_tree 0 5 [524, 6208] tree6208 (by decide +kernel)

private def tree7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify7168 : Classical.choose (branch_form_goal 0 5 [524, 7168]) :=
  from_hybrid_multiple_tree 0 5 [524, 7168] tree7168 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1.H4 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [524] [3076, 3088, 3136, 6148, 6160, 6208, 7168])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 3076])).mp certify3076 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 3088])).mp certify3088 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 3136])).mp certify3136 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6148])).mp certify6148 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6160])).mp certify6160 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6208])).mp certify6208 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 7168])).mp certify7168 ht
