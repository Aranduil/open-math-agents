import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x67062374651538499384780a2937178a8a206539564592411012670 (packedPaletteRows 0 0x0),
    share 0x4a289137a21937086329748592a8576a4a168775346960513045120 (packedPaletteRows 0 0x0),
    share 0x974098238a0642573623574691a84a738a6940653a8a91521018270 (packedPaletteRows 0 0x0),
    share 0x37086a24a9569383725759438016987a02689a98476561421014230 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x7549895338640a9485307928416421690a67156725a561238012340 (packedPaletteRows 0 0x0)],
    branch [
    share 0x59620a75834791828374918a2390665a576314374659a0218615720 (packedPaletteRows 0 0x0),
    share 0x6431a779482a8306873946193723854875196a9a648560122021430 (packedPaletteRows 0 0x0),
    share 0x73041a264558693a8456792830a59480a29174416759a1326072130 (packedPaletteRows 0 0x0),
    share 0x59627384a29845475191867032a683758a613936574930214016520 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x507184690a34854957317a293686a7728419a09a625653215021430 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa7927638921369048634545a78179a455367a9538a6650211012340 (packedPaletteRows 0 0x0),
    share 0x596a308396287395945715847a2654364710a974816401022126350 (packedPaletteRows 0 0x0),
    share 0x87205343a505894674982671aa4687764a2350567a4691321012580 (packedPaletteRows 0 0x0),
    share 0x7a4835a37492082963a08963134a760682975489657651521014230 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0xa628217a305279984639508a77265407a9385657164654131041320 (packedPaletteRows 0 0x0)],
    branch [
    share 0x75a2831479674208365869013545837a64297a48937390211a61250 (packedPaletteRows 0 0x0),
    share 0x835a071985472a8359664501a97645987340a2a2968062311421350 (packedPaletteRows 0 0x0),
    share 0x427023983a018652a58a8957656743875a4920296a1653141014230 (packedPaletteRows 0 0x0),
    share 0x287345472936289788163059a34765a289675464a17560151014230 (packedPaletteRows 0 0x0),
    share 0x7553147806598aa6964830927294a38097542a4a671971321021530 (packedPaletteRows 0 0x0),
    share 0x6765a839029a37a4889a30147937a54087269572986561241041230 (packedPaletteRows 0 0x0),
    share 0x08a33467105a7258969754a8197864732586a086293562411013240 (packedPaletteRows 0 0x0)],
    branch [
    share 0x74279a387293651a59852a809148124713a876915a7650435012340 (packedPaletteRows 0 0x0),
    share 0x76a039947a7285138428543621a64a38a5647068739492011516720 (packedPaletteRows 0 0x0),
    share 0x89384594a20378518729407564a56206795a3876a91652131014320 (packedPaletteRows 0 0x0),
    share 0x977032a34886929353560471a54a83267a95488a649491021517230 (packedPaletteRows 0 0x0),
    share 0xa675438982675378a809415a2946852750394665947491321021380 (packedPaletteRows 0 0x0),
    share 0xa7768654398259a3241953a687869a2485976098a57650121014230 (packedPaletteRows 0 0x0),
    share 0xa27985a2a403739a557461982396879453768067453480211361a20 (packedPaletteRows 0 0x0)],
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
private theorem certify3074 : Classical.choose (branch_form_goal 0 5 [524, 3074]) :=
  from_hybrid_multiple_tree 0 5 [524, 3074] tree3074 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x966047248505639a8352a84271973857a894607a526a91321017530 (packedPaletteRows 0 0x0),
    branch [
    ],
    share 0xa69568245330142a95372069a647083a956453a9761491821018520 (packedPaletteRows 0 0x0),
    share 0x2531a8839a36275849747968a6459a60243579536a2460121051380 (packedPaletteRows 0 0x0),
    reject 3,
    reject 3,
    share 0x013547582876938497a0a695367a798460529562847563121021430 (packedPaletteRows 0 0x0)],
    branch [
    share 0x370564624a7012984974681293558a987a35109834aa91236016720 (packedPaletteRows 0 0x0),
    branch [
    ],
    branch [
    ],
    share 0x7345a8293496274a7687205193659783645aa145983560121013420 (packedPaletteRows 0 0x0),
    share 0x5875a387309a46491967084234658750916aa216975091232428130 (packedPaletteRows 0 0x0),
    share 0x763a58a28790235394a756912654936875a034597a8a90121816320 (packedPaletteRows 0 0x0),
    share 0x437978436a5401975316a85248a99786a3202438179a65121028750 (packedPaletteRows 0 0x0)],
    branch [
    share 0xa605a32435846743197307296157498742906a97834691521012850 (packedPaletteRows 0 0x0),
    share 0x6732a4859a83761a8592958071396568497a74295a6560412012430 (packedPaletteRows 0 0x0),
    share 0x562830a49397a883a456217496453a792065915a768750121862340 (packedPaletteRows 0 0x0),
    share 0x86204aa365826497805a93216579675980a494135a7491721015820 (packedPaletteRows 0 0x0),
    share 0x2795638584296438a309a165254386503a744319867a91721071820 (packedPaletteRows 0 0x0),
    share 0x6a6247984935a643579a482015462307a8953185a76950121712340 (packedPaletteRows 0 0x0),
    share 0x08563a644579417828097a26579297a48063654a381562131013420 (packedPaletteRows 0 0x0)],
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
private theorem certify3080 : Classical.choose (branch_form_goal 0 5 [524, 3080]) :=
  from_hybrid_multiple_tree 0 5 [524, 3080] tree3080 (by decide +kernel)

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
    reject 0,
    reject 0,
    reject 0,
    branch [
    share 0x870264a9730a3576934a5761865489489527a052a69561231014230 (packedPaletteRows 0 0x0),
    share 0x39863078255793564607824134367895647a1452a699a2011412530 (packedPaletteRows 0 0x0),
    share 0x965238497a04967160892a375a78a76085918357416651243013420 (packedPaletteRows 0 0x0),
    share 0x35047982a607632854a258769582478395607864a19561931014320 (packedPaletteRows 0 0x0),
    share 0x572084988312a630531a7699457a36a95084836a592791422065810 (packedPaletteRows 0 0x0),
    share 0x683573a2536997a197a45833467a428967508749216560211014230 (packedPaletteRows 0 0x0),
    share 0x70238647895292a219a8507527460759a38639a8674654131014320 (packedPaletteRows 0 0x0)],
    branch [
    share 0x234576950719a667370a894319a4858490a2566a285561321014230 (packedPaletteRows 0 0x0),
    share 0x277189855670233644a930785836543a497669483a1940121a61250 (packedPaletteRows 0 0x0),
    share 0x0a69074876853a498985216076543074592a8193a24a52131421360 (packedPaletteRows 0 0x0),
    share 0x722a98958054369a7290a76457620365798467831a5561341041320 (packedPaletteRows 0 0x0),
    share 0x6823952a69787281983045a45763845a62979a27416560311014230 (packedPaletteRows 0 0x0),
    reject 4,
    share 0x36a77250982a2580126987a72654897063459853164654131041320 (packedPaletteRows 0 0x0)],
    branch [
    share 0x7672536a853942a453075a8196453728a67034438a6491021816250 (packedPaletteRows 0 0x0),
    share 0x79839765842a634823156a8095649797a5642a84597650131041230 (packedPaletteRows 0 0x0),
    share 0x3685547a753418a1460a7312947a475690382368a94891922026510 (packedPaletteRows 0 0x0),
    share 0x9a836495a36278765479a124276539a470861784a95560211014320 (packedPaletteRows 0 0x0),
    share 0x58072986a3879a57369a508347650659a2748794261651421014230 (packedPaletteRows 0 0x0),
    share 0x57685490634a691a5460827849a708a79143231a589491322025160 (packedPaletteRows 0 0x0),
    share 0x36876459a01367490758143759283827965aa6589721a2011352640 (packedPaletteRows 0 0x0)],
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
private theorem certify3104 : Classical.choose (branch_form_goal 0 5 [524, 3104]) :=
  from_hybrid_multiple_tree 0 5 [524, 3104] tree3104 (by decide +kernel)

private def tree6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6146 : Classical.choose (branch_form_goal 0 5 [524, 6146]) :=
  from_hybrid_multiple_tree 0 5 [524, 6146] tree6146 (by decide +kernel)

private def tree6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6152 : Classical.choose (branch_form_goal 0 5 [524, 6152]) :=
  from_hybrid_multiple_tree 0 5 [524, 6152] tree6152 (by decide +kernel)

private def tree6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6176 : Classical.choose (branch_form_goal 0 5 [524, 6176]) :=
  from_hybrid_multiple_tree 0 5 [524, 6176] tree6176 (by decide +kernel)

private def tree6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    ]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify6656 : Classical.choose (branch_form_goal 0 5 [524, 6656]) :=
  from_hybrid_multiple_tree 0 5 [524, 6656] tree6656 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H4_R1_H2_R1.H3 := by
  apply (Classical.choose_spec (cover_form_goal 0 5 [524] [3074, 3080, 3104, 6146, 6152, 6176, 6656])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 3080])).mp certify3080 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 3104])).mp certify3104 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6146])).mp certify6146 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6152])).mp certify6152 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6176])).mp certify6176 ht
  · exact (Classical.choose_spec (branch_form_goal 0 5 [524, 6656])).mp certify6656 ht
