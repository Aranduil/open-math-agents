import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1092_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 53,
    reject 53,
    reject 77,
    shareMany (0x86772109a45624b38b94805693b65564b27a34273b12031571480, (packedPaletteRows 17 0x11c008d00460206a00d4206a015c480a091504258123b081d8100b00a460522129090c824)) [(0x37a1629848574053aa8670569b368b40657658a75712132012430, (packedPaletteRows 21 0x59003c403d022e208510248604421260909042a8125c0525a014c0895804a50252416908948222212d0908824)), (0x29bb8361914a804a573640566a8b34506875a68ba913221021430, (packedPaletteRows 22 0x1f04058087a104d02168047300b9402c809e24110c088283b402d840ec0875803aa01d480e94074843a301d090a824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb35403a656382791a9822064657a496862853071140521843b0, color 0x214873b265b7039838252b98a44a837ba357b56017541041320, exclude, color 0x763a424858609a497605716a789a07862879485312132012430, exclude, color 0x26a6943b39a3848b9a50618b6a405867a592bb5012132812430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237690a84a35b5a38149b867915764576786124b5602132012430, (packedPaletteRows 21 0x178403a0434a02e480f20208a04c422e180908498245340118416c0895804aa0254810a02a490524229204a842)) [(0x261960798754385a989345674a7511387b387264a402412012350, (packedPaletteRows 24 0xbc0135081a811740239204c8082281710238605c10ae0256d00b6105302058056b0065405a900d4056940b4905a422d1810848)), (0x9611227b434903658b586a078a2397a694b789165685435012430, (packedPaletteRows 20 0x9e0006101a8105110888414410a204f084a8283c092a0242c2016043ac0095004a0274903a42290916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x246787a99a10945845ab13198b83465b8a47665107225023410, exclude, exclude, exclude, exclude, color 0x37a2455840783aab4946b29ba497b3813ab5265101275021340, exclude, exclude, exclude, color 0x3a845372a68b03a7369871b79a2745b1972465640b116012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23648701513709136892a5879456869505786a24ba12432045130, (packedPaletteRows 22 0x1ea00740878903c421e2095050680a5b402d810ec02b58042a0254816a02b4a05a442d211690294604a142d0912842)) [(0x49a7627458933290bb6a6085a1b970657157b3645b32114014320, (packedPaletteRows 18 0x1310134209a0114c01e50051202884443022109504886042b00995004a4085014244090910842)), (0x2a8b594714933190a56b608517ba806577b9a3648a31224024310, (packedPaletteRows 19 0x36040b01058025a105ca02e480f20258904c442621131047821234021804ab0065402a809d090c842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x038b16944a39358676527305927b807b4b92665121486021430, exclude, exclude, exclude, exclude, color 0x89436175a7891315a608552698065725a93747a431224026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21359a0623474859785b9a8767942b5789487a930612013413520, (packedPaletteRows 22 0xb0417804aa800d0222804b280590154502a2415108a8825c211a0917014368043082d8100b00b5405a4801220a884)) [(0x2b970652347a584b9a3838078317a14a852a8b940616016412530, (packedPaletteRows 26 0x2f8005a002c4016022ea017420ba04550096480f20268a034481a204b0c038284c092a024ad00a6104b02156016920b4885a422d208e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a50734a2692bb926280772b4a14957397ab406516016413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3570880377592698192bb21a465964378a4836796a14052124350, (packedPaletteRows 19 0x1e082f0215402a9014448222115102b8281410860497014b8094b082d8056a8045015a4801220c884)) [(0x35786903468327a57921a28b465146a87b58a7310a14052124390, (packedPaletteRows 24 0x3c101e012f0053500ba014cc022481720298a04c4426211710268600c210a0856d00961002c02d500ca02b49002442d2096884)), (0x0543a2930157798a68718765465b376a99286a41a612042142350, (packedPaletteRows 22 0x302178045a104d008e500724039015c4106108f042b812440525a016c20b6015ac0155016a0294905a442d2046884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31a0659249694ba28a75607417a3487a5931404822015715320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a2982037693869a751b0ab49524a859b178a4395614721014320, (packedPaletteRows 15 0x1e082f0107804aa10550222180d08488240405158416c0285405a80ad2400904)) [(0x763b2097a3b72936a89256415ba958a3716835748a0211601b320, (packedPaletteRows 19 0x3e0813010d4204a045c8092210110498421412260288d00461022c011500892094842241252048884)), (0x2b77330648969827a58b0a6829b4a837614a976b5614521014320, (packedPaletteRows 14 0x2f80058803a800d008e2807120388104051d8116a8035012a48012092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4a2397589377b28b5132a89580457b1874b9556014321014320, exclude, exclude, exclude, color 0x37a608595433892874a1942aa74935813a69765202118014320, color 0x2096475b468353b68599586781064778b4196a3103223721450, color 0x41b6895a27a08a9240a2365980695b9184b5665323481013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79a0830874682415a54b19a6267595487632597bb4130231238a0, (packedPaletteRows 15 0x3e0826840d4026881443022084b01418092b08198116a4085015a4801220c908)) [(0x15634a21665087517a39b07a45a89905627983648932412042310, (packedPaletteRows 24 0xbc080e021e840b402a9801c902e2215104a8815c141e0493014b8095b4019840cc0876015ac02d4816a02b4a05a482d2116902)), (0x2a90880574673415657a16b93749a56989b3528aba12032132570, (packedPaletteRows 15 0x45401a8413202889044421e180f050180923022d8048a40b5012248012208902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65b8028946158b43a0567a895414682913b649a332012412350, exclude, exclude, color 0x29747028397a846830a56814921697a8631496553152a041320, exclude, exclude, color 0x5a7883404612475a9b60796ba96b45369518b90213023123470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36506207445786a4b81b59978b5589617b2971388912032132640, (packedPaletteRows 20 0x3e0056080f01078046a103500ae4055120b8212c0929a008c20a6042b00a9600ca0204885242292094902)) [(0x35408908745736b6a36b5a15ba2271658a2764518913024124730, (packedPaletteRows 17 0x7808ac014d4026601520298a04c4826221310898824c40ae048cc2026014280812214908))] [exclude, exclude, exclude, exclude, color 0x8066442871150a997a6354685a9470231a574b0125332734160, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2569349b46aab1667049a45610754873a4195b5013223723160, color 0x39680b5aab652b91082b982464158745a93868a213043143520, exclude, exclude, color 0x0aa9189345386731a950467a524687846752167213021425830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0831a39ba472b68369a47260b86a997068b4b9a85611432021430, (packedPaletteRows 12 0x49013c440e211308478281410a6028f01256101b0211500aa40)) [(0x0849a3a7a5b2940367547258b368a1894a04285a5611732021430, (packedPaletteRows 14 0x2f01075008a105d0226501320268905c422e090d02478095b080d810aa80)), (0x0827437aa5b235b769b41a60b768a9b06a74a9655613421021430, (packedPaletteRows 16 0x8e00450822804730079011c480e2113104984214120a085301496101302115006a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4836562a217b5192720b878b523a8b57b7a3556014134034120, exclude, color 0x013886bb467033a47653a29a5ba248607256b56417521021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12659983b37740298a540576a2458657838761544701321a61320, (packedPaletteRows 16 0xbc404d402e501312098884c422620570c0b8423c121a048cc2066045b00914810a02)) [(0x25193b9a19774018a863057686b5965783a762544702312862310, (packedPaletteRows 15 0x2d082e6013202b8a05c482e2211108b8813c122a0482c08a6011aa0114816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x264345979a83b8a310567b1a76a3b8367ba5457101224024310, exclude, exclude, color 0x054889034621975a745736496a43679aa238959122015716840, color 0x2645049387a13549758507646869488a9627479132012812350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x087b573a9471839a63a84ab02b7390b78a2684b75611224024310, (packedPaletteRows 10 0x2f401140899400c901a240708468122aa015480aa02)) [(0x087b593a6491860a73984a752a93957a0a2584395611224024310, (packedPaletteRows 10 0x2f4011408b9805ca006481720238425b081d804aa80)), (0x062b537a8431875993564a907b62905a6a746b255611324024310, (packedPaletteRows 10 0x2f4013420aa0144a0064809110388144212a0850a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x36417a8a6325828768b5745650b7a67596342ba011342021380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3596357a14028b849897a465706914a2748912a012352147350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082436ba1ab24587357470b8a56a7058b9b163a85614321021340, (packedPaletteRows 17 0x138026a804d00a6404d12068824c408a0905042a81254051e024ac20260413008d5012a40)) [(0x1a5693b7b72035298a29284275678a53994381755601441041320, (packedPaletteRows 15 0x5e202284154089a011cc01a500d20288905c302e108f024780a2b080d4816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1644836367732b587567a2b402483723751b4a9801521051360, exclude, color 0xba3746572912b5ab9972697a048376197436b65304521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a4b308985a901b44567351a96838496079345a85611225023410, (packedPaletteRows 16 0xbd0016020b0055500aa103d00a2500f20278811c211a0a0f04268095b022d8046a80)) [(0x0576b3b98a1468099ab57112657a986b0239765a7813223023410, (packedPaletteRows 14 0x13080b4201a04249012281510448605c14120857012460122a02d4808a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x346b3a54071b8589085127568407b6295874378611223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b06317876990a47830568a16b73b046758372648a42512452310, (packedPaletteRows 14 0x6a017420aa045d0096405510838424c1426091304296100b02258046a80)) [(0x1a36478392825b48790567b75283957688a691345601421041320, (packedPaletteRows 16 0xbc0455402a8415408798034a01a481710878814c300e1087024080a1b082d8054a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x46a5154693408736a758360972894b0a548297548911223021560 (packedPaletteRows 13 0x178046a10350226500310818824c212e049701438095b401d8414c08) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, color 0x62713b68a44a7a587384b9ba58520b477382a40016123523160, exclude, color 0x0475a347b9285a253784081b749a067228b75561313b5021340, color 0x59320586ab4673973b90178b786aa8b5624569b123041612530, exclude, exclude, color 0x3b546254087217a986905974b640961aa859486117332034170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84a73489b9815a517a056726519670598a2957849b31224024310, (packedPaletteRows 15 0x46080302118083a803ca02a404712038821c40ae180d084082834092a024cc08)) [(0x8b773489463a58135a05672a61992076869a87245b11324024310, (packedPaletteRows 19 0x4608030211808ba805d080a811740269011c40aa181308408283410a6049301446803b081d8112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x05276748a098193984626a8139a6704a3692765131824024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x672525864107458719b408a36190978463854a629b19332032510, (packedPaletteRows 10 0x1b04158087a043d00ae2203050a8245c052e0254c20)) [(0x36808057424615957619a7a29485796a476a5398ba13023423510, (packedPaletteRows 10 0x1a8111300889044412a0905042b6804308098116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xab6204570271697948a839ab469a8038a4697b7112332034610, color 0x3955664870914b8024587396907b687684139ab217132032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x192a248a33948b43b605766b892543678b6381547801021651320, (packedPaletteRows 9 0x134209a0154902a405710258125c049d810ec02)) [(0x0ba36743728a56a46979409528487052a1285a765611386021340, (packedPaletteRows 13 0x17c00ba805d08268117402494014900e405108428284c1211840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x670820a543712395953b5967a764bb4367a367a48a12012416350, (packedPaletteRows 9 0x178049a1014480a20490c0b8420c12260497014)) [(0x56088035437142a5a6923a9679a68924658b679427120134135a0, (packedPaletteRows 9 0x115007a045c80a2241110298420c122e0847012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84a724906381293a9a6806577ab356978b9a37645012014b14320, (packedPaletteRows 10 0x230811802298034a00a2405108b8810c108e0497012)) [(0x7b294a9084352836385205676891657b893857b4a012014714320, (packedPaletteRows 7 0x3e0812a00742058602c120e0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xb7620839a58137464590ab37b69892b64246b7815612031412830 (packedPaletteRows 8 0xbc805620026015280a8605421220493012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x7480a3291a53bab9b8054b9209453a83ab59165214821014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x094319b7632864796aa8702a7896b0839812a3765641a21021340 (packedPaletteRows 4 0x8a015ca00e180f024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x5432056979a987a32a37a08646821631897763458712045145320,
    color 0x7532073498a8a92346a86057298a696785397614a412015615320,
    color 0x75892036487934166a4904786453689715283a79a712052152340,
    color 0x687531484a984a96937a57a957227058612a36585601321021340,
    color 0x49a77350864628a56404975a214286751357681a9013023123640,
    color 0x483904329a7583879550677159aa375681678a946522114014320,
    color 0x427863506265a495a804795769189451a3a74185a013023123860,
    color 0x496435938827012a890576561893047687869234a712512064310,
    color 0x4984357a6a0873376908a5527169608a723a76946511224024310,
    color 0x942183a6802a95439a50676a27835076818a75348971421541320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 1168] treecertify1092_1168 (by decide +kernel)

private def treecertify1092_1282 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7350a8472964123b7a37658036b64a8681a944659012025154730, (packedPaletteRows 19 0x5e021f00954203a0444c02224030c028420c1225900ac20954052902d280692094604221090910824)) [(0x0a59b13532676438156b72308778469879516465ba12042142530, (packedPaletteRows 19 0x6802a9015420aa083d0226501320218844409259012c2086045ac02d5016a4034901a42252092848)), (0xb748003b6792163783a65a58342531952618b4659812074142630, (packedPaletteRows 21 0x17c00bc405e102f0417808aa083d02224041110a8482c212a0a150149640230825601292094823a21250912824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12480689a395a3429652085464b6a9350847459b23112a18360, exclude, exclude, exclude, exclude, exclude, color 0xa42370586917894363a80764529b76b798b62941130248213a0, exclude, exclude, exclude, exclude, exclude, color 0x23b55011357938769468b249468ba8945046587012132462530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138420457359b7a98a97689a169a6736845256475601231021430, (packedPaletteRows 22 0x2f081542079405c900228170c068425c142e0917042a8121404ad9010c2086045ac02d500ea40b50122482d210a842)) [(0x163a204848a98753bb94a7b91a3a8599b57257465601231021430, (packedPaletteRows 21 0x178206a4035081e820d4084940548082280f11078482421220a1104228091b20258408b00b5013a501d180e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1348a83756203b74ab8442685671a8369261756205a15012340, color 0x263960748a5843573a84a46209560867578a371152112032840, exclude, color 0x5390206475824351a78176a9684768a4a876471132051438250, exclude, exclude, exclude, exclude, color 0x38b20147a28693a5987a6809a6370a57675a256411438021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x74b18834b479a0391687096b383296790672a764561122b024130, (packedPaletteRows 23 0x1d022a4815140888444412a1815050a8242b2015820ac0855802aa015480aa0254a02a4415210a8c054482a1415090a842)) [(0x17349307b856078a39aba286155ab8685a026a4b6541231021430, (packedPaletteRows 21 0x178807a403d081e820f408498024a00a405312038845c302e1086c0895804aa0254812a0274603a141d090e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0xb612359445370839a863890269ab820b8a46586122415015430, exclude, exclude, exclude, color 0x524314a8986037157190958825699037b652467183624024310, exclude, exclude, exclude, color 0x096418a174b3a9068b3938b238b7b9a15274665741226021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2658903a3497728a58a910478696853ab1269465ba12034164230, (packedPaletteRows 15 0x16080e900130089010c241e090b024a80a2b201d840ec0875403a442d2096884)) [(0x31749048286387657ab3625940b5a79a059689575612312012340, (packedPaletteRows 20 0xbc040d02124817108a882542122090f024a80a34049d9016c20b5805aa011241691044845a412d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b37a90129a097373a12358943b58a579145668012442142730, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x687ba547734649128365238915a7108547456ab021612025430, exclude, exclude, color 0x082942a5897b073b949785656179173680b3265316512012340, exclude, exclude, color 0x695504839842736786b2418a37151b675946587012032154630, color 0x0b245ba2349a89b453a801598a215148678b979173023153420, color 0x3144976287b737a8b82a496b69a8a0869798b65012b12012340, exclude, exclude, color 0x27501674654899b438790a363892a9426146508312025157430, exclude, exclude, color 0x2b10635a6373804571a8b278a7457485b146595012632412630, color 0x382a7589765873246064a89a97466204874655b11253101a230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2145306838766a45a583705a2b465ba7468894769712312012350, (packedPaletteRows 15 0x5e012a840114008825c21220857024b6402308118216b00b5401a80ad2414884)) [(0x2576a90b3584a36776210b4a12465134697b47968913052124350, (packedPaletteRows 16 0x2c014cc01e2413110988454302a0850c80b60802c0295010a0284904244212096890)), (0x82465379a3577b065b8a06742546510b4689284bb911312082370, (packedPaletteRows 18 0x2b1015480398054a01a4047120a860542406109304258124c04918414c1035402a809d240c910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2394760354b15769b751643b4815974aa694b7a031226021930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08473647936582a9742a950a785104679827665131239024130, exclude, exclude, color 0x8923926476a0985a48365a097a1072683a86256715315012340, color 0x78a63478a43208553a9b674465b5017a62b7510011312526340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a34907a38466b5a82b47891ba6389467ab257465601231021430, (packedPaletteRows 16 0xbc043d040a4051120b88404410e181308488121404ad8410a8055013a481d2110884)) [(0x163890744856a537b2867ba13a75b94ba78257465601231021430, (packedPaletteRows 18 0x2f04094806a0444c022480520208824c212a0853024980a14048d9014c0895804aa0254056904)), (0x13872074a3486ba949ab8b91ba73894578a256475601231021430, (packedPaletteRows 13 0x17808a9403c901a2811110088234301a090501296102a809d2416884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3948148396bb9636a5b85a2b980ba4862564756101225021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab4768153a80532647309825a62056b834675b5112423078410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x095b634783923587a7651240696b79456477a4684911032a21530, (packedPaletteRows 16 0xd00452026841730089405c902e405512038841410aa0490c2026084302212816908)) [(0x5a2700892944735634768642b91b84a675091b87b933112612340, (packedPaletteRows 19 0x2f0017400b8105c042e00aa9015420aa083ca0022811090880a5b02216000a40a5014248292216908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x423a90566501812748659425b836ba806849a9a311432025130, color 0x068247bb79437958a347542809128b791938b56325115012340, exclude, color 0xa2410346853287489615ba67638956474b618b8015032725130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86a09a669423948542b128057b85b5964586909311032521430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x816ab34645397402598b075662978201978b38547512325081360, (packedPaletteRows 20 0xad002520068115300a9404c902a405314038902421260a13042b809330829810ea40a4a02248112108904)) [(0x67a149038493ba12b36a0856451b9524387a9b542712026564310, (packedPaletteRows 20 0x6c013d201e840f40889404c4826221310488602c210e084b024a8091b08298100b0085204280a12810908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x382950a59468b477a49076595aa45b68b68944b211021681320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a830b56b434b97a52780178657018399812b56413662021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a96773485a49a14859578402a69738076ab28565611225023140, (packedPaletteRows 23 0x5e00aa840d300694034902e404f12098481c2112091704218121c05260248c20b6085b020d600ea02b4901a440d2116904)) [(0x0a31449335b8a7958a78b5402748bba08136285a5611225023140, (packedPaletteRows 21 0x17804aa404d081e82154086901245012241710478483410a6048f01468095b040d8112b00b4904a44252112904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07a4982a478693487239a60b27674298928475611631a032410, color 0x06547368b92a9741b8950b928692746b3a8b656114823023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa756224346747b659b2a0347898195ab96519526560b113013240, (packedPaletteRows 20 0xae0056802b10158108c0456008e900f4207a044c48222117084082824122e028ac20360812a0214810a02)) [(0x79a3bb8245745a36836a024789a1b6769b5195b65602112012340, (packedPaletteRows 19 0x3f001f040f8028a104d020e5009240390124502e220105048244409299006c20a6084302115012a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1373246848ba5a5b40248797a8b6b9759b53656602112012340, exclude, color 0x39a894857b41379b45a78406ab5873951275656203a12012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59b72084815139673674243590a58807256b74586912413032710, (packedPaletteRows 13 0x134209a045c80aa091704288125c04a1900cc20a60852a0294814a02)) [(0x28a58a3931b104b836b77b402a469078a46b47686512312042310, (packedPaletteRows 16 0x9c404d2022840f4108a042cc016500b240590154481e121308478284b08258212a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x529603b374167b98237846246537459194b377a015052124360, exclude, color 0x284794a37885935a86a294745650367897a3516016112052340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b48672a731498b356b7480b714691a68ba3b765692312012340, (packedPaletteRows 17 0x58800c0245021a6009280a9011c480a121308418214c091e0295012a6402b08295010a02)) [(0x087432aa2963ab04784692761ba976973a0b179a5643112012340, (packedPaletteRows 10 0x2290114108a045c0495900ac2056042aa015480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x715934312b475b6735496a96516074584b6278a029312069310, exclude, color 0x123637974aa5354b8a5b9b29670b457279b2665401631021430, exclude, exclude, exclude, exclude, color 0x2865835a7991824457a86439a7a793643975106106021413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa2350386247874ba45098a15b8a9215486794b137b17023153420, (packedPaletteRows 17 0x15a006c4056012b004d480ba0434a016404111068603424220846c806608330219480ca02)) [(0x06997b832a628a74455380917a2951548678459aab13023153420, (packedPaletteRows 13 0xdc000d0025081a820d408b98014502e2217108b8820c21195008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x9457087486075b9627594536488a61403659828112332036170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08a4763239a1943b4972b48ab41a691b7a0a98765682312012340 (packedPaletteRows 16 0x8a103d0422810d30068903c441a209704818214c0515900ac2056082b0215500aa02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x6545a73184267b76103756478a454265a8a899b103123023170, color 0x38687991463a735049387297655a87164276565101224024130, color 0x98354627675b75951a843764a22478603a497a8102123034950, exclude, exclude, exclude, exclude, color 0x21439576a8b648a75ab948ab451835b0b9a3256306912012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x32558769b6460742a8b97690384182909b842154b423113013560 (packedPaletteRows 16 0xac1015081e820940859802ca02a240f090682454091e028f01256402b08298214c08) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x9357b0564735b61b804968287239284197465a0121036824130, exclude, exclude, exclude, exclude, exclude, color 0x24a608ab974b3387a0157468b64a7396b8b89491632210213a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x089ba3948737051a3667489332679954170247655611228024130, (packedPaletteRows 15 0x45082a6009280b90154502a2215108a882342426048d014b6404b082d8216c08)) [(0x048b67a835973a1968a294703a798950178247655611234024130, (packedPaletteRows 15 0x25202a8207408698044a00a404d110688434412a029501236405b082d8214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a83954b9179386a7843b6a0724a584071929a675611226024130, (packedPaletteRows 10 0x1a841312078845c30121217084880a24048d8210c08)) [(0x0491a486b719383a6b9b86a082395b70194284675631226024130, (packedPaletteRows 13 0x94804a0454c01e480f140a88454411e181309078244c0495840ac10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5b813b3778a04b9647a5124a7b408673a273b9a015225325810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0956781b9b813aa735397850238a71ab784427565641225024130, (packedPaletteRows 12 0xbc200601268413408694034900e1217050b8245c10860496c80)) [(0x3a8b07135928764a98175980296b380597a657b25641431021430, (packedPaletteRows 11 0x3d200a811728099203480a6084d012b6405b081d8210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x04a943693748a6874a780728a68907352175656153221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26a008639a4137489547749a254568735a656398ba12012512340 (packedPaletteRows 11 0x1d201a840f410a9205480a6240111078480c10a2048f012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x46b9a07385a023877584159a81a362791a09a4575631425021430 (packedPaletteRows 9 0x17a004c4035201a8417300b9405c902e4053042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b7609a3165a0964451794b56457b58376095b768a31221021340 (packedPaletteRows 7 0x16020b0047280386054142a0915042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, color 0x1543862909b4845209ba67b895870365953a8a6632112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26a740bb574318893503982a1587998a4673a8b55612512032410 (packedPaletteRows 12 0x6a08350212601528048904c411e1817090984204141e0841014) [reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x5870468873495312a9430397683a79624a9616456212025157430,
    color 0x9648736a143875a934a91980732a786487a527466501221021430,
    color 0x378560743897a615269308596265494875152397a914042128360,
    color 0x8643709a436395a79745a890289360a4867527466511221021430,
    color 0x97a57303a48847125460a9752685a428561584630912023163470,
    color 0x843973aa195867985417a039267854a9875527466501221021430,
    color 0x23700585647513a4675983463296886973a983216a14024129750,
    color 0x263489376189545a944257a0891a7716539a75686503a12012340,
    color 0x89058a4617193897a66a5930423a510495828a645631226024130,
    color 0x3472a2965a0864935848a07585749075a696a7125619312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1282 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 1282]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 1282] treecertify1092_1282 (by decide +kernel)

private def treecertify1092_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x25b138699a6b40ab8689a08546795340157ba549a511226421380, (packedPaletteRows 19 0x160216900141089801c4126120708448241c091d900ec2035801aa001480e94074903a30291088824)) [(0x23794638895310a97a647085467844501375a743ba11226025380, (packedPaletteRows 19 0x160206480b202a8903440a21815024964033082d6016a80b5205a502d2416904b4604a21210916824)), (0x6b5199878293235075a63085467b4306597436a9a412128018320, (packedPaletteRows 14 0x1b100d808ba405d082e820940249014c4412204ec2075803a302d0914824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76294453135880796364b7645284b875a85725a011326021340, exclude, color 0x462800855a733791ab813479597615a87656476213024124a30, exclude, color 0x2431638ab9655862ab847548ab509836953b464012124019320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8b4430625a77581a750574676aa24638539826b312021814370, exclude, exclude, color 0x26a037b93943021b7408645b87438ba77b9a6a6812126418320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b9370894a3173a49a52697b606458a591b563285611642021340, (packedPaletteRows 19 0x64012901542078a004411e181108478243c10a20493012a6404b009d600ea8075014250152416842)) [(0x267a83478a94013971986b18644569a2773a65825602551012340, (packedPaletteRows 24 0x2d005d042a480114038905c440e209709088425c141e0256c80b6101b00ad6016a80b5205a80ad2808920b48152302d0902842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x892050654a36b758a9644b769b6428757542871133021823560, exclude, exclude, exclude, exclude, color 0x63850172354426987945b931797a54b8b7854a4102123063520, exclude, color 0x5b279143526a0468473a5678ab4b7a7485a9ba9106129025160, color 0x2397658a304b86934a862791b7a396712693565405112012340, color 0x680a50725b8a136983943586b97879a6b234949122015612a80, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0259ab84348b8251a465a940177b957931673ab86713028123540, (packedPaletteRows 20 0xd001e202a820540299804c80ae2417110b8822c212a028ac8096082b008d405291064812230090904842)) [(0x1742940b3a8787591ab308254b65ab759935a8275621314024310, (packedPaletteRows 19 0x3d082680472808920544812205708408283412020294c8046015ac0255006a0204a052242d0a0e848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x367a04b49b6938287704821b56863918a95b656212554014320, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x24360879a673a8625640513943879a879875a74112024513620, exclude, exclude, exclude, color 0x43a9569786401839a8407565b47058279385486131226027310, color 0x0a6274153488978569283b0ba6509639b684565149213023410, exclude, exclude, exclude, exclude, color 0x19307a665899517a924703886a5746382a569a0421013423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0448675575138aa799650342977a48826a4973a133226026150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3125a890279347b8987570b243649a57b49b59480613012412530, (packedPaletteRows 16 0x3c1044c016500b240b90144412a108d048a81254051e0250c20b60852c029500a884)) [(0x4153a8079372a5265286672a49294789a43b69480613016413520, (packedPaletteRows 20 0x9a405d00a2600720288a02c482e205504858125c04959016c20b60802c02d501692004885a412d1210884)), (0x3b25a8902753475b9876709463a4915794b689b20613012412530, (packedPaletteRows 14 0x2f8007820ba103500a2600b20288a044442220890c0a8243c04a96014a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x9a83006847b2546624749585371a39877569385212014713620, exclude, color 0x246a938b79501a2635108568ab510897b13949b152326068320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x388a40697325b8a62b99382a4915b48ab97a406712013413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2174839683699507a685702a48504ba966b53829b514312024310, (packedPaletteRows 15 0x160806901542049011c481e221108468213c051e024ec2076015280a92214884)) [(0x812ab3059453769863b225687050976844a87629b614312014350, (packedPaletteRows 18 0x2340134801a0154c026501524049011c408a1204c8076105300ad6008a8075013a4129204e890)), (0x62b340258a574892b9a3a89760570695b13768529514312017340, (packedPaletteRows 21 0xdc006c103e012290054201a011ca02e241511048604421120a15014a8095b2021820ec02454012481d2214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x264a8a33752768945798097a4998a6138765256012315012340, exclude, exclude, color 0x81a746a93b5b6ab93206548545786932598a7b9014312024310, exclude, exclude, exclude, exclude, exclude, color 0x34a88044752075a56729a3819a784071a364565223115013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03661598a48583a72376b5064561a7358972a4517821442021360, (packedPaletteRows 22 0x30095480ba081d00a64057110a8480c21220911042b80a4c04ad9016c20b6014ac005500ea0234904a412d2056884)) [(0x05a36a97b4627b49137529b745692086587193566812341012340, (packedPaletteRows 21 0x178805a404500aa6007280890154502a2415110a8824440ae108f04888214c090a0248c80a6105300996012920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2437a014b838997253a8559aa837498495a2765107512023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x379b05961a4a5a75b947b4268a493624ba69556101225024310, exclude, exclude, exclude, exclude, color 0x2a69854386a0875364792546a70948968234a7b112351012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02384a8738a4953667591a9072b58948672416a85611732021430, (packedPaletteRows 17 0x1840bc0415082a241510448605c122d8414c10b6015ac0254816a02b4a05a482d2216902)) [(0x098a3b79438657398a7429506414b7a9831625875622115012340, (packedPaletteRows 18 0x2f20018404a404d00ae6009280692054809a2811120b8885c412e204d048a6105b042d8056a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6359724aa401539ba960756a97407872639a45b131226074310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4819a7437a036947ab80697658806b92681ba56213a32021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7536982334a104a8b4950765a894a09782b879349511225076310, (packedPaletteRows 19 0x36801f080f8085a405d0816805130069400c901a405112048821c212e0486c2066015a80912416902)) [(0x283761096953984294b70765ba7453768a8135645712021481320, (packedPaletteRows 19 0x5e021a9011420aa013c80aa20470c048425c122a0853024a8091b08016016a40b5015a502d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x253306148714873981b657a9853b476975824ab012026456310, exclude, color 0x2163059b473b26478057859787b956789a1549a412021861320, exclude, exclude, exclude, exclude, exclude, color 0x033587bb46429637a959064898073619683b556211542021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0849779343b240a8961368abb283ba8496ab84975611726023410, (packedPaletteRows 15 0x60403009542099403c480a084ac2056082b0095600aa0254902a4415208a902)) [(0x097897344a325ba4561560baba732a5b76b275935611426023410, (packedPaletteRows 21 0x11a000c024d20268413410898044a0224811202789014121a084ec2086084300a56016a0284904244212090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a7b39645a674741a954b602ab380b9a2b95356113225023140, color 0x04324933b6b807594986547679a9808219b53561182b5023140, color 0x08b78944792b694673980a27370b856523b8756113426023410, exclude, color 0x37b976aa26469a320978545684597a5263874ba011312042310, exclude, exclude, exclude, exclude, color 0x0394a81b454797594397b802788a09152835a56115223023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7856908124553068a634380579b4720765496b424b12113732680, (packedPaletteRows 12 0x7c10450826805512058242c10aa0487012a6405304095014a40)) [(0x645b907a495584618714137580729308769263749a13221023650, (packedPaletteRows 16 0x6d0036202a9011420b98054a02e4817202a86054240e108b048b6402b082d8210a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5128b7a346302572a54478619b68458a6754278013631021530, color 0x2b550649a3947516a94627aa761378543792878013012423560, exclude, color 0x8b9459715307b32676480259a60684575264927134312069310, exclude, exclude, exclude, exclude, exclude, color 0x0264a9436a387059756a57285a2978a07a26956113431021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x289977a4328a1495b87604a56715667983a152895604312012340, (packedPaletteRows 17 0x178202c085d08265007202b8901c40aa1801050a8245c09259016c10b6011aa02d480ea02)) [(0x8a33998249661745756a02478947aba951a7b2365605812012340, (packedPaletteRows 20 0x8c104602230045480aa080d008e600728068a04c40ae108105068243c092e0286c8036101304115012a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x12378b64938953b97b82780b543765ab8927656406112012340, exclude, exclude, exclude, color 0x17392a3a58287652904879aa8592a587a259356404113013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x329846b42b6079837a85b754156a197b898657125604512012340, (packedPaletteRows 15 0x1f000f40078203c021e00a2500d120688254212e0a1501498094b2025840ea40)) [(0x1793b8292850a731673b45b9a5bb3675224b67585601419042310, (packedPaletteRows 14 0x1a840f4102a0144c00e500720288a04448222084c8096104b00a14808a02)), (0x6a95783b1281a073943a086b456380a6723746857021412642310, (packedPaletteRows 16 0xbc405d2002821540259802ca0164811120b8424c09259016c2096013aa0294816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x236ab9089766a8b245084731b797481691389a765012023143a20, (packedPaletteRows 8 0xa94034501a090f02496402aa015480aa02)) [(0x028a58759a3926b7463450187351638576a38549b719024143620, (packedPaletteRows 11 0x6800a9009420a9804c901a2056c8046085b00a55016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x049557a2b438601b79a3b646477b95a0352972711a223035140, exclude, exclude, exclude, color 0x4a05a8268452139b9604b383ba98413a3764589112026356120, color 0x86594665a804a91a8a07812670a965237485697315223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x467352613879427a2902a568b8aa6854959483678b01312045310, (packedPaletteRows 16 0x1c40260413010d4205a014c901e241510428810c302a109304878120405258052a02)) [(0x326089652931578a47670a84456a481b979a4382b101312742360, (packedPaletteRows 14 0xf040b4808a104cc026240b09058420c1099900cc20b6085b00ad5012a02)), (0x3289a1b6973a5187954259a7b190574687ba83265606312024310, (packedPaletteRows 15 0x1e081302054204a0834a01e4051120488834302a090101448094320118048a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2965b368a5404786398410a539785a5016464a384b11223021690 (packedPaletteRows 15 0x1602269007420b98044a02e2817120b8885c412e2051084a8123b201d840ec10) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x02443b17b6b6a527a7a6052b84867391a357b65311542021340, exclude, exclude, color 0x7b5156619403785a6872970a48a990a256968b8322113032570, color 0x2856071a240362b76ba9874a4847b6818647a9b311a23031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08796a4a846305b5a919657a426743960235a7945611225024310 (packedPaletteRows 14 0x2f04114208a084500ae240d10238600c242a108f024b6403b08258206c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, color 0x08a73496307a836169548425978a50245896765511226024310, color 0x024a8235a2665739758a01b87804b631867545643611a014320, exclude, exclude, exclude, color 0x04b4693a3ab29a772b0695a797b41aa87216465113236024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6375156ab047934853b964587b582067a93a48272a12123076150, (packedPaletteRows 18 0x3080d8086c0125080e821340299010c482e2203102a8604421020a09024b80a5c04a18412c10)) [(0x4a759877403648159a3081596a5260987896432ab212123067450, (packedPaletteRows 11 0x26081300954803a082cc022404709028422b082d820ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x148ab29b59065134a66250ab7a407a6b9856b2a45631312042310, (packedPaletteRows 11 0x152026481120298a044409e091104288094320218404c10)) [(0x2379a48560a49389a6b42097615108a75739a2165654612012340, (packedPaletteRows 14 0xb10178103a105d041e405511078815c242e0a17014b8093b202d8416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4867a739b9a84567232a9879b18146953765405105013413620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x376005947a8184638b6424875a9abb682a35732ba912015315640 (packedPaletteRows 11 0x1e080b02078084a403d081a500d20208885c412e1083048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, color 0x8740354268906a33a979874615176950a391656254812012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4897b0523a801a74a863685b15679a6503a162575624312012340, (packedPaletteRows 14 0x1340179004c104500a6601328099201c80ae240d110b8825c409e108f024)) [(0x069318541b72983ab5a7ab508717a0984348ba795624512024310, (packedPaletteRows 9 0x178206a4035080e805330049401410ae048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x196730823b9792614506795485b542768b864753ab21013543210 (packedPaletteRows 6 0x26804d280b9015c409e0917012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, color 0x37047a94658135608697294aa6581421498758a123032524130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x249370a3b064ba18766458975a98917a0b768913ab13226023140 (packedPaletteRows 9 0x58082c0125082e804f30068481c21160917012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x783550a62592986a4798063917a41931458673548a12026173520,
    color 0x3a8752693544938aa897248a601659835712a3696504112012340,
    color 0x9a0763a24764287979685680315851a493859467a012023153420,
    color 0x3a9807a234654389761985a74568267a9a9723166012041512340,
    color 0x5290a78438a864956469401774a28175335976180a13026123540,
    color 0x087039a62585039a75542679456a37160269487a8711412642350,
    color 0x285439067428737691903846659a765818376a150a14023125740,
    color 0x49957381603a67a7892068548a962093774325895612514042310,
    color 0x39a84835a0736976a52049614259a0435546938a6511286024310,
    color 0xa338789542760176959024784a50496855278a966516312024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1288 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 1288] treecertify1092_1288 (by decide +kernel)

private def treecertify1092_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x28693146a5b770598b9585464a75b08364739b746710221421350, (packedPaletteRows 21 0x178202c04552022810740299405c482a1815090a8421c10ae0496c80661033020d5000a40a4845a41290912824)) [(0x8a6632ba3ab812049491354675268045287b859a9010321415360, (packedPaletteRows 24 0x8c803e022a840f40869405c809e210510258483c122e084cc8066102b021d600ea8075203a501d2416908b4823a30291092824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07235968b38714072691346a8529749b4b9588a510321415320, exclude, exclude, exclude, color 0x2679883b56235a281a37479a6b309786b97a3ab015125019320, exclude, exclude, exclude, exclude, color 0xa93658a19680493536b5546b289a03872a3688b410221421350, exclude, exclude, color 0x67904a32318297354954698a7480456746785a7110321568320, exclude, color 0x064738b23b892ab58a940a219b4a091b8a37556115325014320, exclude, color 0x019a2a78523ba67539820946856803a54a76856317461041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8711a034a59b347964b6767a29358b82197b26155602536012430, (packedPaletteRows 23 0x47002340118808c1016022300554804a103d02264041140b8821c302a108902498090b0229600aa8025015a48111808842)) [(0x16a380362497b79a8a95885395376456772849565602112012430, (packedPaletteRows 26 0x2f08038081c0135081e8047280b92004501220970c0b8285c122e0849024780923202d8414c08a6015ac02d5016a0234905a422d20488c0))] [exclude, color 0x0748b38492364178ba16a7018920486792a5856312637012430, exclude, exclude, exclude, exclude, color 0x1a592362b4a648b9640577a8b2496a84b3a5656032115013420, exclude, color 0x962b0a48b397b245a83692319aa651148635756105428013420, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8b93041557803b69562756b582a36b241a9869a120441621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0138992a3a6267b08256b57a74851a7504b718565614236014230, (packedPaletteRows 18 0x23400920298a04c4826211310498811c302e1217014a6401b022d8052a8075204a808920508c0)) [(0x01465927b36a47908256785aa984685703a728565613243013240, (packedPaletteRows 24 0xbc405d20068103402b9404c482a2113104988124302e121708446404b02298056b00b5205a80ad2816908a4815a141d0916842)), (0x3298a086a65715478465701a674925a49b2a51649413023123570, (packedPaletteRows 23 0x1e200f00574020980448092241710218245c10ae0252c8076044b00ad6016a80b5205a50212110902b46032242d0a16848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x4329503a89a18645648061a6935647a7945187621103282a530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x074a832a8b59b2b274290271a8907b368745165115384014320, exclude, exclude, exclude, exclude, color 0x46b79327a5382a06aa02b198b707b938a561765214364014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa15699307832358654768097b7849427596267540612031412530, (packedPaletteRows 25 0x15c00ad0056402b1015820ac0856022b0083420ba045c4226204908438244405220256c80b6105ac021501692034845a412d1210884)) [(0x31597608a23542568a69798b248395849b3b73a40612016413520, (packedPaletteRows 18 0x2a9003408ba0154a026404d10248603c242a108f05058123c052d900ac20b60402c01d5016908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78b950ba2984a9b587a6317b4a78a7b82465906112042142530, exclude, color 0x528890b6392952ab612864ab18b481593465706a13043143520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5249a137a87360847289876946506451a3958a21b010342125370, (packedPaletteRows 20 0x5d002e042a9013280692034502a180d042880a5b202d8408c02b5805aa02d404692064825a40ad1210884)) [(0x52430987735a0849a281ba1746517a8b56b753288910342125340, (packedPaletteRows 22 0x1b005542099803480a6241310898823440ae121705068213404919016c02658032a02d404c92064825a4099120c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x37807409a94983529a5b28a5385647a4217b986111032527430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x92702368674594b3748b457465087956539686a110312512340, color 0x0792284439bb708a5b7397291ab580741835b56815413013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x128b3426897465a23758759a67804569aa5493765609321014320, (packedPaletteRows 26 0x78017a001c100e008a8115402b98044a02e48152024884044122121108498243c052d9016c20a60443008d501692024845a412d2056884)) [(0x1b9834272864796a3715a56a79b04a78695a63875608321014320, (packedPaletteRows 21 0x17c001c0115202e8417402488404411220450c098094b2025840ac02b5801aa015405692024845a412d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0794178581389044ba93b851964b80234b9a865123552023410, color 0x78958491b23b7a1b309927a8607458b3a681745261321069320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x593473097a80856962b42657a9783b57014567288a11432021430, (packedPaletteRows 18 0x17040b8086a104d00925003202a8845c412a090d024b80a13082d6016a40b5015a502d2116902)) [(0x398b9a787a3647088a3620631569a047942765985611552021430, (packedPaletteRows 23 0x5e800f20078089a404d08128055300b9405c90124055104a8813c240a0a11024b6104302098048a40b4a05a481d2116902)), (0x6b38004934b49a35a82525a89ba86564712847b97a11032521430, (packedPaletteRows 17 0xdc006d0036081b020d802ba104d02225003202a89014142a048ec2036043a902d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24ba0389b239ab2475645669ab80659871396a548710321561320, (packedPaletteRows 16 0x4e0016021e84094081a0154a00e2403102b8424c142d8416c0285800290112410902)) [(0x3287a49ba7582014971856b652704586765b83941010321465320, (packedPaletteRows 23 0x1e800f04178082a404d081a804f300690124481221150c0a842441422091302466045b00a56014a40a5013a48252112904))] [exclude, exclude, exclude, exclude, color 0x68798a3b27104435b5624b870548673a1b6547b210321458320, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6b2439828a0ab53a436569854206571b95a84853104216b1320, exclude, exclude, color 0x819467b357b0995765662b87045687a36518470210321841320, exclude, color 0x59a01864873a9a4677662197374a89297ab4806810225425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07b941954a62a6b76a8270a31b9350b966a234595613412023410, (packedPaletteRows 18 0x23020f4087a014ca022120708488284405220250c2086044300a16010a0274904242212090902)) [(0x098871b9465240a9477286b316934576065234895613a12023410, (packedPaletteRows 19 0x560826901740889803480aa240708478285c121e0250c2086042b00a9600ea02b49052422d2094902)), (0x0879b1484b3260a897728bb91a73a97b06324b895613412023410, (packedPaletteRows 16 0xaa1045021a8053280992034409a024ac2056042b0095600aa0244902a4215208a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0b8837497b6707415458b2a4b89380329185756113225023140, color 0x397724848a8606957205aa69059786a82457956113413023410, exclude, color 0x316505795646ba18975a29b77a6890287196ab7013223823150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0927448157b389a42789ba8063a52890ab2ab2795613551021430, (packedPaletteRows 14 0x2f02034806a043cc00e4815202489034421220870c018485c141a0916a80)) [(0x062148745a378b4937892a80b315aa9074194a275613558021430, (packedPaletteRows 17 0x178086a4035081a810d40219404c80ae2115104782454090a0293012b6401308098116a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x08224915a397b3748ba8073b52a8042997b8256413551021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b638a246949765b7530278958ba7895a8259365604112012340, (packedPaletteRows 17 0x38081c011d202681154028980249022240105048245c092a0254c8076105b008d5010a02)) [(0x1877263a39440851b5a906572a41992683859a645942315082310, (packedPaletteRows 21 0x3c00bc10450822810d30079403c80ae240d108a86054242a1097024080a3b201d840ec0876015aa02d4804a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb8a536317859298ba60477618a0658a26738529172312056310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0549ba0273573a96368565914658961b7127634bba12042142350, (packedPaletteRows 16 0xc0846011e481320278a0544822209510288423c120e049101486103aa00d4810a02)) [(0x524309483b919276b875724aa8b4a8526679b3580610317524310, (packedPaletteRows 16 0xbc102e040a810540289403480a6241310468810c301e1217024b6402300814816a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x834b265a936ab6589a0874655a81b91278345b9012042142360, exclude, exclude, color 0x5a837ba8963018b76491626464a7b8b2879a506110225425310, color 0x469a50363529429b60876b9a8ba54262ab415a0113013528490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x724906a537486549450867a5871128a653a68521b913023123470, (packedPaletteRows 15 0x3e800a810d30099013442221803084a82424092d9016c0846015aa0194816a02)) [(0x6249b8038545274946091b7582117ba58b3789a5a013023173420, (packedPaletteRows 15 0x36801b100d8406c0836021b008d8022a405d0096480b14048125302118056a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x746b844105a786890b112756a867452358b4aba513223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28135749b47a6218ba07a1b47284a867b63a8b745606321014320, (packedPaletteRows 16 0x2e004e202290073003940549026181309098425412020292c2096040b0095500aa02)) [(0x2ba83673849152917a4967a728605476874863a15605321014320, (packedPaletteRows 13 0x17c00ba404d082e811740289204c48260481014a6400b082d5008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42759772a4a65894b5892b3587014876a62476b101332031450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a450271684406522b59895b75b68984ba7b98a26a11332031450, (packedPaletteRows 11 0x1e022a90054207a0404412e204308478242410999008c20)) [(0x6385036b274207464ab719588b69374596094856a712132019430, (packedPaletteRows 11 0x1d20268057280b8605c242e1085042780a432015840ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x62a1363974746756854a99b45a829547a975340010123523160, exclude, color 0x429216743a652536aa05bb7a94657894946737b011023531620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189b906654a053235a74984a689374890a839b655622115014320, (packedPaletteRows 14 0x701038028a105500ae5007104684834211e0a1504278095b202d8414c08)) [(0x063b3784a522067286a59818a978943a69176a535642115013420, (packedPaletteRows 18 0x302018044a403502268047300b9404c808e2111084a828141226084f024b6405b080d8116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a456578b10645467a07a82b6197a06b49254b76b913223023510 (packedPaletteRows 12 0x3c0145202a811340299014c409e108305098094308118110c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x2a36b41468589ba3597582496a98549b6452840011023523610, exclude, exclude, color 0x2750879810642b26548345697695808394572a9411332035710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b9a018297418531566ba09547b8056944a8b2955631382042310 (packedPaletteRows 14 0x1f0805810ba405d081e480920298843c301a0a0f04268093b201d840ec02) [exclude, color 0x0a32792b4b796857a9240b6867059b138975656145312012340, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, color 0x27a838a66b2174a67045356b387561383754691102014345720, color 0x53342b8781a34a9b808a74659a731b72a8591b7102042912340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x45b0a586ab209a2476891287239b89867a4374568b10331431520 (packedPaletteRows 15 0x260813010b4805a1015021a5017240b9013c482a211510268600c24261093014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6834905a278137465b470849465b7a586256a3877a12012b12340 (packedPaletteRows 16 0x6d004e401b04154805a104cc00e501312098844c412620550c0a8485c21060857014) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6a58b90238a729654507419a78415476834517868013023413520 (packedPaletteRows 14 0x1b40179006c4036020a9013408aa015cc01e4817140b8905c422e2097102) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6b597083615a34237b0872974a8a4951382914754a16042329160 (packedPaletteRows 12 0x6c2036081b0105420ba044500966003140788254212a0495014) [reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x893764028a5759235a38a0469275843a675563470611021471320,
    color 0x35679458274503817a830657a9176036823681944812412062370,
    color 0x2a93820568a65193397a0827654476985a4973867011042542310,
    color 0x985634a21a4428797a35568942a6308471569834a701521061320,
    color 0x9aa08362837728566437944582906745864759a15910123413620,
    color 0x25736a84915908a839026784a75903a75379a5285614612024310,
    color 0x2704708566574346a93a798365a926435a9453865811021321470,
    color 0x79358241943608a26560579846107463886379245a12512079310,
    color 0x7802a3a28109679354596aa71858679a021a69876543412012430,
    color 0x98403a76203765345a7231853792a598069742855619461012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1296 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 1296] treecertify1092_1296 (by decide +kernel)

private def treecertify1092_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6491778493b820396a408645827545a02b736528b513126017340, (packedPaletteRows 17 0xd82099403c40a6120b08458125b20098116b0075405a902d281690884821a212d0916824)) [(0x368b710929167b42584075465ab799543b849a68a613021581320, (packedPaletteRows 21 0x7a002c401e100a900d4084a015cc02e501720278603c10a60493014260402c01d5004940a4845a3029090a824)), (0x2b36998b169aa04757a085465ba68340857857ab4511221029360, (packedPaletteRows 19 0x3e080b0117480ba084480a6221310838824c40861807084a8281c090d900ec0885803a50112088824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x714534078529918aa80654765a32971897a236a213024814350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x645740a1278853ba08647a72893b96855937a89213021651320, exclude, color 0x263a706a947793b54b560341b6084217975a256112539014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18796b3a5a3202b5945396872ba98a7b679b586a6402113013520, (packedPaletteRows 16 0x8e000e0207004b480790104502e220b08448121c049d900ec0865401a40a91810848)) [(0x234479087853019765618a9b8a96565a4a965347b531221023480, (packedPaletteRows 26 0xb01058027a401d022a804930049405480a620830907842041422091504218092320298116c02b5805aa02d4056908b4810a30290902842))] [exclude, exclude, exclude, exclude, exclude, color 0x7185608a5b36423424689b9678456782793b59b102312045310, exclude, color 0x4037a9b38542069a8a31516257b8a552ba48965101423823410, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2866a079893b76543b4a8913a5a8b67348ba945101224023610, color 0x693a4062a6b3b954570478689a4278948b2a341122113038560, exclude, color 0x346580785167245b64a8620a78084729a1467b711233203a450, exclude, exclude, exclude, color 0x903546884ab206ba38915612572a955b9a386a8101423623410, exclude, exclude, exclude, exclude, color 0x1a72a30b65a075825478b29b568b76389b6a545602113813a20, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a6903896b720b4a5329b85b54a97650ab659744742113013620, (packedPaletteRows 24 0x8e000e020700474108a0445008a4815202788214300e121308428243c050e0254c10560442c015210690264601224210910842)) [(0x146736a587ba0b8465308752b573a903aa2348562842112013470, (packedPaletteRows 27 0xe02070049480aa0134c01e480d10868824421260292c8096082b02258052b0095404a9025405294094884a4225204e8c094484a14250912842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x371ab0284765574b8289b3696b785687a863460145013413520, exclude, color 0x17a2b40a3548658b5853a97852ab2783b47a262042113013450, exclude, exclude, exclude, color 0x2018507574938061764958ba97454830b83979a163221624350, exclude, exclude, color 0x6392034a4787159658a12974a3475615276848a021031624530, color 0x34924866528753a90b476167b9b74a81a79237a023113018260, exclude, exclude, color 0x297650936348a5b08ab426a5894673892b316ab114052326150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x573ba802429824ab683925a7a71b51475ab9a7380614013513420, (packedPaletteRows 15 0x5e8017040f4809901445022211110498811c240a090d024364002c0012216908)) [(0x8473a908b369ab242572865959b78145783697ba061a016513420, (packedPaletteRows 18 0x23100940239801c80a620950c0b8485c211e0a0b048364013042d8100b00a5400244112084890))] [color 0x0968a376b85295348154097793865476a52986421203171b230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24880a353a7a92b949784372b8b5718373b8a06115024143520, exclude, exclude, color 0x08ba29637298ba8139a609217a740a1b637b856414623013420, color 0x462a8908bab267510365823ab5573489b865a06314021513420, exclude, exclude, color 0x5879b70832562a42a4072a8287145783a534b06316016413520, color 0x48793702b969827150935a2b868354675736806614021513420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x65208a793576238a8b904617465791ba81387b92ba13052126350, (packedPaletteRows 18 0x1b008d8029a0804c02a2209108a8814c240e108f024460822c0115008a0204882241112048884)) [(0x7293a10784a958469b02867a4656893a1a37682bb613042127340, (packedPaletteRows 16 0x7c0225020e480310258602c1416084d02446402b04158040b0055402a8095120a884)), (0x324b507a8a7668b9599058124657b138a1283947a813042147350, (packedPaletteRows 16 0x2a404d04026017280b90134501a0a0d042980a53201d600aa8064883241092056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2399b8576826a495310495b456a1488461b53a5011263038290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a092b89386834576602a494653467812b968a8113052412350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13a9743b827a78945624aba4b82086947b9847a36b02113013920, (packedPaletteRows 19 0x2e080701038023a40044122120f048b8212c0915900ac0856012ac009500aa0254842a4115204a884)) [(0x2a7385077364962b61b48a8429749b8571b8a4360653021514320, (packedPaletteRows 19 0x57000b1017410aa040d00a6480b10858814c3022090304268120c049d8040b00a5015242292086884)), (0x524a302839ab895616b8944a7b297485a78b4a356013021514320, (packedPaletteRows 20 0x5c402e020a9001300a9203c8082220f102384244121e0853024b80a3c04a59016c02b5405a421d208e884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12458238b7ab23649517568a607458a387456ba071321068320, exclude, exclude, color 0x84950167ba74664b6593687953948772548319a102132035460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9347240565383197b82783a0a598607561a786545611294024130, (packedPaletteRows 20 0xbc104e009a900740869405442221815048b8121404ad8216c08a6015ac02d4804a02b4a05a442d2114902)) [(0x348a4790659126b32705b4a98b6375647b6915429a11032725130, (packedPaletteRows 15 0x1f000302094804a0454c02a481520288843c409a121104886084300816012908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb47734965a160a3593096782ab796592ab174a5013224624130, exclude, color 0x627403534998146a2985774583574615986248a011032625130, color 0x4260928793a58678340b7b83145746958641210315012762530, exclude, exclude, exclude, exclude, color 0x6aab9307698531ab7028a39381b75647957b610215012726530, exclude, color 0x46039843b57b618695043875b456471247598a0213012825630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59b78379a5614502830856624894028972973684b611321047350, (packedPaletteRows 20 0x5c102e022690134106a0415009e50150c0a8420c10920484c08a60152c0114814a02a4a03a42292094902)) [(0x29338a51b47149058a0576571b870365869758344616224027310, (packedPaletteRows 21 0x58082c014d20268213408a9801ca01a4055140a88854422a2095102b8605c212d8056a40b50122502d2112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a3478385a903b5495a928413ab4902749a5856611225024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x320a90ab6b58674518357bb78927284605ba83969611523723a10, (packedPaletteRows 17 0x98206a401500826015280a92004501e0488c1046042300916008a0244882242292088902)) [(0x32a800ba9676b945193684b6945528467a7463257411023523a10, (packedPaletteRows 14 0x2340054089940449022404111058822c212a0850c0876015a4421208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x308a4067184b86581459797a462674a0b92a6ba122331731280, exclude, color 0x0a213864755807a2b973a5b9b9a680843792697311442023810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b847a145b2a5a2783b93a6735ba70682534a56114662023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2695708751b80962b4167594938454b7850342a8a812331031260, (packedPaletteRows 12 0x2c0235201a810b20298843c3012108ac80a608530229500ea40)) [(0x458a207976b30452ba73965885a472684706b8941b12113036250, (packedPaletteRows 14 0x1380138804c103d042a6013280a9203480a61087042b8123c049d9006c10)), (0x3a7700862959625a4554b673ba5412b7169839ba1912013637250, (packedPaletteRows 13 0x78208a013c80a62801110b8844c122208490248809432011820ec08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5281477348309659647a5988a5422a4667543a9013123027180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9877b2a345842576a80348791594b6975b1329865606113013240, (packedPaletteRows 15 0x4e80270411408ba0124901e4057102082854092e0254c80a6083b021d8048a80)) [(0x6295a94a3b607b654572a589b167437641b47a368403112012350, (packedPaletteRows 15 0x15201e820540299804c422620550c0a8420414259010c0886011aa0214810a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4a63571326514987989708756ab56492483756a208312042310, color 0x4655262137348b98a436078156a54936982a59b108213045210, exclude, exclude, color 0xb9a547760168336a371b4241a95ab672b435969105223027510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02476593a85b38796582507146519867b9873246a713042142350, (packedPaletteRows 17 0x1a00bc201520268057240b8a05c30061097048b8210c09260254c80b60152a0194816a02)) [(0x0249b56728513879a5875016465368a19687324aba13042142350, (packedPaletteRows 11 0x6800a821330079404c808e108304296015aa02d4816a02))] [exclude, exclude, exclude, exclude, color 0x485708631990257a827537981a68903276418b9613413026450, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x238603735817b69a69b624659a51b88529b315b019052128360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b3908184720465527385693857b409756482a6613112027430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb623556238796421481a688a49b098564a4b8359710132104a320, (packedPaletteRows 15 0x5e802f1017820bc0235021a8053240a9012c422a20530c0180913021d804ea80)) [(0x34b742097235ab981609a1b2a8789a45ba1794386053021514320, (packedPaletteRows 14 0xf00894104a043cc02a4045140b8842c3016090b04288125b20058054a40))] [color 0x9425a9136735a48b875a26a7b90764582a76486103162027130, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x28453765036829a4b79b179467a9b87894ba2a9102132047630, exclude, exclude, exclude, exclude, color 0x24739a754168a8aa52936745056897596872368102342037140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19b78a33789261435960248a7490674586254987b452312067310, (packedPaletteRows 13 0x3c001c0406012a6015110888454412a204b090b6405b04298116c02)) [(0x154783bba299688367a0142974b067458ab638194521321067320, (packedPaletteRows 14 0x3008b4805a082d0216804f28079015440ae1217084a8214b02118054a80))] [color 0x36552719a476ba2462a759746a041678b74298a10b332034150, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x245a349465a56670a39a975401874583a79547b101223923160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96a54267b9410785a58750243685904918a27a69b811332032150, (packedPaletteRows 12 0x9c101e021a900d4102a01244212205109078424404a99014c08)) [(0x47958363b84107456a956078a24590896b42b763b711223023150, (packedPaletteRows 12 0x4c101d201e811130088844440861813090a8244c04a5900ac10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x25480971b58694637956ba93479a3850b675865131226023140, color 0x038426579650a67145a688a651537180a483779211234034260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5906a4b83b91054a08732626157b16a7937649857922413513420, (packedPaletteRows 17 0xb8205c024520268107402a98034a02a2815110a8845440a21083042b81204050d9010c10)) [(0x019837a985b29645ba30286284a51846773a9514ab42013713520, (packedPaletteRows 15 0x36022e820340889015c441a211309098425c141e0857014b809330425810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42767603689254a50394511a48798a76252349a8b011073523610, (packedPaletteRows 12 0x4c1026010a810d24069013c40a2181308498125b0429810ec02)) [(0x29658373b106477a49106867819059ab7b874653ab15223023510, (packedPaletteRows 15 0x26040b01058023a402504268051300b90144412e2049090b82124052e0248c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a818793667b012a40b38a9567301a487b2475865641552024130 (packedPaletteRows 14 0xf04178027a404d022a804320268a044422e205304896405b04218104c02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x237034814069a618a579a518a7895089a465356154223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7b4306864a229a7b5b804576987411298a3ab3493a12016918270 (packedPaletteRows 10 0x1f400b8206a4045042e8101300a8811410960491012) [exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7b2803932571645945609482a78518467891b6739a42013613520 (packedPaletteRows 8 0x7c101d202e8211402098054421a1203048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2a9a507386417382b189756982a43695b751849a0643021514320 (packedPaletteRows 7 0x5e082a900f40258840c141a0911014) [reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x34897469a10258a8065847b57196207592a659435712314036210 (packedPaletteRows 11 0x1e800f0407808ba043cc0224057108788134212e0915024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x648a260932542987790857165789135186976534a013024145320,
    color 0x366270889a558946450389272716a5764a4573169a12013413520,
    color 0x4795840369828a616a092157654539a78a2837567013042129340,
    color 0xa90240926378167a546a929a764158467781a5946732013413820,
    color 0x54894076a9535a87086931937622618577286594a713024124530,
    color 0x813074815476136228a0955a697436857a7245860693012524310,
    color 0x634005856527343874a931a72699a175626957a88914023126540,
    color 0x485a0a35497361622098657419836785485a94270913012624310,
    color 0x1937992a465a485428306976852418567a3486158a02013513420,
    color 0x9862053272a376a609a541749a5374856456a9878013021514320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 1312] treecertify1092_1312 (by decide +kernel)

private def treecertify1092_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3691847a2942320965b7874068a5894057385a375621156013240, (packedPaletteRows 20 0x3e001e021a840d40249802448261213084a8241410a9a016c80b6043ac0115016a40b4a03a42291816848)) [(0x06227483534ba19b2789a7a056a5794962bb197a5613543013240, (packedPaletteRows 22 0x308158084a8035201a840d4086a010c900a405710298420c1406090f01486802320216014a80b52042502121128c0)), (0x058792710153693567465a498bb473a3a9669a848621031241570, (packedPaletteRows 16 0xbc0455042e810b40228a014440a2105102a8484c122da014c8086045ac02d5014848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a682301543b8749765b860495760b572869565113243023140, exclude, color 0x210a483576839704a4568a75b597a64634695650312219214a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0357682aa8a3891b91570468967b1b989ab527b221035135260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3968804a57abb5799573065481592318674276a7b21024124350, (packedPaletteRows 18 0x1b4015820ac0245400e9007402694034902e281112088844440ae0a1704298122340016006884)) [(0x273689783391710a8b64106547a945406384a9638051221529370, (packedPaletteRows 19 0x5e081e84014107a04349012405712098884c4116108904258125b402d9016b00a5403a482d2092884)), (0x538b77a40135896374678065488962416376239ba021025125380, (packedPaletteRows 16 0xbd005cc02e501324078843c40861813050a6805b202d8414b0095405248292092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x862243045a73918949517582b7869b5849b2556031731012430, exclude, exclude, exclude, exclude, color 0x0239b39a4a48a589479550758b74158687a64b8112032172430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb691405327b88354657a928750385699ab642987a621137012430, (packedPaletteRows 12 0xbd0006402f08178087a40350812804110458124c051d8414a40)) [(0x536947b90ba612a47874307546a926b21684b3a96a31025125370, (packedPaletteRows 17 0xbc008c1045081e601328088903c4206181709018244340218100b00852042502d2410908)), (0x024a338729a46980717647398bb58634a80897545621551012430, (packedPaletteRows 20 0xad005e020684054102a041500a6500d240a9011c482e210d0c0682834109e0296d00b6105ac0254816920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0462765199535b3a43818470b3978780463874b93912251027650, (packedPaletteRows 19 0x56082f01154204a0434c022404d140a8903440a612130845824540929a016c20a60452c0152114904)) [(0x026488537b8915a3416a706373b265793b895b486921421017520, (packedPaletteRows 14 0x300954109a0124a0222411108a8482c2126084b024a80a530829810a920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42387106b94354a597a3b681ab398a4678a5656012712023410, exclude, exclude, exclude, color 0x0263754a875540a3b765847b486a86407a63b49112312026350, exclude, color 0x0865853695aa3034211366379b2748a01a785b9712991027560, exclude, exclude, exclude, color 0x01688523356454376ba4023861b7081347a93a9721a24018720, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a2850b460a79b5678245a52846495a0467a887121331031620, color 0x0867505a379424968794a934a54689a2a642339121051271650, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a965329735818402ba1407546548a9465894a858671321017320, (packedPaletteRows 17 0x178202c0455202e841541039803ca01a404712038815c09020292c8096105b020d5016a40)) [(0x6731598a892324835a84706547b2a4947383596a5701126016320, (packedPaletteRows 18 0x1b1015820bc044d401e810f40228a04c4826221710808285c122a0492c80b61053022d5008a40)), (0x27885143963b37ab554b805746ab1544138ba7986a01226021350, (packedPaletteRows 18 0x2710078402c043d201e840f408198044a02a21130c098484c21020a0704236404b08218112a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6489197971a4388a740564772a59356823486a5501221021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x478263459b1710895893605846b976508b756973a712214024310, (packedPaletteRows 11 0x3d082e810730038824c241a1097048a6401b080d5014a40)) [(0x387b45469a3526a0ba82705847769409756197a56512112024380, (packedPaletteRows 15 0x1e802710078403c101e012290154208a045cc026501720298485409299016c20)), (0x593846431689286053a2505847ba940b3767b5a3ab12112024380, (packedPaletteRows 12 0x9e002e011aa0134209a083d009e404d12068815c1219900ea80))] [exclude, exclude, exclude, exclude, color 0x0842337a97151870656a99685a5995387698365412216024310, exclude, color 0x01429935589a68a1b3a68b460a8b4703896b865312216024310, exclude, exclude, exclude, exclude, color 0x0b25636843782aa9747805b8a727586a45a7665113413023410, exclude, exclude, color 0x3185b53452a2a94b896ba966457091589b168a6012342081340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x719543a6258760893b4068458357a48065797254a621231017230, (packedPaletteRows 11 0x1d40068413202488234121a085702496401b02295016a40)) [(0x789a86202a7993148b5067455ba9745316813b8a3012032452170, (packedPaletteRows 15 0x3e801300914208a040d009a600d14068843440a60a1304248125b0219500ca40)), (0x093a52678b267683a45140753a78b57b46868ba1b812032152630, (packedPaletteRows 15 0x4f000340135009a404d082682134089a010c241e084301436405302255008a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7348aa80b9528137920598653ab95647b195a60112032725130, exclude, color 0x23b7a5966a94b045617baa864905b469945a689113223023510, exclude, exclude, exclude, color 0x4873a1813b920574b9456785b95298a79a738a9051321021340, exclude, exclude, color 0x376b894683590ba805648254374051975b97494112238025130, color 0xba9a63054218533106874462799216a55b69a70143023526140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327a61305918b768b960654875a89984b5768b954021021571320, (packedPaletteRows 16 0x3d001e200f04078042a4015022a6015280a9205480ae0a17048980a2308118112a80)) [(0x2a078146971350886ba065474587b340658b3a846931221521370, (packedPaletteRows 16 0xae001602269015410aa044ca02e405710258604c2426108b04238123b202d8416a80)), (0xb397a1a0a61b4698463056476829b2345989b57a5051021421360, (packedPaletteRows 16 0x7d005e080b00874808a101d009e5013202889054242a108904848213b201d8404c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07492b37a8244ab67853a678b15878a054b1ba465632112012430, (packedPaletteRows 11 0x35081e805330099404c808e120d02496804b2025840ac08)) [(0x297b364878ba1a9a951065476a874540638836b5453122102b370, (packedPaletteRows 16 0x2c044d402a84134109a044d009e50030c0584204141a0911042a8125b201d8414c08)), (0x475a874952372061893065486a2b43b6847984a5b631125017320, (packedPaletteRows 10 0x1e810f402898054a00a281110898210405158414c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x638256459a70737b199506884736a08167465b7112235024130, color 0x7824048b56323a183a05647a4b2837683a57b69561021715320, exclude, color 0x012a54b387660474a36ba29378476a80b84a756831551012430, color 0x062343b87b4409b72981b98176796340a479256113862023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x865473937a166a5809647927a53405782a35475101221429360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x047b2596a156809742895b8263b14187b50385478921339031720, (packedPaletteRows 13 0x94804a0835022e481720228842c302a121508458245340298414c08)) [(0x0376752b49a69351468980ab53ba7289654ba7688921031512630, (packedPaletteRows 11 0x56100e9003420a9203c481e220f10448601405118416c08)), (0x0368254b786713ab418a705493a6518ab725b6784921034512830, (packedPaletteRows 11 0x5e080aa0074809a0414420a204d0c068284c12198414c08))] [exclude, exclude, exclude, exclude, color 0x0b77a5685a3691b45798045239ba827a83a9769121036132750, color 0x04157b3a3663926982b705aa396b2a894656495142017217430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07566171974a842556049a38959847a23a98649221331031750, exclude, exclude, color 0x03754a816439541889065632982865949682749721031512730, color 0xb43609a764372b51870783128b39875ab6645a9152041216530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a71296b3734902b54a067458a25770493845b6a5831126016320, (packedPaletteRows 16 0x6c404e08270115480ba105504228109202b890444222090704278125b201d8404c08)) [(0x298732653a5094843b90654717582b90758a48738461124016320, (packedPaletteRows 14 0xb10178049a404d0426811340259201c412a204d08458215c0521840ec08)), (0x27051aa51838046b79505647648754607389378a8931221421350, (packedPaletteRows 16 0xac405e080b01174206a0454a026405712098811c302a1215084982124092d9016c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a57983825793419ba3bab3925807b524725a5604118a012430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x31476a529203b897b38796897449836b83b9656021741041320, exclude, color 0x9463b6a29345751305748b296117934653647ab201025716320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a8783b4067a574a07845ab5483405869845b65131221021370, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8676109a371b248399b3708546a6bb348574798a5921021421360, (packedPaletteRows 9 0x118206a4035080e500f240b8821410a60497014)) [(0x3a164b70851757839685908546b8424163793b627021025421380, (packedPaletteRows 12 0x3d001e202aa0154806a10550426805320248902440ae090b042)), (0x4387032b285a6517319a4b897095870ab81a748b5612432012430, (packedPaletteRows 9 0x9880ba0834901a280d0c0682834121a084f024))] [exclude, exclude, exclude, exclude, exclude, color 0xb84736914737320528640378a5a80572a5b8665121456021430, color 0x480631a5b57279437a98605678a5286751a96b8132031261430, exclude, exclude, exclude, color 0x3a8704a4a912193895870195757956a85738668124024524310, color 0x3518573a49720b9196284b74656748197b91889012352024350, exclude, exclude, exclude, exclude, exclude, color 0x8790117984378aa4b708645b592a4397534929b321021a21380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0194829a485265703b738b9a79a38275a80a78495631451012430, (packedPaletteRows 8 0x692034501a180d05068243410ae0485014)) [(0xa360b67185a7548234504867781a6139b6526a399721034541280, (packedPaletteRows 16 0xbc8056102b00975008a401d022e6005202b8a05c48022217108b8810c2116090b042)), (0x271a0893a45795b23674a59089ba7306857b854a5631124014320, (packedPaletteRows 9 0x58802c0425041e8053240b8815421220913042))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a79b2438538b1465605853675189b7458a9b9142032172430, exclude, exclude, color 0x81b0b3635895942a4a075466a98342b826a4ba6921031518230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0527657086164a5b3183b2a894a3ba8b36476a434921051312650, (packedPaletteRows 9 0x17820ac022d0222500520298844c121e0855024)) [(0x06a8750bb31673454a148a5b83795278a609364a3912991428650, (packedPaletteRows 12 0xd0006101aa00b42078903c441e205708418280c108a0489014)), (0x03b775425646108947626a936318b1837b08b597a921984012760, (packedPaletteRows 12 0xbd001d080e8057300b940243016120b08448282410860485014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04876191b75609a36768b54b49528750975a859221b21081760, exclude, exclude, exclude, color 0x0b8651a1479b94587908a63748589a7ba8b7449221621061520, exclude, color 0x548205bba685843998a4313b6a3716506a941a9012912632580, exclude, exclude, exclude, exclude, color 0x07a5648356721449a7073927b88b9625156a9a8214014925670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6875105b1a3ab76974807645a4259b249a8258944031021621370, (packedPaletteRows 15 0x36081b010d8048a404d0822810f280392054422e20870c058421410ae0497014)) [(0xb3a81086195243b756b0854697b8a236597426a96091021521380, (packedPaletteRows 11 0x56802f00874803a101d00aa500f1204881443016090b042)), (0x2697b5157370a8658a908645a657b3408678b6a34931221021350, (packedPaletteRows 11 0x160206901730099404c90224057120b8885c411e0847024))] [exclude, exclude, exclude, exclude, color 0x71942b4826285ab58968539a6b80a34bab34656031921013420, exclude, color 0x0a944653737586289765056839890457658947b112231021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x91870568926735680764568579245378a2b9370431021421360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2593a1876b370575a95469758a60438789374ab061221821350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x19485203967247a34539876839a37568a954576856021a2012430,
    color 0x048a669757593234a1758560479a21523683a8498411027126350,
    shareMany (0x26b1a40388493569a93a772560a846b09a5688925631142012340, (packedPaletteRows 10 0x2f80058807a085cc02e5017120b8885c411e1217084)) [(0x321a568474a5908a797830798b8492679026a63b5612341012340, (packedPaletteRows 13 0x17c00bd001e202f0417808bc025d202e841740869805ca01a2217084))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x27985143696170973384a06548a58430857a83945761221021360,
    color 0x23593160a7916754a6487654a87964085375a7398a01221421360,
    color 0xa1268374998346a0553a606547257890248857a29471321018360,
    color 0x597081485316327a476426056a5394965a78a496a021031271430,
    color 0x0465234a18397a0a917859a67a854918750298656513243023140,
    color 0x369070389a757124384264591a28a56a576184655612034129730,
    color 0xa89960a732651432a47130564725796376863a497851021415320,
    color 0x8327694343612098a579aa80574a60a783997a536511542021340,
    color 0x9187a328523927346849a64546a59a56837376986001021471320,
    color 0x980a761415384a037360754662598340658245895871221921370,
    color 0x3197a038a765568967a056476287a2493588a3525841021421360,
    color 0x7148327a8a9390564a3844206a56a980952686876521391012340,
    color 0x278a4618195703a934706548879a53408575a497a561221021360,
    color 0x2a7596233848a0254380654719475304a78658a38a71126016320,
    color 0x280a411597a985396380574657a94430678369a77861221421350,
    color 0x453790a88342016457a93a85692967a682750a675612341012340,
    color 0x207a63a489353807196510854678a540637a63951541221924380,
    color 0x974a20a838260356a7465958a1839857916657415612432012430,
    share 0x74182a938567435026708546a2567608b57b76495b31124018320 (packedPaletteRows 4 0x9d004e20270113804),
    color 0x84097398261532796145704627a544a6578687a9a031021518320,
    color 0x5a6840139529786a65708645976a442583772a938031021421360,
    color 0x1779984a325853106a496065474a87939188362a2561225018340,
    color 0x39742769962808643538a67045a57a03798453898a12112012360,
    color 0x37500926246a9647554a45784381a75a869697838a12032132640,
    color 0x4809132665178537a395604796a7437a25887349a021021581360,
    color 0x46900a968a2581764738a7945812a7986a535746a712014259610,
    color 0x136854968340a3759a807645256a8340568a45968a71221021370,
    color 0x932486657a493027a430654712a75509368329a6a681124018370,
    color 0x83049547a2106759a1375a98a586469287037a895621341012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2066] treecertify1092_2066 (by decide +kernel)

private def treecertify1092_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2781307a249b56b48ab5983b6994137b631396875610248013240, (packedPaletteRows 14 0xb10058204a403d0802280d048a8125340158408c0875802aa01d240a908)) [(0x43b17201a738b5436ba960685795a78a597672948912036542130, (packedPaletteRows 16 0x4e0026081301055003a040ca02e2405108a8424c122e0496d0086405b0201600c920)), (0x36a12057947937b46a9b3816299b425b8a1257ab5610346012340, (packedPaletteRows 18 0x13100d4208a08150082281710488485c211e0a0f04888094320218408c08558042a0152416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x369a1041968475584783a962576498517a83540127023523160, color 0xb530a96846838b5a349a7a05325731a49b45697121026126430, exclude, exclude, color 0x2a379065375854899587267689a389164762806114032142530, exclude, exclude, color 0x219a03484b726795956a7b5a48457aa267a6956310319012340, color 0x07386524b482098769943a749178a872397ab56121553013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b9a562392754038673843259786b17869817a565610412012430, (packedPaletteRows 18 0x2f8015a004c015d201e8417410ba0134c02a501524008a01c2426084ec8096105aa0214044902)) [(0x0788427a5a3274189ba96930651b3398569134a8562162a013420, (packedPaletteRows 18 0x2f040f4207a083d021e804d202b89024302a12170245640430815804ab0045404a809d240e902)), (0x87bb2496a35a403869a8b65397a2725b614962585610419012430, (packedPaletteRows 15 0x3f002340078803a403d08068057240b901045012240508436105b0089500ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a4367293b028692743825772a1976b41835a56510415013420, reject 0, exclude, exclude, color 0x2756937844a378529826a28b6910678413a6b56013415013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31768045aa67b4675894375a29438983682a31565610225023140, (packedPaletteRows 19 0xd082e480114048484c212e0a17048b8213c09220256d00b6103b021d8054b00b50122482d2116902)) [(0x7833b64b8946047187a459b82a956a38bb2691575610227023140, (packedPaletteRows 17 0x34208a0445008e500720208a034481a220d10498425c10860486c0836014a80912408908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2877594693403868a739567a45364a71a695856110228024130, exclude, color 0x039714b34a968aab89268b087b9013821b6795613a246021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x325a87438045694a91378a2867795887a542656110623023410, exclude, exclude, color 0x028a743946324698b18b0a98b730846347a8956117926023410, exclude, color 0x349501a2460557982695bb95677462482679186120331731450, color 0x84390a438a74679806b9872a3997a42a8496756113216023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23568b7484b70a563ab657831b931a2185742a75561042b021430, (packedPaletteRows 15 0x4e020e84134086940348082281310888604c122a0492c8096102b021d5010a40)) [(0x2187464993ba093843ba78731aa73b6ba78468b95610221021430, (packedPaletteRows 16 0x2c044d201a600f240790104501a240d1106882442426108ac8056102b0215500aa40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x43bb909425138ab4a17358173835a975a94569a120221085430, exclude, color 0x318720b484a3a68b4763761ab3759a7262a7b56210481021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa40bb37165263a973798480359816b7a9654689212014642730, exclude, color 0x486ba5473980a3843946ba59563b895b2b56856110221021430, exclude, exclude, color 0x0914a87363897a6a287851093162a0972754956412638021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23467b7889640a347982a189a64a9a3167b1a6825610bb2021340, (packedPaletteRows 15 0x1f000b08074803a101d0082281108498123c04959008c2056012aa00d480aa02)) [(0x23a67b648b7904396a94712a4749b9316731a8295610882021340, (packedPaletteRows 19 0x46200b04175003a401d082e600d20208a05c482e2217104b881540915900ac2056012aa015480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x239a70827859537656a19763882945274659260131046142530, color 0x53b47961b376680464a7a1395574a92945a7b81120223053460, color 0x4123804583a197846a577a576aa678978a35156210342021340, exclude, color 0x8a53b6083ba041399a1465758a498b2639784b9110226426310, color 0x02a5434693769a427b78052a67974a87b354a65113512023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x348b0b41473a7962a875a68a6b96b7872536b56210318024310, color 0x09138705468213b7865ab672ba4a79a62754979142045625810, exclude, exclude, color 0xa306849398721836687549027576a3546379890125014514320, color 0x2774a89394a0a34b8395b754a7935a6b3572956110662021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2139038b589a7b1a4458b91067a480576b548793a914223723510, (packedPaletteRows 15 0x16020b00434085940344202208b0c0782834120d9014c08660132a019480aa02)) [(0x28998076754b1b74945a3865b71363b8664b35875610225023410, (packedPaletteRows 23 0x16020b0051420aa0845021a805330019204c80822815110186054240e108305048125404a99012c08960152a0294806a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x231870a29456956a76a98324a297547887a3460156013413520, exclude, exclude, exclude, exclude, exclude, color 0x734010648a9907526786754b5843586bb986226129132538170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25945973606a8468a7b59b9a47867b78b5a1647110221025890, color 0x2370635911b954458b360a419654b69685ba46a019223423510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x413289753724765694a0a861a5923b6a781674a95602831012430, (packedPaletteRows 15 0x560206841330029014c412e108f05078245c092d9016c2056045b00a15016a02)) [(0x6473982792a80567b9a26574581b91653a536918ba30812012370, (packedPaletteRows 20 0x4e0036081b01095004a40250812810940239405480a22413090984254108a0256c2016042b00915008a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x263a14575a64847608345594877185381596797106223023140, color 0x2417396a87b81639b702859653a79b167642b56104aa2024130, exclude, color 0x34256988751794297a08762465a698981736565101342021340, color 0x41b636a2a848b39734761a82b707b671a286b56302481012430, exclude, exclude, color 0x879a92342a97136708465245a8a68537418a956601327014320, exclude, exclude, exclude, exclude, color 0x347826487264936a797a8a953605949182a7656102a31012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x812b39657b4205846a19b482a72ab896a959a71b5630361012340, (packedPaletteRows 13 0xf8808c103d2006820f280b92004500e240f084980923201d840ec08)) [(0x764902a82953b3a484a9387645a189635671279a5650112012340, (packedPaletteRows 17 0xf8807c203e021a840d402b92004502e1805090b8285c122e0851012b6805b202d8408c08)), (0x425b38929a7501764a987810b562a481a8b7b59a5637349012340, (packedPaletteRows 14 0x1380018402a4015041a8105402b9805c900e24130901812440495840ac08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437905a86924873a8521697aba4362456718a6545620137014230, (packedPaletteRows 15 0x1f002f011740869404c8082281710888604414220915024b6804b201d8416c02)) [(0x0279b435489a69272868607a195283869a1467595635114014320, (packedPaletteRows 22 0x2f2015802ba8015042a8057300b8a05c482e2217108b882544092120708468241c09220254d00b64053081d8116c02)), (0x827a09a34236b6893b4718b33b6796b9114872565610452012430, (packedPaletteRows 15 0x46082301134202a0824a02a404114078483c142e084d02456802b201d840ac08))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9240a73435852b4167948067b896a51746a175937012053623180, (packedPaletteRows 18 0x2f01155002a1015020a8055300892044502a2415110a88244301a084901236805b08118108c02)) [(0x5148403b35b75647b8209762682a1a87626715a39a21043613540, (packedPaletteRows 14 0x170403420892044809221170c0a8425c142e0917042a8121b402d8408c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0689742053685441799a75b38121688743692b9123054132650, exclude, color 0x02338794a678359a6481590a98627068594a656112475021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x739147535a08342698a766a295406558a269489012137427130, exclude, color 0x5904b263681464898405721a859a65ba63592a0123014532610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x938a7265930375887b617326b16892b7142569185640495012430, (packedPaletteRows 17 0x178083a100d040e8115280a920548082280f108788134212e0911024a6405308058114c02)) [(0x2879b2489b04a6515347b8a9a9578356761a59b25630162012340, (packedPaletteRows 16 0x2c4056021290114206a0124a0022817120a8845c4112120708478283c049d900ec02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x7355892986375a981a4267864a39a756a684906101032412530, exclude, exclude, exclude, exclude, color 0x231805a947a9496b6a752a57169a65742568956130412023410, exclude, exclude, exclude, color 0x2144bb76180a5339248a66537ba845785b14256031772021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1a834570b976a536769a397ba525b4697584256420116012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x594826506a898ba3713a706851a72947a3536457b014021716320, (packedPaletteRows 11 0x2e800b200b8089a104d0412500720228a03421220911042)) [(0x56089057a24514237792b4a2892798a8a9536457ba13014318520, (packedPaletteRows 10 0x1aa00d4806a1035041a8113300a9404c4086090f024)), (0x8515602a27499241b439706853ba857798a36457a914023738120, (packedPaletteRows 13 0x11a006c805e02168417408194034501a240d10868824c14260913042))] [reject 0, exclude, exclude, exclude, exclude, exclude, color 0x436907b8b43a37487289a69287ab85ab9a36856110241021340, color 0x8346035196b49757a494856729b8a9862865b65110225023140, exclude, exclude, exclude, color 0x678a82542b92047814593615b869937b36457a7015621013420, exclude, exclude, exclude, color 0x27810baab85327645350814962784538374568a017621461320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a849a37682a01563b3843b2971b978ba49125865670416012430, (packedPaletteRows 11 0x5e0826a00d480aa085500a6600114098904c411e108f024)) [(0x397a057847a9b8345843a28639136a26961429755620115012430, (packedPaletteRows 13 0x178406a0124a02e480d20208a05c300a1209084b8285c122e0851024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07839a44519376586a9395630ab920674672a56121425021430, exclude, color 0x54a9b5761b327108b3a9814a9596723495a677a120364024310, color 0x2393a7886b510739a72597b465693b7856b2a5b015812026310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13203699728a857495782a68a324576a7489556450116012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a672b9a98240286b743b5a1ba589876519853a75610421013420, (packedPaletteRows 9 0x98023a084ca01a404114028841c24261091024)) [(0x1a7502534726b34898628937397a6648998617a556401a2012430, (packedPaletteRows 13 0x178401c0455200e8113402b9204c808228170c0b8285c122e0845012)), (0x19850436a743b32897545a873987a625a28a79515620194014230, (packedPaletteRows 14 0x74015880bc200e022a501724008a05c301a1097050b8245c109a0489012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25481b073505a64968a7a56bb96876473a43b9818a10221921450, (packedPaletteRows 11 0x16020b004b4207a082d020e500124038601c2426048f012)) [(0x250b18b4358530464977396bb67394675a9485619710221621430, (packedPaletteRows 12 0x2c04160096820b408aa015480aa20510c0782844122a084f012)), (0xb6784a90362791489b708653542ba98741672384a0120134267b0, (packedPaletteRows 7 0x5e802f080b8085a042c4226108b048))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76548b73613b948b74483502945771a23165795016223026140, exclude, color 0x65704763527914432886315638a9768942a6598012014325710, exclude, color 0x264b9473653496738315773b5956741759b64a4010221021630, exclude, exclude, exclude, color 0x47384366723456ba1a758a92658b7325871a6b0012041521340, exclude, exclude, exclude, exclude, color 0x6b9a634980365389265848154aa854149325745020112a12360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x271704948bb0983459782a753915aa95b68b52795631432012430, (packedPaletteRows 16 0x2c405e101e810d40219200c80ae280111008823440aa1097050b8243410aa048d012)) [(0x64b507a8263708989562657414b96543b71932589b30112812360, (packedPaletteRows 12 0xac402520128409402b98054a02e4817202a8605424161091024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23693489a03796a7689275857486737ba852656140542021340, exclude, color 0x2b48a97a35a09445794b8ab837075635198ba81103221723540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x135086b37a847583963ab976a3754a427ab6856240112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x241530487893aa819476a395769a5376576a92516510248013240,
    color 0x4285936a48732065a937879063a16270795a57986512418012430,
    color 0x082735a469678498a47a329740859a058391a2586511352012340,
    color 0x43217609298a6387575845a28a1362876a9645185601435012430,
    color 0x238530174648a49578a967695397136854957a81651022a021430,
    color 0x541730689734395a89a6457628a54a39882961746410221021350,
    color 0x02748a1934852689a56760953917a856756394786513412023410,
    color 0x0823479843a15a938a63496570781a2209895a786511425021430,
    color 0x13294378769207354a849486a95a148878965a126520a16012340,
    color 0x241a73589a8309647862979a68465561738a97256510342021340,
    color 0x8912732474363056a4a5978156a79a598196a8756502431012430,
    color 0x231a63894a6808745459471a597617a9687a45636510223023810,
    color 0x8a573426469a9856a8726574514973a8412743689700112012350,
    color 0x2498062a578983594a4371752a9a54773a81a8696530162012340,
    color 0x82370593346528a6a479a62771825a4781978a635640116013420,
    color 0x20485a3935713046794a17693671a467395a48638910225625410,
    color 0x1287939678309655a470584aa4928703983625796542115012340,
    share 0x370871625b2786904625a4851225a47ab6846357ba10331481620 (packedPaletteRows 4 0x9c801e20270407808),
    color 0x680a326724a951807975a8756954649867396842a910312412350,
    color 0x19370286783aa49359564a6883a57679a4a589675620112012430,
    color 0x12760469834aa83759a495269782423675a728916530185012340,
    color 0x2554017936867a46734348594a953a37979a36519810221021640,
    color 0x19783a3452053976a182768aa7824879392365815640641012340,
    color 0x23a4608792633892a85a9051844a9515a14463577916028146320,
    color 0x980a507827134371936a9a528664563a57236a898914012462310,
    color 0x3a0889272543649515446087978a2517676953a1a013024163520,
    color 0x65984a72879379a341678326a9251205712a48595601456012430,
    color 0x280a7519369756454738605346581a4766398a243912013428710,
    color 0x8793264a32147987943a149025986376861a85375602551012340,
    color 0x652095978a0a17449a372459a41868a67127965a5631362012340,
    share 0x4703453472a1398958b1389768925875479186425620661012430 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2068] treecertify1092_2068 (by decide +kernel)

private def treecertify1092_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x034a8459227a3b179728831a4019b3a90b7687b95621554014230, (packedPaletteRows 16 0xad001d081a805724069012440a21205084882844051a024ec80b60442a029220a908)) [(0x0a4374529283672b9b1813974069738807b9b4685612551014230, (packedPaletteRows 18 0x2b8015500aa4055082a820d408aa011c9012210910468244320118114b0085405244152114890)), (0x43725068ab847764956783912a19a35a935953266012048153740, (packedPaletteRows 19 0x5e2013011748009805ca00a481320208885c302e121508488284404ada016c10a60452c02d220c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x92354849371a075854073528697a7a98a826965112663023140, color 0x7492462513576236a508493a819581466a8379a012713084250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3158724796923018579ab0a5794b6a0b6986b3715621325014320, (packedPaletteRows 15 0x5e0406810d280b88834302a109705046805304158048b00a5405280912208902)) [(0x08462a73b2873982ab684926507b5106735174685613514014320, (packedPaletteRows 21 0x15900aa8045022a601324098a054482a2215108a8825440a6180909038212320258214c02b5802a80a52212890)), (0x345b72483a872019572b1067986a590b48914a7556213a8014320, (packedPaletteRows 15 0x5e800f10078024a4025022e4817202288834422a1815084b6084b00a54054902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86472492b2534365895aa967b178207641b893755603185014320, (packedPaletteRows 20 0x7d0035082a820d4086a011c90064049108088224408a1217048a80a0c04a99008c08460152a0294052908)) [(0x2b58903a747239125396a158746ba68a4187a4b95601325014320, (packedPaletteRows 21 0x17c002c0425202e841741049404490262801104986034211e090d014a6802302158052b0095405280ad2106902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x9327443828b65ba2ab92953567b807968596b65101483013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36784b3675299274a841312b98b86748a751656201553013420, color 0x4286a37437b192a898394a94670b9a71a986256102173023140, exclude, exclude, exclude, exclude, color 0x31b72a683b813a2589674a476b057a7a42b6156401238014230, exclude, exclude, exclude, exclude, exclude, color 0x273ab964a29183ab77139839ab067b186b2a456401264014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a718341a84b4039a6b80576b985170582b396549613224027310, (packedPaletteRows 17 0x15c005d0016009a8415410aa045500ae21110c078425c121d810ec02a5804290214056902)) [(0x24735a49b967108535a605766a8197058b93a8748613224024310, (packedPaletteRows 18 0xb01058024a405d008e6013280192054502a221510498425c10ae024ec08b5804290154050902)), (0x2149a43965abb051783b0576756a9306869735a4a617224024310, (packedPaletteRows 20 0xbc2016020b00434201a044ca0222407084b8285c122e0850d0086044300a16010a4085011a50212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09581435ba6479b38b9a4082987a6a8b2185956313221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x984485710a39264b5a0a237513b98784935a2b786012015723410, (packedPaletteRows 15 0x4f002700514808a1054a00e40550842824334019820cc084601324419210c902)) [(0x02374491836992087ab783a668a571670a5917825612553023140, (packedPaletteRows 24 0xbc08560092a0174102a045480922809120488824422e121305098245410ae0297012b68053020d8056b00b5014a44252116902)), (0x31b79b7a053a264a7904639546218967a6a935728512015423710, (packedPaletteRows 19 0x6040f010b480b98014902e2817120b8885c422e2097102868043042d8110c0205804280a12210902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x830a26899a24353ba506172624b8a739563747b114081546320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0231548734a86a237756984a60a76588057b76525612134024130, (packedPaletteRows 17 0x138109a0815022e8043280b9014c44261213050b8214c05260252c80b6081b02255012a40)) [(0x7952463739a10869517880254ba3842b08a4b8a95612135024130, (packedPaletteRows 17 0xf8807c203e041f010d5009a104d02128045202689034441a210d10438605c21299012a80)), (0x7291548634b80b23665a904b7aa36958756ba7955612134024130, (packedPaletteRows 16 0x7e003e101f01074802a0815020a8043280b901045026121101496401b02215016a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x01437975438998b75a8a8231063a80a775ba965212661021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079ba63734a1263898ba921074465198aa5294785813062421360, (packedPaletteRows 12 0x7e0006801e840f408b9805ca02e4817202a8212b00a9480aa02)) [(0x315970436984b0251a7924987686776504826795561231b024310, (packedPaletteRows 16 0x3c405e100f0055420b8a054482e181705088245c10a99014c10a60152a0294810a02)), (0x0849247a35181973625978a540b98a07967b38525613214024310, (packedPaletteRows 13 0x74808a103500a6500d202488154212e090d012a6082300955016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8916a450b730493553a5067a86374823a718470129221481350, exclude, exclude, color 0x13968828a43207a545656a379a7864732a96897052119013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0729aa8961a8978647480326a45746432786996312013423510, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x812972457368091853564796a4972b94865843715601326014320, (packedPaletteRows 14 0x230103408990154422e208f084a8245c05099016c08a6011aa0294814a02)) [(0x192b48523578093726baa4682784676ab486a3575603115014320, (packedPaletteRows 20 0xbd000e020700535003a404d082682134089a015cc02e5017240b9014448222095050a60422a0254814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0xab13825093a2954686902484298a578358a3760164016413520, exclude, exclude, exclude, color 0x471a6843734027a55692629a5497a5385219a65103881021340, color 0x0465271a736840a7635a7b39569b5029ab35665141297023140, color 0x4218659387403586964791259a37a6987829565102431021430, exclude, exclude, exclude, color 0x483082921965287a834569614a5647a9645386a102013534210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1674972585a3289356089376a3845b9649a428755602117014230, (packedPaletteRows 20 0x4d000e020700474206a04350092500f120a8845c410a1811084a82404052d9016c1036042300ad5014a02)) [(0x3452792684bab3667b1a34577b83a0576a1658295602184014230, (packedPaletteRows 20 0x3c404d4012805330029405c9026240f10898825440a21811084b8285c10820292c80a6082b02255002a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8347347998698b5ba0567a29560378256b83467116224024310, exclude, exclude, exclude, exclude, color 0xa562475934746279a7a69618950458193827485302113013260, exclude, color 0x27b631567a48714595a9784a586904569485b9810122302b170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26954b836735a5187054158a3b0673618ba4939104221428650, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06ba493b25a78a92bb9818459073864306792a635612165013240, (packedPaletteRows 16 0x4c803e021e81093002940449012240f10888601c211e091104276802b20118216c08)) [(0xa83638ba254810946b724910379457805767a9585621253013240, (packedPaletteRows 13 0x15880ac2056042b01114209a0434c006480710218240c10ada012c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x1359206767944b52a49874549837783982b9656032115013240, exclude, color 0x05898617a987419334a7605a174223786258449135026a26310, exclude, exclude, color 0x025864b341ab75286b74870baa23866558a3679113024654120, exclude, color 0x0572640638b457817918279a417b895a935ab19312043623540, exclude, color 0x04695a874268a589b6730a1a216957b9b846519213024534820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b414823637b79a386a930418795627969516ab75621554014230, (packedPaletteRows 14 0x2f8015810ba8035202e8415410ba044c8092204508488245405298108c02)) [(0x2158479a3942b057866073a8943810589a86b2915631257014230, (packedPaletteRows 18 0x2b005540249805c5012220910448815c301a120d050b82454109a0296d00b6405b0415810ac02)), (0x235ba78948729056a370143a846b105a9194a27b5631257014230, (packedPaletteRows 12 0xac801d021250032026890544226180908488245b2015810ac02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b89705a3414b956a4097863479baa1742b173858a13025327190, (packedPaletteRows 12 0x2c015d201a84174102a0134482a1085042a80a334009810cc02)) [(0x985076b5344a185b9214306228a9654796b14398a021073613520, (packedPaletteRows 12 0x7c803d402290114202a043c501e210f10248241b041d810ac02)), (0x617a4098352197652b0563489b4638a7174a1259b923075314260, (packedPaletteRows 9 0x34201a0424c02a480b120488244211d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x1205b367344ba5ab8752668a574078857a46379026113813420, exclude, color 0xb3605079447615ab69ab37a2482a65638529795121043132640, color 0x397420ab557468709314854b8aa967782953a8a121053139240, exclude, exclude, exclude, color 0x057851b3426905a8982911392776b0946538769412334074510, exclude, exclude, color 0x3594b657120619948058247a629880568b74964121334035120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x314983a76470a93256087b9645978b084698741a5621236014230, (packedPaletteRows 10 0x2b1007808aa400d04068111120a8425b20298116c02)) [(0x0679a8382424a574ab7546a019348b06881527635632115013240, (packedPaletteRows 15 0x35081a8113280992044808a2815108a88254408e108f014b6405b041d8116c02)), (0x023b3845b698ab2a95895a3017493609b71a82545642115014230, (packedPaletteRows 14 0x1e805324079011c481a208f102884824211e084d01478095b201d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x579b428b423a56a3908a15745628799a857b367101043138240, color 0x0718392349827a9ab9308a7b5348bab58a29456142551014230, exclude, exclude, color 0x03979446584a5b7425ba0b7a59a038267815365131296023140, exclude, exclude, exclude, color 0x427a9958458b47ba5201a635198ba93947a1b06701332132450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97ba638689a24568367b47184b1b49341287a05202013413260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2417809b6452a9548ba53816a095b760ab77a21b5631243013240, (packedPaletteRows 15 0x561022a00d4804a0444c01a501112038884442222091102384834212a090f042)) [(0x172830276594a459294b07643849867b87989a6b5632113013240, (packedPaletteRows 11 0x561007010f420694054900a40550c0684204142a0901014))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73b65b04b75493a59106798539a664a5946a20a212031217430, exclude, exclude, exclude, exclude, exclude, color 0x187047223b4a06577ab8a6449638b6a06b82756352115013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b98623724968054374b476089a870975398b5625653112012340, (packedPaletteRows 9 0x38022a403d082e8207202689034421a2095048)) [(0x4b182a49837a90b823567580b165a075aa9163745621324014320, (packedPaletteRows 9 0x98807c085d402e841540298604421260a0d048)), (0xa178032b92342956a465607851ba8897334817b95651426013420, (packedPaletteRows 14 0x1f4015810ac014d2026500f24039010450122401104684844210a090d012))] [reject 0, reject 0, color 0x05742a9342787506865a8163998237a06a94565131426013420, exclude, exclude, exclude, exclude, exclude, color 0x04a87a4396123685b8565207a7698b41452b856112735021430, exclude, exclude, color 0x9870475156823614ab863295984675379425868012013237410, exclude, exclude, exclude, exclude, exclude, color 0x688932ab5142797949068355a6b6844326587a5012013413290, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x078547b3a36269754b5836801a8932057914a2855624116012430, (packedPaletteRows 12 0x8d003d201e840f4087a0124c02640550c0a84854211a0853012)) [(0x09b43876478269a0575a153ba3198826725a94765621485012430, (packedPaletteRows 13 0x17a00ac041d4026901342039805ca02e404714038900c141a0903012)), (0x01a7439228b96580395738a7b96518a6b728b6a15641264014230, (packedPaletteRows 6 0x2b40178087a015c42122057048))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b7479328463094a8564578698255995328765602311b012340, exclude, color 0x078285a358449702ab996179b89765614935756234113013420, exclude, exclude, exclude, color 0x0926837372b905a897583431b824608564a2156141765014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72ab8065364613568b0579425837991781297486b914032427130, (packedPaletteRows 9 0x15a002a102d02226015280a9205480a61089048)) [(0x2b9a703b361536456a09785246a19657aa327986841b012527310, (packedPaletteRows 8 0x7c805d04128117402994024420e1095042)), (0x069b87ba3625714a75b8a0531653859767a856924913012326710, (packedPaletteRows 10 0x3400584089804ca0222411104b8485c142e0297012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x49a9607b5674269075142753a9356953462a8ba121032135670, color 0xa83b0684705179b53247b8362b5879b084a6556131264024130, exclude, exclude, color 0x06285477386502ba37b435436b4ba0a35b24839112761081260, exclude, color 0x2a5756936a8578b895147987ab48706b9371a13016221029650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x524964860572a75784039915a8b45a139724587362113013260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0424963587a85425978a6047165b9b56961782357932113016240, (packedPaletteRows 14 0x308094204a044cc02a481514088884c40aa1807090b84254122a0851014)) [(0x086332752b28703a97193846b7a9595804158b975642154014230, (packedPaletteRows 12 0xbc043d20228411408698034a01a404712038843c212e0905042)), (0x2914b767a270653a698510493984a069a48592175631235014230, (packedPaletteRows 12 0x4a015cc02e281512088885c422e2097102684844141e0911014))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x497067285a035686492373a57869a52574816561314a2012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x0377442832958a5068a6961a78a39725930869536511426013420,
    color 0x052813462a84997031a8479a26a87795896735816523154014320,
    color 0x185243068a73927a562594724a928798a98a34655603115014320,
    color 0x3a4207591a8561734978492068875a265561849a0812034625130,
    color 0x2370861434a6401a9a8950785a186705689675349613224527310,
    color 0xa534280694958a77a4097a843745693a526871536511268023140,
    color 0x98754896361703179a53203456724584087a62596511289024130,
    color 0x4a678293394580a67258931a6557841871a325986501246013240,
    color 0x09337864794156a93817a1258047240a72a583796512865024310,
    color 0x2856083493a537958a97641279614564714279a84a01032126530,
    color 0x3472198565385a6045902617769480a78846732aa812143023590,
    color 0x0591487563185678a9974a502a849a64842371867631223024150,
    color 0x358627357264a4708874901835659a109549463a4a11223019780,
    color 0x374a40589726938a3701a635689a789a715872645622194014230,
    color 0x0247518a3575964a179830616a942397442783a58916025623710,
    color 0x28749343163057854a0a58747594a605998a7613a611223029140,
    color 0x089a29a6647531258823a79024725895793374654516014317620,
    color 0x439a3246a8577058626586709a79307455982a146511238014230,
    color 0x022a834794567910836562a54786aa9705873a696511345012340,
    color 0x162843a9745a5072650748398a9639085a9257816532164014230,
    color 0x288aa750366413556470a94235789967849271860611032427130,
    color 0x0514355637896016843a4685286a4984042189a7a771223023150,
    color 0x39062879a3256423858a4510798754a7546a76589012031417230,
    color 0x56849016278535721a480a346897a65474379a627812013239510,
    color 0x254734927839138066856759821a79628a9768515601435012430,
    color 0x659832a7874a19327813846aa435740577a146895601256014230,
    color 0x8208459756635a493856703179a622178a7643893014023127450,
    color 0x6547397326248a9874318640a948695a718a527956021a3013240,
    color 0x43305aa528897269a678643067893079a24768515612154014230,
    color 0x153462487990786689073a5189a5470a8a3187265621543013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2084] treecertify1092_2084 (by decide +kernel)

private def treecertify1092_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03543287584a78a66a19149073968325476b2768a721021614530, (packedPaletteRows 18 0x340138083a401d082e8049202b8813c12160497012b6802b08258216c08b58042482d2216908)) [(0x045a48725739936b391b1390876b832547626894b821021714530, (packedPaletteRows 20 0xd003602129009408a98054a02a481520288a0444822209304858125340158414c10a604524829220e908)), (0x083b764753a9a427492b954a6078196106726a3b5621513013240, (packedPaletteRows 21 0x17a008a8045202284114108a0134c02e501724029011c24260a15048980a4c04a58406c10b6045a48292208908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3819856735b682b6a052469a7b1560574a598ba142312024310, exclude, exclude, color 0x038649a3a787a849a4b471069296863a2697856113227021340, color 0x79530825a49689314b33187893b254764867526021021715430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a637751b539610a847ab593132472867309b63a4912425025610, (packedPaletteRows 14 0x2b8011420aa044d00a2240f110788134302e0a1701466105ac0292410904)) [(0x056788539b436ab743769a03341281749b6a92742921215015730, (packedPaletteRows 18 0x300915005a402d041680572806920444822221110488813430260a0d04866045248292114904)), (0x0467885b993b13a4a3146a303421b270a5bb94655912826026810, (packedPaletteRows 14 0x2b040941079803ca006480f20288904440a6181308456802ac015210e904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25390b63b844b8a6479a2095463941a889a240a161052152360, exclude, exclude, color 0x065786353463823845270a4195470563974a889112992027610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab52038683a948b576151490266837a54b792a480b21031412530, (packedPaletteRows 15 0x3e082b02174807a105d041a811740238a04c40a210890487640330825820ea80)) [(0x6a820b393a564859751a1490268b26354879ba480921031412530, (packedPaletteRows 16 0x6e001e201b040f420aa0855022e6005202b8a03c482e221110848243b201d810ea80)), (0x738205786359a597451a14902689234b4979a7480a21031412530, (packedPaletteRows 19 0x36201f040f8086a4034a02a4805202588154301a109505088245c092e0290c8066105b04198116a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23409a213b5b43268a46507471ba7418563749a151026765320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1798a243b467a8a9302487979a4b3965a279656603112012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0364767a2395920a84a5752943a141847605463ab921519017620, (packedPaletteRows 9 0x74203a04345022240f012664053082d8206a80)) [(0x08628654a39b4675947b352079513173264b47987921019312650, (packedPaletteRows 19 0x6802b10115008a404508228117402a94014809a20490c0a848542112090701266405308298210a80)), (0x238645b919a3854b95637b285045606a4b9a9826ba13112062350, (packedPaletteRows 17 0x58807c0806011e8209408a9013c440220910c078483c1422090f01478093b201d840ea80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085843634690aa9787249162a89758306927856113254024310, exclude, color 0x0868423a993b8a49515387a31567951057ba9b972122a017680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb492538753787956a8b616249732b621958856970601034142530, (packedPaletteRows 16 0x4e005e802f1015820bc02250812804520238a05448061215024a6404b08298114a80)) [(0x23758b639352897b452a7986a91821457836879a0601016413520, (packedPaletteRows 17 0x15808ba801d020e805730059202c80922417108b8825c40a61095048a6403b081d8114a80)), (0x2873a529b352957464ba7a9b49132154783a37840601016413520, (packedPaletteRows 14 0x2380178802c1045201a84114108a045ca016240b102b8423b081d8110a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03894a481b977b9a45637048892b6257861ba6395712023123a40, (packedPaletteRows 13 0x1a006c081d201a8217402a98034442a20830c068483c122e024cc80)) [(0x016a853993477485453480296b742251867895b6b921013263540, (packedPaletteRows 15 0x680069003408a98054a02a481520278a04c211a0907012a64053041d810ea80)), (0x9a6b70843b465862458039742415715786267a357a21013213640, (packedPaletteRows 18 0x278013a003c404604270113804aa8055202a8415410aa0404c016481720258604404ad9006c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x83960049937545645a634742892571685a769a6112023123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b6a6534874906239a1759b3941ba5879107a5283921263015260, (packedPaletteRows 10 0x2f8011480ba105d009e404d10848602c21120a08c08)) [(0x086695377943a53472574830a316718046925846b921215018270, (packedPaletteRows 15 0x56022290114089980249026281312098844c40920907024b6805308298216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x05674580426359b31a26867ba43876ab8a4b7a4131052127350, exclude, exclude, color 0x065a62351280a43a7973586349a787208749a79121415045260, exclude, color 0x07556849aa3072317743884695682450326a549121991056270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5808039a535a893466234642b927465a4a359b9121081612580, exclude, exclude, color 0x0736a7bab04639b9547a3b41591839208a59b59221517017260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52a845683573b49387396078b7139148952a79640621016412530, (packedPaletteRows 16 0xbc0415202684054082a013c90224049120488454409a1815012a6405308258214c08)) [(0x31486aa82bb74995b72960787a3525794a3479b50621016513420, (packedPaletteRows 16 0x3c404d08068115280490134501a240d102a8605424161097050b8244320118412c10)), (0x4a2b856a3259647584396078281ba1795a29b8240631016412530, (packedPaletteRows 12 0x4c0426012aa00f420aa084d00ae500b240789044410e0a12c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2835b94566852796872841897ba567b947b9606301013413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x218704a33894b65a4952a54b70687907b837b2985631215013240, (packedPaletteRows 8 0x2c4056041e805124068845c12260295012)) [(0x06a7357b438689ab14b6964015b96281937753485921025127360, (packedPaletteRows 11 0x6800ea013410494044902a404714048602421220913012)), (0x0a37b364293845a7625985b74978b1805b39725a564121a013240, (packedPaletteRows 12 0xbc8006042a90154208a084d00ae6007202b88144141a0491012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x248734865a30a1898676507796a05638675a459113224024310, exclude, exclude, color 0x06176a85319b504a4959543868b9871028b9739421326028150, exclude, color 0x091653a23186329a471865089a470a695a98339721825065120, color 0x98ab0536a79b685460846177a12178533984a47132024123560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x049428a737866b52a3691450b596a89045775a365621381014320, (packedPaletteRows 11 0x56082f01094084a0114c00e5013240990114480a2115024)) [(0x2147037a385685296985b970a594b906b787298a5641a31014230, (packedPaletteRows 14 0xb40058802c1056020b00874801a1024a0224809202b8881c30220917012))] [reject 0, reject 0, reject 0, exclude, color 0x0162485734b9b06a792b5756988937509836756231481013420, color 0x49b053a89ba85143a2b2083681495647a869401162012426530, color 0x4179a0528a558b9972487b276a857ba938a9b06231013413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1248037264b379853aa76590b9a46809a74947685652115014230, (packedPaletteRows 12 0xac080e020a901340269405c421e180d084a8283c12220495012)) [(0x283807a44972953b6910b53aa54b7746a59b5a285631271014230, (packedPaletteRows 11 0x560222a0114801a08450226481720208a00441121213048)), (0x95b8053a7462257a48a3765b6ab481628743a6b88021013413250, (packedPaletteRows 12 0x9d004e401f10138109c044e01168101300794004441a0915014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a76019335146723688a2590651a8507a9495a46b982312025310, (packedPaletteRows 8 0x7d00260813011542079010c30220291012)) [(0x0747982bb5a30934968245ab156476937b028a795631512012340, (packedPaletteRows 13 0xf4207a080d0226600928049205450262111090684244142a090d014)), (0x0598a5478a3b251368761034b479a273459493b869218210175a0, (packedPaletteRows 14 0x2b20178080c0255402e810b40299404c90124055120a8883c240e090f012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x7340578a756a32156082961698378a459765496142032124530, color 0x417a36264254a829a30478998a569256a268556051813013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a960978bb79a726580732558926157486436890641013513420, (packedPaletteRows 8 0xad001e202a6009202b8a04c21220a17048)) [(0x239083682a5697b71a1490387986aa3b9674a8760651021413520, (packedPaletteRows 14 0x2f0405808ac0235202e84074083a012c9026405112088822440961815014)), (0x47a883135664583a24256079964a1076458b85745b12312027310, (packedPaletteRows 11 0x4e0203008f408ba0154a02a4815202889044422e2057012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x8415a902339749752395765a20564048a79a87646712312014350,
    color 0x8360360284592546745974a8a28371957639a6755a21014713620,
    color 0x2175a80a6893a93573853924a66439857a8958270641012412530,
    color 0x794a32068259857a657a9a363a219485712582970611046142530,
    color 0x376026084546758a27483a96a71941928455a8379421013513260,
    color 0x8570a08345a768797496936a813629a214687465a912025125430,
    color 0x42995370723637895a41106284a789685798a2570661034142530,
    color 0x0266150343a954787a989814604568961473479aa712352821350,
    color 0x724520a3835a97266597962a3a794485713a39670611046143520,
    color 0xa289073835a4574245836091627a841586774a950916023163420,
    color 0x918761288a53414369249a75a5746607458349565207312068310,
    color 0x04733426785957a42a988169a0a9356960273a756512148013240,
    color 0x196a2439a97405582703856747a8680a294748696532115014230,
    color 0x563aa08227274898a57923a58716a149578349760641013513420,
    color 0x718a535293456a637a30697889243947852a59840621016412530,
    color 0x5634107543980735a71879a618823a96a97506459821421026430,
    color 0x45a370822794086582191923678a29a53706794a5631451013420,
    color 0x4578072339a6a2982a743820621a710578a83a675691419013420,
    color 0x788942a5946a2608a96097353526903876aa74385611421013420,
    color 0x946845a037817657610a56493629a21359879583a012024324160,
    color 0x54872068a39a42492a206978731851a7483a94650631016513420,
    color 0x1597823a4a283605a8946975382386779627649a5601415012430,
    color 0x43652013546a789198a5079a34783a96872357468a12014276510,
    color 0x7389a09537822a45625723a9986271584a75a7680641013413520,
    color 0xa7460835396a98675480491554271251867687a37a12023123640,
    color 0x430470199a63848a65297a855783195274335746a812016267410,
    color 0x928079a3827524475629307864189184596367a40651013413520,
    color 0x6704a2289385363a2973485aa9357957a80457615612164014230,
    color 0x29a0375376649292a43825971762585647a79a860641013513420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2114 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2114] treecertify1092_2114 (by decide +kernel)

private def treecertify1092_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0657487b3a49469b3875298460b921067931b6755621315012340, (packedPaletteRows 21 0x154802a08350222600f28088a04442222091102a86054240a0254d00a6105304298054b00a5015248292214902)) [(0x21553964832709787b92a780564656a8b8976324b841312014350, (packedPaletteRows 16 0x2c08550406804b24098884c42262095090a82834092a024ac20a6015280992400910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x326a703969b986a450a4871b7a876979864b3481120231236a0, exclude, color 0x86360b953a4278695464a139052aa41b4b295b9121523013860, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03b439a06b72964544a759ba42576196218537b121023513640, exclude, color 0x76485395a05a83976509846a89104783a947264221316012350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723b4804349a39a6568906571566b1538a976b149a1202717b320, (packedPaletteRows 18 0x23200b8202a8015202a8051300b9404450222111102386024210e085501286101b0081600aa02)) [(0x6843b49717a61958b318056796a270ba8a8273645a12324024310, (packedPaletteRows 16 0x6c1036012e841140839405480ae2401050a8215404a5a016b0055014a48012092902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6a357024243483a3a890657b784958785a61485112026176320, exclude, color 0x8147036aa9b49239b385768739b8762673984b7021014246310, exclude, exclude, exclude, color 0x8243401a5699719730578b85758a69379865496612324024310, exclude, exclude, exclude, exclude, color 0x4936b38254724088729577ba104956a8197549a021318516320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b538784936aa6b7647a26435081647012a527481912315025760, (packedPaletteRows 13 0x17c009a405d082e8217408ba014ca00e40530c0984824212a0850a80)) [(0x093a4457178b8906b563384657679298470726595612125024130, (packedPaletteRows 18 0x2b40178209a404d082a600328089205480ae240910838481c1422085702436405308298216a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x293781916a45a796582306874456489a87265a90a1213053210, exclude, color 0x01576355329840734768416687472b5026857a9912921041530, exclude, color 0x318a5476953b79723209a46465549a67874957b061312024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x725a735a48609a89620896446506a8459582a64131312025310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5193772a246bb85a96b30a748645667a983a6b72ab01312012350, (packedPaletteRows 16 0x5d00162017040b8108c01250206804728078903c4222204105046404308258048a80)) [(0x4652937a9a43b496789507345a8a6a76813872565601215013240, (packedPaletteRows 19 0x168013040340229405c902e2807108b8604c24261081050b82154092d9016c20b6085b00ad5012a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x68b30271a36785224788ab4456a5b6956413252031052146380, exclude, exclude, color 0x9235396715407466a47567138865b95a7a854a4102123023960, exclude, exclude, color 0xb378ba645045875698a563759847b9128736464201213013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23709145638aa7349b28597245678953185a379bba01042125340, (packedPaletteRows 19 0x36200b004d48069404480aa2803120188134301a120d084a82844109e049101266103300a5500ca02)) [(0x3496a7259452b846a56827391ab086a758134a765602113013420, (packedPaletteRows 16 0x4a1045009e6013280b9203c422e1813084b8285c10a20256c8096104b009d5016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3986b7a8a63258776a454b0456548a1724ba8a402131201b360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3245859b738a76998a46958a09765a148635756701413013420, color 0x184976a84b2a7469a72983a9038a47674839a56202116013420, exclude, exclude, color 0x3997b85b32869ab235867465069a7b62758b978101312025310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb84032a95a277b5145a7b039698357b6119753a49812024143520, (packedPaletteRows 14 0x340178028a40450822820d4088a0134422a028cc806608330099500ca02)) [(0x3265708a7a9619684590453aa37b8916769783418512024143620, (packedPaletteRows 19 0x1e800f00855002a40550202600b28059202c80ae208f0c0b8425c092e0294c8046085b00ad5016a02)), (0x70ab53471634609545a970b121650876492ba5738b14223923510, (packedPaletteRows 13 0x17300194034902a221509068283410aa0286c8086084300995010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x69408572a16596bab41605aba43584929354b80123031231960, exclude, exclude, exclude, color 0x1762a95a937624593284a6a33875605743a9684025114013720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0928b73234b94a5771491850a96a8a945b228ab75653137012430, (packedPaletteRows 15 0x5e4003008f4206a044d00ae601128049205c441a2109042a8120c049da004c80)) [(0x0248b56998577a043a944218a968aab7610172565631352012340, (packedPaletteRows 13 0x13880ba8015202e6011240b8a01c482e2217108b8814c211e0a12c20))] [color 0x046976aa39bb94625ab73508721807463157956241513013420, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0a24381b438ba459546750689a269ab86852459131025628310, color 0xb3606048896754571731a465a98475b92834597112023523860, exclude, color 0x047938ba2686709395615297879583708b75656214146012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03b379245a39a677164809165a1956a3a1b5756242457013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8b52936b20743759a3051786a7480ab91374b569712123056420, (packedPaletteRows 14 0x2b0209804ac0145402290114206a044500ae181709048422409118416c10)) [(0x34651836b107b489b2709a68a546508ab2ba49639a21213073210, (packedPaletteRows 13 0x9c007c08250812820b30059202c809a048f0147809434019840ec02)), (0x427970a534ab9663b209685258b154783861a357ba21016317420, (packedPaletteRows 12 0x4c1026008a810f300890134481e21070c0a8284410ad8412c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28651aa514074bba75702b694566b079a39b67a49731312026310, (packedPaletteRows 14 0x2380058202c0145402290114208a08250222805528059202c80918412c02)) [(0x02483672566b4ab79a9a70484a8a9786513872565651312012340, (packedPaletteRows 16 0xbc1006012e84054101a011c4826220f0c098484c142e0493012b64023082d8210c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x368207a34a385845995a38071a0672472856156112465021430, exclude, exclude, color 0x0618939764905a543973a1625778546028a7556143221021430, color 0x07ba892644607845a284b5aba45870371825656631312012340, color 0x0219739b87361485b658920683056ba73685456124917042310, exclude, exclude, color 0x68491159746a93837654a456507849237549878021213035210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36144782724307588a96901a64ba9a90512293675651356012340, (packedPaletteRows 10 0xf040f480ba040c8092240910898483c21260a11024)) [(0x06b775b653a495863481465a10894280759a89b7191242102ab60, (packedPaletteRows 13 0x17a007a801d081a8117280992054809e280712078844c300e0489012)), (0x0ab8354a5376150964b99687b3436278a5072b8a8912619017530, (packedPaletteRows 14 0x2f400b480aa104d042a8107300b9203c808e2405104284214090a0293012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x5378049b19284a79682096851457245817564a7123036165230, exclude, exclude, color 0x05675b44391b916146767509a62807917a95b89a1242502a460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8a4203b972579a6157469a53a8095b674a537185612421013420, (packedPaletteRows 8 0xbc105e00a290114207920344402028d012)) [(0x0b74286b473598a265a935a0897190847a3194b85621513013420, (packedPaletteRows 13 0x158024a405d0822810530079203c808a240711028842430260a0d024)), (0xb938208747567a69157469a08a503a867a4613855612429013420, (packedPaletteRows 12 0xbd005e402f1017820bc0256008aa0134209a011ca01e0843024))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x8a305918365694ab683408393b56472496a850a121012425630, color 0x35657a316794803b41957294a9b43692b365407101227426310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x893469abb3790276a525b0a87521785b94b173565621316014320, (packedPaletteRows 12 0x8d00462023004d5009a0425009a2409102b86014242a0489012)) [(0x0ba78563387278966b245790482190486931b4585621315014320, (packedPaletteRows 11 0x56802e90174104a044d00aa6015280a9204c808a0a0f042)), (0x968423b5482b170576059876b74a076b137519845612329014320, (packedPaletteRows 10 0x2710158044a4035021a8047202a88224212a0495014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38a4849475301799a207518bb9082a75283b4561123b5024310, exclude, exclude, color 0x268037ba5861b4517ba35ba6384760563a87479014225423810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03b7a59286180464837654a39ab4863b0534a8b22912715075810, (packedPaletteRows 9 0x17a00ac8035080e811728018a054482a208f012)) [(0x316b2843baa594958b5470964650965a88659ab27a21312012340, (packedPaletteRows 11 0x1e080300878029a100d009a5011202b8485c212a0a11042)), (0x0135b7488924aba4827b59404659a07b8587a3926921312017340, (packedPaletteRows 11 0x1e802ea0154201a015cc00e5017108b8814430160853024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a86503497a6364598360964378a14238174959112925428760, exclude, exclude, exclude, color 0x267963b36a7b9a7509146ab5480537137945a75014221421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x61a3843b79570494577046824650896b52785369b921312018340, (packedPaletteRows 11 0x36801b04134201a0144c02a5015240a901444216180f014)) [(0x98750456796a923452b2a645465178360a8167392b31412017350, (packedPaletteRows 14 0x270413804ac0145202284114108a0404502e2215102b8485c142e0297012)), (0x617b86a38905a739575049284659805672578396b721312012340, (packedPaletteRows 8 0x6c405520068055280889024422a1215084))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a4387469960828478934573797390128735656651215013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x27437408a58925278623965aa561a967493147686501318014320,
    color 0x84235091a789a45696736057a256446a923968747a11312028350,
    color 0x5743a48193670835698a0567295a6097882a57649711224024310,
    color 0x83554206a629754a98017346a49974a5873861496912023173520,
    color 0x091a93754a687693563837801a8a628a976427896512421021430,
    color 0x345284656a74069897a2793054a97096a12873565681213013240,
    color 0x81236068537247a89a47698540507965a7495362a521314012380,
    color 0x32a80537798aa34512498649456978361569412764010521283a0,
    color 0x07aa6529279387a545438019937513867394581a6812024143520,
    color 0x61a5949a93574a3248207648465a5186987263957801312025340,
    color 0x3a58402562490a977938219a86867976a50a83575614142012340,
    color 0x789a40299342a736a52458a0516087596a1783596512374014320,
    color 0x0257546034a697981369a15378a4276a836948278a11025325410,
    color 0x06378a3459a60849878a95749467596a012783565621213013240,
    color 0xa257903274a803626975469a382683879a0364758511514014720,
    color 0x39964a62a234250787197028697085961148736565514a3013420,
    color 0x85a43620234778a649877194564609a1812738569a01352152340,
    color 0x6a351036a87987439a02876a465749581534a8299721042125360,
    color 0x8790a59836436562a379504256736475a24371860a11012427390,
    color 0x2a9473834a7805a92650986a46506a95438564976511312024310,
    color 0x768720564389a496543a6598a09a70842932a3573912125018460,
    color 0x1a9732767893485aa648298067564a594832496a6401312012370,
    color 0x911523a47426876949855831a69370516683a7595602428013420,
    color 0x48748039a79598a1540a75345a6257861362a1796912023123840,
    color 0x63789650452376357a098431a9342871587241565014026128730,
    color 0x1568242675a7095a98908a45465096847874a9627431312012350,
    color 0x1340239756086a84a5386a25679798310a5847915621475013420,
    color 0x73941a3879046567438950474655081961685792a521312028340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2120] treecertify1092_2120 (by decide +kernel)

private def treecertify1092_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x96bb845103797384a3270538849a1564727859b41012012425630, (packedPaletteRows 16 0x6e004e080e900d4206a015cc02e500f240782454092da006c20b604530099404a908)) [(0x048b98734a6896b3267115043b954564764259187a12032125630, (packedPaletteRows 18 0x34007808aa4054a02e4051140889044422220930c0a8481b40218410c0875802a8095210e902)), (0x8b9ab7410659948b23a504383689756474725a161012012726530, (packedPaletteRows 22 0x2340118208c015d401a9017420ba081d022e804d280a9203c480e091304236103302258056b0055012a48112114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31992046a4388137b8a92b566b8797ab169467ba5610234024130, (packedPaletteRows 17 0x78087c020d0826501320288a004412a180d04888213c091e028501256402b0815810aa80)) [(0x01b94346a8932504693b7a81b28a98a5b40428a95613621021430, (packedPaletteRows 14 0x1e8213300a9403c440e210f090b82444091e028f01256402b0815810ea80)), (0x01a923b5a4738179b739246b698ab7b015945ba756132a4024130, (packedPaletteRows 13 0x34206a044490264051140388444302a108d04888211404a18110a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5984706b45865829b1257367418b764974a9602210332137850, exclude, exclude, exclude, exclude, exclude, color 0x6a9806a123753798379352875938b98657564a7210112052630, exclude, exclude, exclude, color 0x2a3468b988943a34573a698b3a0b9a6849a6b56110221021430, color 0x081739b3476b8a36739066a28384672b27b9456412189024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x64a5972894533497b58626588194606941236a87a730112012350, (packedPaletteRows 17 0x178208c043d4012840940279802c901e240f10828485c09299010c20a6045b00ad5012a02)) [(0x1a395258472a84696289b938796a5065738467a55640113013420, (packedPaletteRows 21 0x15c001c040e00aa84154107a0414c0264045140288814422e120f048b80a5c048d9016c20b6045b00955016a02)), (0x142a596727ab6834b3788b53398a7065778542a65640112012430, (packedPaletteRows 21 0x15a00bc100e020700535004a101d0226600d24098a04c48262213102284834122e0491014a6401b0825810aa80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41368b4a87937231a2b6968b2780b76323a279645610a14024310, (packedPaletteRows 13 0x98808a405cc02e2801104b881442126028ac8056102b0095500aa02)) [(0x6b970038a36953789426189445635478628165478b12052421390, (packedPaletteRows 18 0x1f4015880ba8055202e8417410ba045d00aa500111058600c242a1087024180a3b08298054a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3542006857407528a7286b646b7a50a61548947121331836520, exclude, color 0x032b86565797843a7932104456937b584892558119062421360, color 0x4653a49783a769a83816927509856732a658456110224024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x286a93b66315947b451759b79a105476b7a3b9545b10223023610 (packedPaletteRows 20 0x8e0016020b00515008a4025082282114088a0154a02a480f202388804411a1808c8046043300a15010a02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x74630031498274a97518261a9b5647ba24569ab123062571430, color 0x34779a38495219a5686982560678a982a347565110524024310, exclude, color 0x326740885466951a951679784a087254a724841120331538260, exclude, color 0x38990064817748257645a769057689a62845724121332536810, exclude, color 0x2895b39a8b681453049ba4571074687314b9a94015223a23150, exclude, exclude, exclude, color 0x7329a8497189a67a531931870863572a837565641042a023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23570328476a6493a8b4ba681985a84796594a825610192012430, (packedPaletteRows 18 0xb10158203a101d040e811340269205c4402209709068243410aa0497014b8092b20158412c08)) [(0xa74893562b6ab9a539821249629b80583764b7685610154014320, (packedPaletteRows 16 0x7e0056082b01158047a401d081e820f40829405c9002209310228601b40119010c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8345039aa78a719271698457265898574a75265110234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17a9270a346457a5b48536b689204856248916ba5b20173618470, (packedPaletteRows 15 0xe080701055003a403d02264805120b88414408e1811090a8121b08298106c02)) [(0x013b5728349635469a2607698478ab67974596a8a821031712530, (packedPaletteRows 17 0xb9001a100d00966017240b9014c5016240b1049860442112048501428095b080d810ac02)), (0xa638160b347496b8945b37278a104857142197b89b10223723460, (packedPaletteRows 16 0xae0056082b00958026a102d041a811124018902c442e048b01256802b08158106c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x068287b4251706a75b74594b92895478039b46585632316014320, (packedPaletteRows 16 0xac1035081a8217280a8904c412e1817090b8420c1206085302478094320058102c02)) [(0xa43b677b28279a87a53829129ab05846791ba3455640113013420, (packedPaletteRows 15 0x46082b00938026a8025080a481320268a034441a210110468811c240d9012c08)), (0x247809382b9a25a91365b4758abb0795a13a95875641321014320, (packedPaletteRows 17 0x158202c045e011a82094084a011ca002280111068483c122e048d01468093b201d8414c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19b2356aa7842395685b8a794972a048376794855630115014320, (packedPaletteRows 13 0x17a00ac400e02268409408b9405c901e4047120088214302a108f042)) [(0xb2984273836b6a95319613b4795a3058276a65b95640154014230, (packedPaletteRows 11 0x5e081f01178048a401508265001104886044241a0903012)), (0x198724a375b46593a83bb46249857038697367b55620112012340, (packedPaletteRows 11 0x560807010f4809a0844a0224811202088224122a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3784076929ab97a4ab4863281b8b8476a415a3b75620113013420, (packedPaletteRows 12 0x3c4056081e8405280890104410a180d09098244c10ae028d012)) [(0x1ab7936232b44875698b27588a204875978954b35650113013420, (packedPaletteRows 11 0x5e80070047480aa1015042a805330098a04c4202208d024)), (0x384108597a42a72695a72738165b7498a6938a455620163013420, (packedPaletteRows 11 0x26800f10178049a103500aa4801104b84254122e0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb96a347ba74228a672825b12567058367416593a5630114014320, (packedPaletteRows 11 0x5e022f00978029a404504268107300088244242a1089012)) [(0x143774a2ba258b9626a957925ba05837669ba3545630114014320, (packedPaletteRows 18 0x2f10038081c013d4012900d402392034809e280f10808823c40a21817090b8424412220855014)), (0xb42a34957286a8256b927a816a905837617a96355630114014320, (packedPaletteRows 14 0x2f40178808c045e012f00494804a0825008e600f28008823c30261213014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9858750a37b41667b917844253706458323ab685ab10221325670, (packedPaletteRows 10 0x2740098089c024e009a8409408b8a01c302e0903012)) [(0x294769b8355346ba8313747465808a796a3761988610221021940, (packedPaletteRows 12 0xbc1016020b0055402a901344802208708478242c10ae0495012)), (0x284b7a36359847a875561463ab507864316439b8b410221021750, (packedPaletteRows 11 0x16020b004b4108a043cc026480110478811c301a0915024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3914720b6a814b85a494a769068547892746a57210332a32810, exclude, exclude, exclude, color 0x6389863a19b78738b47294560793482b47a31b1120162042360, color 0x421034836b35487a937795a89a7548a58417958012052721430, exclude, exclude, exclude, exclude, color 0x80a74a6371595381526a24585604786375b4a4b210243836710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84720a65b99467a174269317ab5b9546734567b15630153013420, (packedPaletteRows 14 0x2340118808c1046022300918022a08144402208509098244c10aa0497014)) [(0x71b8a523579a4869a35906847620674583a649574521321017320, (packedPaletteRows 14 0x2f40018041a104502068057300b9404c900e405511088845441261813048)), (0x19870373462b593918684bb56a8a4b86948ba9615620321014320, (packedPaletteRows 13 0x17808ac023d20268109202688804410a180f090784214122a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0315aa389497987a2671850669a43564778215694712032625130,
    color 0x73843019aa58915356187629478a4379882a94756510225024310,
    color 0x4325901687a47a2a74893596175a35897785692a6510412023410,
    color 0x0327489341585a099a76815aa687229a786765896513421021430,
    color 0x14397873728a36a98a94265359a684657a6259786500112012430,
    color 0x0816a5794731573823a8760a456394678a8236419612052421350,
    color 0x1277945683a248a7986216a68353085a75a437186502951013420,
    color 0x2739858aa79506944564035a64840786539a46788611223023710,
    color 0x31a76148859351a27956279485a607458475938a2809312064310,
    color 0xa29603755134374987417a289458a68a759289544510132062130,
    color 0x138a045372697397264a2856789a395878947a656520114014320,
    color 0x837a016834253669a55847a259774a58245927a69610136024130,
    color 0x1478537294357a6a899268a468909453a8359a645620117014320,
    color 0x62a4013828a33524579678919a57885a634374654910721051320,
    color 0x5a68032a974187953978a612456714a6826837a94210352061350,
    color 0x453a07258296278a697493983a5a3658771a43955610421013420,
    color 0x164307488a92273592725692a68a893745476a986530115014320,
    color 0x24a786903459473957471578a560536489135a866a10221821370,
    color 0x3267197815186aa9832a56845a90584679a637245640312024310,
    color 0x255048a28974397664959803a61947365a4473560712018318520,
    color 0x1779438a6234380794a6269aa825979188a912675601436012430,
    color 0xa680053629845713632947a1546348a767a432899812052174350,
    color 0x2a399270a59785a654018378369435867578a3196014021413520,
    color 0x598a058936756492746475246a348376936a4182a710231021850,
    color 0x2774958513a987938a45065846106745839684576a12312024310,
    color 0x970239a845864249a532762516764a71973648915610583013420,
    color 0x38078483a22a579a234725625a8a49678794561a5610361014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2128] treecertify1092_2128 (by decide +kernel)

private def treecertify1092_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3841945bb7597024a8370b986375b985097267b56012143235140, (packedPaletteRows 15 0x56082290154200a08450086501512048844c302608550242809530411810ca40)) [(0x31925a6b7a44705b96480427196ab425076b5a688012331731540, (packedPaletteRows 12 0x3c0405040a6005202a8a04c482a221510458125c04a18110a40))] [exclude, exclude, exclude, color 0x0617739b9a256045696a478847a34890a849238213132027160, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x40a1b75a4728049893278939378a307aa987260512145235140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x317962a79b5b62a64048719a645750769a625b0412331531240, exclude, exclude, exclude, color 0x356887bba9740952985079418b265076965b2a0412331231540, exclude, exclude, exclude, color 0x15408249596373467962458678547650835a7b8023112712340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5289004765413269a7383975a84657a548495271ba12063134260, (packedPaletteRows 11 0x150826601120208880c300e0256c20b6085b00ad4816a02)) [(0x0a47326919b4967a67ba38157098b809bb5718295612345031240, (packedPaletteRows 17 0x15c00bc0115402a8215408aa0114c0122805120b881243012090d02438095b08158046a02)), (0x1377389bb480845695a3402679687a06529567385642119012340, (packedPaletteRows 15 0xe008e900d40829014448222085102b8605c242a028ec20b6085b00a94814a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a349781979a4b7423814a048780a77521b895621255b031240, color 0x3904028478a4627a94687506595a698a79621a9112337631240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x437188a9b5403b4a29879b7265137a548724a1855601932021430, (packedPaletteRows 13 0x74802a1035021e404d108984834122a049501498091300ad4814a02)) [(0xba20743885a965737ab516423419b564725761486901032421530, (packedPaletteRows 14 0x2f4007808bc015540229015410aa045500a648110c098284c10898410c08)), (0x6297834096a8791ba385038445b9a5647ba148651021012572630, (packedPaletteRows 21 0xda006c1026022f0045480aa1015008e600f20238a054480e2117102984844122a049701296105b02258048a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x791857a62430948a45348a61946767286751956023a12012340, exclude, exclude, exclude, exclude, exclude, color 0x0a45426638704867a63595a8967540935472a27112123035460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3148502bb94a09854597b4812a7945760798a5b26812331032540, (packedPaletteRows 15 0x1e020f00434801a013c80aa28150c0a8283c10a6028cc106604330099480ca02)) [(0x2a756390b8998762450948518537a12676a285437013024143690, (packedPaletteRows 17 0x5808aa8055202a84154106a011cc02e500b240b8605c24260908c10b6043b00ad4814a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa580967495234579767208176349386454869b4121032138570, color 0x836694819b754624550b349948b168a72398102213025153640, color 0x427805798578206a63506293b40874569b418b9121316435720, color 0x687902641a532483b8a911465778462538794a9012073436210, exclude, exclude, exclude, exclude, exclude, exclude, color 0x730b576387658ab45984051a8913678465273a0212024143690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b7648a39253a4a58402476949567756a28379655603112012340, (packedPaletteRows 21 0x17c00ac100e020700575009a405d082e8217408ba0144c0265011110888444410a204f024080a3b08258110a02)) [(0xa6237598b154a9984320846516a7806578376a297914312026310, (packedPaletteRows 19 0x56082b020b500ba401ca012480b10808822c40ae181709048242410a60484c20b6082b02158056a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x673a7463698154558937a2a85607649218a7649101223023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5a423796875087231a2849b065935a6659ab84977b12134014230, (packedPaletteRows 12 0xc202e080ea015480aa0144a02e2049090b8213409198406c08)) [(0x6392a356b750472848a91780459a6838759524967512134016230, (packedPaletteRows 15 0x6100e9009420a9805ca02a2815110a8825440ae1817090b6805b082d8216c08)), (0x9645403635418756258a83a970b671407b47189ba721213023560, (packedPaletteRows 15 0x4f002704138086a1035042e8109120b8842440a21217048880a5b40118414c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x784951663503426b80924783b572b07549a5658121634029130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x021645837b8a25b257376940894ab1068983b6155643915013240, (packedPaletteRows 15 0x5e080a900540269404c8092240f0c0a82844122a0857024a6103b04058114c02)) [(0x1b79203a48707ba59683495679548687038265975642113013240, (packedPaletteRows 17 0x17c00ac100e02070057500aa105d042e811740229804ca00a2805120a8125304298114c02)), (0x01346a25267804349876495bab8419b2a58761a3b921513036240, (packedPaletteRows 12 0xc082e00aa810f1106884344122180f050780a53402d810ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x702324315a4a8b19856079a7b26978a9875348b103125475320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a393b69b4975a725a287150b7193809a154a7b95641235021430, (packedPaletteRows 12 0xae005e021a901540869400c80a220890c068483c090a0250c10)) [(0x071898b4a374b96437a594804925a10a228b3a175623517012340, (packedPaletteRows 14 0x2b020f4806a1055042e501124038a03448262093102b8483409058116c02)), (0x072b169353978a83b5a8537067ab520ab458a7215641428021430, (packedPaletteRows 13 0x158101a804d201e841328039205c80aa220310898481c122d8404c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9782462a7a289359752a183a85964a893754604101043631720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1545283a9286037a3974870945b48697056a75820a63112912340, (packedPaletteRows 10 0xb20038085a402d0212481710868605c12220295012)) [(0x04a427a8b6998b5485963984a07159a60a515b275632113013240, (packedPaletteRows 14 0x2b4005500ba402508128105300a90114480e220709078244c10a2048d014)), (0x12baa236847904b634670984a746b8a7056689325b73112012340, (packedPaletteRows 11 0xe022aa005480b9404c902e4055120a8825440a21813048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64083975b6453157497608139856786584672a0212031218430, exclude, exclude, exclude, exclude, exclude, color 0x3097a81b988b43a24a97052a8b5754764ab9890121032721430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x158b2573924407b83a8908945aba97056a9b58326743112012340, (packedPaletteRows 8 0x2c800e008e8415402994054809e048f014)) [(0x950a2698a2b4053637648b074a65770561836ab2b543112712340, (packedPaletteRows 13 0x13a002c804e102704138101c012d2016820b40249204424220a11014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2867736823590ba799052875460a5b38951b649116312052370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2964801a34b07346a9231b8ab5a68796048b15265631552021430, (packedPaletteRows 12 0xac105e0222a0134809a044d00a2601112078825c121e048f014)) [(0x2a465928b9a60b34386b0a899184a70561ab96828b43112012340, (packedPaletteRows 14 0x17200b5003a102cc016280b11058843c4116204d0c0b84834121e048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3670835ba440625a4b95637215787a606249b9a192123013450, color 0x34b5069b3a4391ab42756a98256a507524b1897012731512430, color 0x6940147675064497a325828a59a8545a28b3787102163532160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3798098b61a1a42945503ab8b7915276484b6379ab25013543210, (packedPaletteRows 8 0x1c2035201e8201300686034242e090b012)) [(0x07a683b968127819455490769b6a5176339a7648b815024543120, (packedPaletteRows 14 0x340058407a041d00aa501524039011450222411108888214300a090b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x34a5a579860893a762038466b145805a7642556121712024730, exclude, exclude, color 0x065752987a16209a7895a9456878902348a7149312361015260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89740694436182a09a8721a869574672489a1a0361032127430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x15652b927408363a870b7a85b8a697056a6395b28793112012340, (packedPaletteRows 13 0x98401c040e0096900b408492054809228090c098482414120915042)) [(0x12098aa944653734767a425957a4b6750b2379a69b03112612340, (packedPaletteRows 15 0xe020700454805a045d00a26001240b901445022241111058844441222057012)), (0x249758b860843734676b725981b4576501523968a603112512340, (packedPaletteRows 7 0x4e801290074204a084ca00248170c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x63880052746a321547a996a45a769941821948637412053138250,
    color 0x2a5533179980a5478a0824697618460579a476858914312026310,
    color 0x47338049a8506179521829a543975388a90a92586511274024130,
    color 0x048925a37262740a8a74a938451467820315a2965663115013240,
    color 0x427a9843967036947a358096a26a7506732187a56511842021340,
    color 0x2381057aa959743686214a827348a56476a584194901032625130,
    color 0x6a38706329a795864508495135872526742765a39a11024143680,
    color 0x063a465849689525719720a41a847574672459a18931032126530,
    color 0x0a4378166792984347933a2086953a78967265a95611552021430,
    color 0x7a8503479369a782614095863a598685a24186575611234024130,
    color 0xa3852096a64758465a0763497928a847a53741289112123073560,
    color 0x08479a9732853a73283a165065317a047125a7485641992021430,
    color 0x492630a8629514789a620839a282459768437465a715013513620,
    color 0x289680747a241538a43907426aa595a79392a6786513618012340,
    color 0x433a05976a97264897630853185a9564786751a4a921012425630,
    color 0x6930238a928a29164545a0788a765576378319460711024543120,
    color 0x297637849a0368946a08297481a57508a1a382966543112012340,
    color 0x294675829a084754789860a571a960a971a876326533112012340,
    color 0x452804258937093a9376673958396a5a750a78245612114014230,
    color 0x43059a783a6249176792768095546865a5962381a012043153240,
    color 0x28896543a573457913a97a817a928407597148a25602661012430,
    color 0x6745289335779604a60a8761a64588a7553184299412321015360,
    color 0x51369a68195a18a78305246989475605743a95687824312024310,
    color 0x32956a298a843664754958a07184987a617a69525603112012340,
    color 0x2503723879086517a48a196779653a8606895a125642431012430,
    color 0x486259287a563939749a47505198470561635a728703112a12340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2180] treecertify1092_2180 (by decide +kernel)

private def treecertify1092_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa375824a651806741465086a76983430875b27549b12132032160, (packedPaletteRows 11 0x5700174015820ac0456010e805720288215c04a58112a40)) [(0x8269708a41b5a24864571760a3926b056a8346757b12331031420, (packedPaletteRows 18 0x23400b8408c1046020a8415408998024a0164813202b8822c3012108b048b8125c05158412c08)), (0x07394a524162870567941b96852793967b5b65375612431031420, (packedPaletteRows 15 0x6012aa011408a9804ca0264055140a8905444222115104b82153080d8110a40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8397b583ab617948b31707659261a63a826589344501225026310, (packedPaletteRows 14 0x230411808aa403ca006480f202589004142e0488c2046045300ad4814a02)) [(0x528a41408a64a82376390576b2687975837156b46031021751320, (packedPaletteRows 16 0x5c202e020a9017408a9801c80ae21090c098422412260290c2096044300a54812a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x438564a9740a9637298a258836922a499a24665101531021430, exclude, color 0x357761542929348948a658b926ab37153867460081021471320, exclude, color 0x7124690539458398405766845794588563194a0231021761320, exclude, exclude, exclude, exclude, color 0xa28675334507428643a578923ab5475357436b8101621061420, exclude, color 0x091478a376279086a346aa819b9a708ba713956431682021340, color 0x23573b694a0514b45a6878971a47656854a9376101223023410, exclude, color 0x483b08349674267580765a249b5b4815b973479231021651320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x876056475183945a4a391b0725694875aa391285b012063231460, (packedPaletteRows 14 0x1f80118207a103d021e8055202a8814c210e0a05048180a5308254816a02)) [(0x3a62578484b0b82558291506b7a9451b74ab76186012336137420, (packedPaletteRows 14 0x270087802aa8055202a84154100920442112085301466104b00a5480aa02)), (0xa630884779537b289475b105256496b281589a435012063231470, (packedPaletteRows 16 0x6e0056802b0815820ac0235202e820d402190144482e2209084b8091b082d8056a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x36406b2a9b52889361b0995aa7514858a14b320412053831460, exclude, color 0x9450678692b3458a8348209561a426348962a20121053136450, exclude, exclude, color 0x6b37510a2b9375a6305869ab1495873b915a480421026461320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x324ab1806a57064945509aba9750754689814ab78921331731420, (packedPaletteRows 13 0x78083c0115200a820540899015c421e180b01266043300994810a02)) [(0x7592a6201a503948abb0759638280b95a38715644512137837120, (packedPaletteRows 14 0x1aa00b4086980344426210d104b828440922029701246044b00a94814a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x724b5568745980b4108743b64a6082598926596121331037240, exclude, exclude, exclude, color 0x68745a752a82474956034185b0475a2368574a9121336036210, exclude, color 0x0147864a583b17b389749258650b84983175b56212953034120, color 0x083772699853a2b56a03659ba9065b65a4829b4112132056130, exclude, color 0x285002337881496a995a769472735a485743647164021615320, exclude, exclude, color 0x4789041a562a357369063a717062359532a6456121974034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b2a881029b5947a8906579752a364ab819a76846031021471320, (packedPaletteRows 17 0x17c004c1026022ea00f420ba085d022e8055300592044420a180708458211c0915810aa02)) [(0x927361308945b7ba47056874689a346976b159344021021851320, (packedPaletteRows 15 0x4e800a90174202a041ca02e241510488422c121a0857024a80a53081d804aa02)), (0x713b44802a863b584305678a2943654a89b751a4a021021671320, (packedPaletteRows 16 0x7d002e081f010f8049c014d00ae601320268601c211a090d04298094b080d804aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086b15499572750864b25964a378948729031b687921331031250, (packedPaletteRows 12 0xac0445082a8117280b92054421210950486812534029840cc08)) [(0x018b974a865351b9a63875604291a640358275645931227027310, (packedPaletteRows 14 0x2b0403420998044a00e281312098884c412620510c0482454092d8410c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb53502a2959673861b70781a936b879b5245678123041612530, exclude, color 0x087952b87916874a46160631492706893485749521335032810, exclude, color 0x7956089635724b86704168674993b528235874a142031231560, color 0x0895aa2b8614974966b205349b27048936b5449121336032810, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x489a751b34610896a805672a6956039585238a64b831224024310, (packedPaletteRows 14 0x13200f5008a043cc02a500b20278903c421e208f10218243b081d810ec02)) [(0x234840b667b9187518a8901927b07396bb897a245631a24024310, (packedPaletteRows 8 0x2c025e008e90074203a0134302da00ac20)), (0x4a66957bb45108391a0567729155037682a378648731224024310, (packedPaletteRows 16 0x4c8055202a8215408998034a026281311098824c40ae181708458124308198116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9328197a92ab34ab46067557b29b543986315a744601021751320, (packedPaletteRows 15 0x4e008e840b408894044901a405710428603c211a0855024b80a2308218110c02)) [(0x0326b684b18a0397b17a82a5176493a802378ab45641552024310, (packedPaletteRows 13 0x158088a401d081a500324069014c482e2217108b8823c141e0284c20)), (0x083b17793489ba97b324a565a87390857a25793b5641281021340, (packedPaletteRows 13 0x1840ac010d401a8111402b94054809a2103102486024122d8414c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56934a89a76963a057847162239746827653474101025a25310, exclude, exclude, exclude, exclude, exclude, color 0x0223a67348a05974876a5697195a20735962a56841358021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a38251663456108137886477489a473a6097a43b921992072580, (packedPaletteRows 7 0x55082a820724028882c30160843024)) [(0x0678153b58336a8494a7a705b3542276a8b46ab88921021421650, (packedPaletteRows 15 0x6802f01035006a4035082e810b28079203c80a6240310238281c10a60489012)), (0x06b84516374965b874b954308397227096a17849a921321021650, (packedPaletteRows 9 0x17a006a402d0422810728099205c80922109104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x068754a98362414a643715328a789620a427829312551018630, exclude, exclude, exclude, color 0x09851564865094387354aa43922738501983779621421021860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46981746ba5297088b1a0756ab1309768759b8a45621524024310, (packedPaletteRows 11 0x1e011a90114206a010cc0265007104b8601c210a0847024)) [(0x5a197610b3723b48947b08564813b946767583948021025425310, (packedPaletteRows 10 0x2aa0154809a1055041a804d20278a03c420a0847024)), (0x861aa6735a9407939314085671a3906572736854b451228028310, (packedPaletteRows 10 0xb004d42059400c902a2415110a8825440921809048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b96136a67b3b24945540778395257368a917b628721031521640, (packedPaletteRows 7 0x6802b0057410ba0455008e084b012)) [(0x249384b6b3830519a905761965776053865973845871224024310, (packedPaletteRows 11 0x16020b00515004a400d022e501112088845c301e1095024)), (0x63a0471b75898124ba08561498b236b475b679348921035435210, (packedPaletteRows 12 0x6d00360217004f4803a0454a026481520208883c300a1093050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0752984a393ba549b827023ba848052ba582965141931021430, color 0x31a49408627a81bb6085648973b4a7673982450221036734210, exclude, exclude, exclude, color 0xb16707a26b39a960857743963a24b656921b4a9421031431270, exclude, exclude, exclude, color 0x368a358770a8345a9028416505796827a549696121432021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x795310ba92473839680756a68454a935865187a48021021461320, (packedPaletteRows 15 0x3e081f010f804ba401d082682134089a012ca01a4055108286024210a0909024)) [(0x95361043724876a3790865b864985394767b58347021021451320, (packedPaletteRows 13 0x13a00ac105e0227004b4205a0454482e2103102286044210a0911024)), (0x316a80a8b9674248b3076524698b7546875a81345021021471320, (packedPaletteRows 12 0x3d004e100f008d28099203480ae20930c0a8424c14260857014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x47107506846352a659934a2981768a52735947868a12013234510,
    color 0x0769743a5843258a8946a29023a56480625a52486511931021430,
    color 0x824353a0796598249a340576a2157657867819344011024781320,
    color 0x4795304882a12637a689067575a9a165835a76846821024154320,
    color 0x41265397349208a7795869a87468a562797836525601341021340,
    color 0x294470196a88a372850765a582653476876358141931021654320,
    color 0x624870199a5247453705687a8255346a71873564a931021681320,
    color 0x015a7839498291a383465607a68146247a8725849431025725310,
    color 0x01344856a69918759a98706279a8a0764274835a5631225024310,
    color 0x578604a95397241a96a2588237a431687974a8166021035135420,
    color 0x06348a9833970aa5794578729618a476027483595611225024310,
    color 0x5689605a9a57123828790974378294a875337456a412016316520,
    color 0x0a63129775847a83893557064693549a8a81932496210214a1370,
    color 0x097513a936a2a654987470a42896709a5821367a5641321021340,
    color 0x4893a04867a02519537a968a9672758a039267855611324024310,
    color 0x360850976a512479a185a34a869914526243586967120432381a0,
    color 0x4253099482743a89a70865a6529684357357a8647a11021651320,
    color 0x264509a735650384a78473699a4378457909826563121120128a0,
    color 0x5a974310836143a978690756a92876748359a7246021025425310,
    color 0x37052a4951443a1986937605a589473a86953824a012016267310,
    color 0x377a0526a646489154548a489a583796126851379012032132640,
    color 0x43153789893407a81606582a7195046377256a349461228025310,
    color 0x7298104832968754390675865246749a81597634a031021451320,
    color 0x1207a935a807396971a962784519a873023864a75641682024310,
    color 0x3643a97481075a5718057625619a90568923a6846a81224024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2192] treecertify1092_2192 (by decide +kernel)

private def treecertify1092_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x02413485a96670b57998574337629796580839565612124034120, (packedPaletteRows 13 0x17820aa405d08065011202b89054241e1091042b8125308298214c08)) [(0x0a42786b416b9078291395b63954795276a6b3a75612341031240, (packedPaletteRows 17 0x15c000c08060122a0154807a10550222600520288a03c4822221110888824c212e0910c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02434877a80b519987a4b3792aa9b1808b97356112324034120, exclude, exclude, color 0x194373932aa6084a6208497985a40a583673556625112012340, exclude, color 0x3765062951a477ab49a7084156109a252a95b56412337031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1983a438256675a769024789b976a873575a92365604112012340, (packedPaletteRows 17 0x7a001c040e008a901740849801ca012240910808285c12220490c202608430221804aa02)) [(0x345296b8834b749b87046379a79567518127695b5601253023140, (packedPaletteRows 17 0x158083c012508128103402b9200c809a2415108188104142a091302486105304298054a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07284394a5275a9583b689517a6870378a495561a1423023410, exclude, color 0x4a725168374569203684919546764562489579b301213057210, exclude, exclude, exclude, exclude, exclude, exclude, color 0x058779146a290a8469386923a739706a2384556141826023410, exclude, exclude, color 0x85592397047a27663495897a46469a246835776101213083210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0923683b78958a63a92840a7456a97386b76a2391514112062340, (packedPaletteRows 17 0x1804bc013d2026811740279402c9016281110228482c14160857012a6105b041d804ea02)) [(0x02314b9884b9a065a7487593a8b796a80371548a5621523034120, (packedPaletteRows 17 0x175002a403508066013240b8905c442e209710278424c1226084901436105b042d804ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x014a8205ab354759b9b3a87456a8792537981b9212043831240, exclude, exclude, exclude, exclude, exclude, color 0x03841b778b9a0394a7895b18459280a8924b356221713032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42367184379ba7954b8a52a2b96085427795234b5601913023410, (packedPaletteRows 11 0x560206a00d30069405c901a404310838484414220256c08)) [(0x429651a7378b499a548357a315207348272436895601619023410, (packedPaletteRows 12 0x2a1045041a5017240b8a05c142a0917042b61043022d8044a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4312a54561ab9829b7b9596a32098b71b297865103435021430, color 0x864b5922b7048178a426739ab62a9ba37615856701338032140, exclude, color 0x24378a996aa46b835b86ab8909485684963ba56101223023410, exclude, exclude, exclude, exclude, exclude, color 0x6302286a634879a21b982784a9379b8a4536789101041743620, color 0x29066a838aab79763726854683174a483721bb1104012492360, exclude, exclude, color 0x38067a5458169382453b174a472658845a6b7a5102013234610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb5805728614160a94706a53a49894a76883614722012332734150, (packedPaletteRows 16 0xbe005e802f02178089c025e0096a00b4805a102d021e2113084980a5302198052a02)) [(0x387257b9b67560150a46534695898146ba9348b16021283134250, (packedPaletteRows 19 0x2602229001410aa0114a00a404f140788824421e208f10298425410a6048101446083b021d8048a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0973851a2a8746b34246803a146396849ab539b7a921217078210, (packedPaletteRows 17 0x178200c024d0826820b40239205c482221111024848342116084d02448092b401d8416c08)) [(0x0148936135a467758a28756067a48a90763b385a5621245023140, (packedPaletteRows 17 0x158049a800d0806805330039404c5026241311098844c40ae0857012b6805b082d8214c08)), (0x067915042435a38492768b504319ba86b39b378a3921217587210, (packedPaletteRows 16 0xc0235201a840d4086a014ca02648151047848542112090b042a8125340298414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa38791b6446084a760b48a279a8098a1712786535651223023140, (packedPaletteRows 16 0x3e0056008ea00748079403c9006405314098904c4426205708448243405118416c10)) [(0x0937158aba27658938207bb713829837a4273a655641415023410, (packedPaletteRows 15 0x5e020300934806a104d04268113402894054901a2417108a82414092d8416c02))] [exclude, color 0x09818ba37256579273a80a39380925435a78956241417023410, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x083726793604598286947974589860a21869556141532032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b982516a9443a536476a03984396173698378b469215120725a0, (packedPaletteRows 11 0x6012ea017480ba103d04228115280990114441e0a11048)) [(0x05a7458396b69bb41a86713073b6228075a3875b1921321028560, (packedPaletteRows 17 0x15a00bc102540169009300a94034902a40491404888244212208910288484c211e0917024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x64b803a395745450a76488764225786157863ab121023123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b8415a9987268492b6293a0769370658a85347b5631412023410, (packedPaletteRows 9 0x158021a805d201a821520218841c210a084d012)) [(0x62098267b94184a5395480a745638a5699a763527013012512340, (packedPaletteRows 10 0x1b0205480aa105ca022241110888815c242e1083042)), (0x790469278461845ba3a280954563685972563a7bba13012512340, (packedPaletteRows 9 0x1a007c104d009a240d110a8485414060855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x012767a9837b0a438659b4ab15872083b942749521416026810, exclude, exclude, exclude, color 0x5237098a754b9879842b045604a93782b93757b113512042310, exclude, color 0xa3b09a8673627948362917b9947b1018493ab564128a6013420, exclude, color 0x0a86326b93254976580abb9a8749a343ba58939121526086120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b714984ba29069753b8a9317875a9b0a8543b75621412023410, (packedPaletteRows 10 0x2f40158026a1055009a2407090784214109a0487014)) [(0x289410a37950654927b8a2651baa79350385a4b75631412023410, (packedPaletteRows 12 0xac0216009e90114206a043ca026481320268845c242a0497014)), (0x076448538a9927a5811650b31983907282738a595621475023410, (packedPaletteRows 13 0x15820bc043d021a500d240690124482e210910238425c122a0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b916a738526485437095741985a86929532b78ab21013423610, (packedPaletteRows 10 0x3400f8086a015ca02e480909028244c10920289012)) [(0x7ab9381059746589203469146a8637b5895ba6270621012423510, (packedPaletteRows 11 0x5e801f010b480aa081cc016501724038841c4092084d024)), (0x5434901a835264a8098675639787a54931b59372b621012723480, (packedPaletteRows 7 0x2e021f008d4084a0144a026280f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x31b8097972468a45963476731b437a7b5962806221015453210, exclude, color 0xba5847964742691968515ba8278951365a27b7a021046153240, color 0x503985b46aa04639ab7271369603588235694b0141224823510, exclude, color 0xb5660958640744a35b198291759a856024367741812230236b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07854a358692b39a67062537430658976385256141219023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0172358b9247b56998305667918a9648243268975641513023410, (packedPaletteRows 10 0x2f04018048a403ca02e2415104a84214122a0495014)) [(0x02a3916a5470b5787863b23785689b310123b7855641542023140, (packedPaletteRows 17 0x15a00bc101508068053300694054902a405314098904c442621131027848342112090f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x746679b8390ab98096278456801a3b28a3974ba131412042360, color 0x0a2173b5980b5a8938b871a2489a20738b54a56241513023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2739865a5a40388a1734609747935a04758947656511226024130,
    color 0x74534a3196786968a5a09854238479a1612786535601225023140,
    color 0x04772394a599a8246538a7605866a04958935a425611213023410,
    color 0x03297368a74460849785692a1977549a06945a235611823023410,
    color 0x2a39769567a860450543975a14970a568396475a4811223023610,
    color 0x813646474985a5793068549285759168727513697a01223023140,
    color 0x0943a86935884075a14935a6278491a3980217585661225023140,
    color 0x932804a9687615678751307315aa089462a4638956417a2023410,
    color 0x48369047559a6528097246a261738567117956387a21034134520,
    color 0x3295a84560a767a4701389a8796820a96943862a5611423023410,
    color 0x9a3825465924a0726a07218986592a08496473656311741075a20,
    color 0x0897793a4a5285a476836190a8732075a65234a75611426023410,
    color 0x0884794347529a9a512035a396737594a65378495611662023410,
    color 0x47287341a370a928306a9785a626908429a245685611553023410,
    color 0x360125976a545736897043482a76a8541945816a7012023431520,
    color 0x374845a8906a72698023692597869048a9a328455611513023410,
    color 0x5849762a347853659827605a947560a9634a8493a312112017850,
    color 0x837a25a49566873846427089a168597a519253a65604112012340,
    color 0x4668205a394754a4730519a827387156393876a45912029381620,
    color 0x6372149634584095872876a915727a84948793255601513023410,
    color 0x4759932089a67554063a582867aa481673a861497012023163420,
    color 0x1778543a94676a89239850a2618893746943a6575601215023410,
    color 0x631596375780a85407a864294a5807a1992873655641223023140,
    color 0x561a634a79406354048297a815680769a37489a67921312082310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2240] treecertify1092_2240 (by decide +kernel)

private def treecertify1092_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x025a8a6341b10a796bb2398698b354756106472a5631852024130, (packedPaletteRows 13 0x178102a104d0222600f12048825c14260909014b8092b20258416c08)) [(0x07383a5145ab96a5b6286490972ba690b254865a5621134024130, (packedPaletteRows 18 0x2b040f5007a403d081e82134084a0144c006500714038845c142e085502428091b202d8406c08))] [exclude, color 0x01a643b57687337899810726594809562586756341221021430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x317238985787a698a2a1975963409675a695756041231021430, exclude, exclude, color 0xa6483b73b190615260754983987b20947b97256421136024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x318a0b88a901272567b75a9664298596b10479a87621337034120, (packedPaletteRows 11 0x5e040f01034804a01248096208b084b8282404a18408c08)) [(0x6a358244107956945b1076922867b3907687b635ba21431031420, (packedPaletteRows 12 0x8a805520268415410aa045500a2600f20288a04448158406c08)), (0x427ba4789938b6156209a8b27836a309a766ba745621134034120, (packedPaletteRows 13 0x114802a044c901a405512008884421020a1304898212b081d8210c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5489581680465a97476308949b0374523257467221116032580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x483a059a364692b57534987310b83106782298a55621465021430, (packedPaletteRows 8 0x7c1045201e2413090a84234121a0853014)) [(0x0b2883b134556498349a65a290a5b470263963a87921119062450, (packedPaletteRows 9 0x11500ba405d082e821740229014448222109104)), (0x483ba646871b950373580513b69b71075b82b7895621426021430, (packedPaletteRows 10 0x131009820aa8054c02a2815120a8884c422a2085042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a8349845b703b915428a9578995ba802958b56131234024130, color 0x07896234a6b4854ab2598a08a7470263b5a9419621115052680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4917384a83503954294a6017b5198807b5975b285621a32021430, (packedPaletteRows 15 0x56202f01098049a405d021e805528068881c421a120d050b82444091a028d012)) [(0x0475698a46332a49b957158098a36270546824595631821021430, (packedPaletteRows 11 0x56202f041742069803ca01e480f20268900c242a1097024)), (0x01b474895b3a875437a68a10625b349085727ab55631221021430, (packedPaletteRows 12 0xbd00561026900d40899401c481e21130c098483412120491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x049776453a8261071a35789484935a8945068a92b921362028170, (packedPaletteRows 9 0x158045a40250096500f12078840c092a0287012)) [(0x96a538443510b85a17b0467228793740b588b2755621136024130, (packedPaletteRows 11 0x4e802710138409c083e010ea00d4806a0154c02a4057110)), (0x38a40a548312573617b7985079548609754948a25621132024130, (packedPaletteRows 15 0x56802f0207808ba083d022a5013202b88834412e1217050982134091a0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a72ab1493508b9543015a765382087539763a85621421031420, (packedPaletteRows 11 0x56802f04114207a014c9026280d10898603412260857024)) [(0x3a8769491205a715380487a3b95287805a94ba955621123034120, (packedPaletteRows 14 0x2f010d500aa0425009a6011280890134501a240d110688434412e090f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3982a54784209a9760756658b707485976a5856121331031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x482256963713a68519a5704a89985377985a98265601134024130,
    color 0x89a4058a6153276867841570949655372a6736920421031231a80,
    color 0x46275791348804a938a571a3a93872a479898a255601521021430,
    color 0x64283571794305628aa560875984a04857373a949a21192034160,
    color 0x324a734187621995866098a7495a38a94157a9825601632024130,
    color 0x694708a3a69a354745a7802951587321258975647921034128630,
    color 0x085876314967033a79a32489693859257804a9875621154024130,
    color 0x07293a5862378a9a36654039a784584952a49a625611186024130,
    color 0x07933951a3a6876459178a30a82798206792a8565641421021430,
    color 0x95700a843651734864853a7916a8932527918654862102412a530,
    color 0x0738497941aa3687793a15a380a65820569684275621421021430,
    color 0x0598a9434a773589498773802a3568205a967a255611421021430,
    color 0x073843a84a523601a675983a69857927680a27865611524024130,
    color 0x2a69a434a031579856357089873967085164958a5611224024130,
    color 0x0984693153a2586579182760a7389720485257495641631021430,
    color 0x7a83435941612a68a7693940a565283a518289765601924024130,
    color 0x479a8207684136a26853053718a9459634a36754a421028157620,
    color 0x137847a97a33a60469486318a28698496a72947a5601221021430,
    color 0x3687589235405349a660478174936a80739916834912251017250,
    color 0x1a83479945713aa936354a686895272018928a975601624024130,
    color 0x34a74712893604791620a891859a7089743683a75612552032410,
    color 0x32a78139770a68978528a045654390945a7856295641132024130,
    color 0x3267a136828605973870834985a93095762a59765641154024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2306] treecertify1092_2306 (by decide +kernel)

private def treecertify1092_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x149575663b40672934a9b56a739874a2574a3b498a20113015260, (packedPaletteRows 10 0x2f020380838903c408a108105028125c052d900ec08)) [(0xa3658b67b2403745687545823921578964a14367b720113012650, (packedPaletteRows 15 0x57002b1015840ac1026042b0107420898044409e108105098124b20258412c08))] [exclude, color 0x17648732abb9867a863098a87b24269b92a165643031a012340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4236433815059747295a7869295b97318b93556110642021340, color 0x63a5571974206a5934149a3a784948577298585012123037160, exclude, color 0x3265766b348727a4b10a87987b4a4a5b98ab3a4012123013670, color 0x2497a86482849a5760a13768135a3a159527856130246013240, color 0x52a7866b0453849616872a9b7956928585974ab120134042160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97486a72783046a25915639848957351ab3128575610246013240, (packedPaletteRows 15 0x560827004f420ba015c809a240d10208285c10ae0248c80b6105b042d8106c02)) [(0x9a4b857327a046279a1563984a16765177b3825a5610243013240, (packedPaletteRows 15 0x1e202701138028a805cc02e5011120888404141a048301246404308218106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x67244535b617884a678a2ba584579b2817396ab031612025340, exclude, color 0x1374b52567193240659485b179b9677496253a9620413037210, exclude, exclude, exclude, exclude, color 0x52769a36a902798414307184562869a97234687110553643210, exclude, exclude, color 0x23956a46475674b05913839846a7947854396b6110225023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36152871904618a57976543989467478ab734a589820213053210, (packedPaletteRows 16 0xac105e009a900d4206a015c808a2405102484204142e0849024b8095b082d8202c08)) [(0x36a5296a8497ab86270b3892917b8769a18b4367b720113013620, (packedPaletteRows 15 0x261016600b240590124500a21090c0784204141209110244610230411810ac02)), (0xa7951573b03685b7899643a162149495725346788b10223024510, (packedPaletteRows 15 0x57002b0815820ac0456009e900d40818902421020a1702498094308118212c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2557a703645794884369747829945a369458168110223031570, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x738a28ba4234365769a70274891846a9685b7a865650112012340, (packedPaletteRows 10 0x701075003a1024900a2055090984204142e0857012)) [(0xa2b24b534766748575620347899156a89b517a265680113013240, (packedPaletteRows 14 0x2b4015880ac1056042701054809a045ca02e481720248902442020a0f024)), (0x85ba2719b287493a639809354816892a571374564510623061720, (packedPaletteRows 11 0x3e1016840b408b9805c902e404f0c0984204142a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x198532b42726527a50347897a598a98539a7656480113013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1865a2b275448a7b3ba6027489b5696757ab38565640112012340, (packedPaletteRows 10 0xf04038023a103c808e2415110a8844c21020a07024)) [(0x8ab396424577583649350247891b4697531b52a65670112012340, (packedPaletteRows 15 0x5e802304118029a8015202a841541099805ca02e4813108988104141e084d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x73636824571569a830247891a8a965851923656490712012340, exclude, exclude, exclude, exclude, color 0x9657b3a36447a653b7502847919bb9a517a3656240112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4717398234609a47ab87b6988a6b1986768a92315620b42012340, (packedPaletteRows 12 0x1d0026020ea00f4087a011cc00e241709008283410a60497012)) [(0xa957234618935897735807461975a4368b8a314584201120a2370, (packedPaletteRows 14 0x2b400d880ac105e009a90134209a012ca02e404510208285c10920497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3256684753047b698b7a582b488b67728135665110342021340, color 0x49218465488096339152a7829ba9481756b4956032775012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29681b75b8975a46450a6918b9a613764a73b8958610225023710, (packedPaletteRows 10 0xb01058025a400cc01a4055102384204142e0907014)) [(0x20a873b95431674a45638a10ba615376557a68b48410224523710, (packedPaletteRows 13 0x138802c0416009ea013480ba044ca006480f12068884c301a1213084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3471798a53ab247980795b84b9517228ab35165120348021340, exclude, exclude, color 0x835998b3877b1451453692a615756095b4728ab012423043710, exclude, exclude, exclude, exclude, color 0x4a989065b42673135703495584799a68ab6820b121012824650, exclude, color 0x31a297643207839a88a7292a618a3979834a156410664014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25859ba36170357ba8039148b83744756a98b5676a10221729530, (packedPaletteRows 10 0xb01058020a084cc00e5013108b8240c10920495012)) [(0x97b8a392681a5442b60347891784669853b152765650213013240, (packedPaletteRows 15 0x2608270113802aa803d082e6005280b92044502a2415110a8845440820a11042)), (0x1b8a2a49663754a4780247894716a7ab53825b165650812012340, (packedPaletteRows 8 0xba085d020e805328039011c409e1081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x4215647379aa2984837909a51785696587a613526510342021340,
    shareMany (0x135988a2463b36758a4b278067b54a73579253865640112012340, (packedPaletteRows 6 0x2f08038081c014ca026480f202)) [(0xa36532824599b45678932780b149887b61986b356540112012340, (packedPaletteRows 9 0x15c00ad0056202b080f820ac0456008e9017408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x237756a53490864145a187699a187476586945a36910223023410,
    color 0xa56823739841a69826034879741952a561796a856540713013240,
    color 0x3785596913402746694184a359275a848a6a6857a610123023190,
    color 0x1732249358a9a7689507a648a418686799a687135640213013240,
    color 0x79353862401745a81584617946728586a29547636a10223093510,
    color 0x93a682467438658759024789a194779a618732a56550112012340,
    color 0x2956748382405926478a610398a45939a54376458a10721351720,
    color 0x2843a58352a0192679a3670498465948a86459725a10312674310,
    color 0x174a0292843708a565939876a36798670925764a5634112012430,
    color 0x230134856a47a69845978610896a147636893745a510225723410,
    color 0x894564a363a085763501a349276945746a2591689410221821530,
    color 0x12572345646a82786a034789a976589562a893756590113013240,
    color 0x72a505358692419a6984301a764a9239418376548617026417520,
    color 0x5998027268a374814a39807146465671975634a2a413052152380,
    color 0x23a949394866740a386aa7287146983761a528395602115012340,
    color 0x796431846350a7585483a691a287957642569a479710223023510,
    color 0x78a942824365379a56024789679a4897535179865610612012340,
    color 0x8697a5346048632a7163275959a87473a75914283810142025160,
    color 0x937262865a083737546270a419485036881a79655645112012340,
    color 0x89a363a256842727950374899568a76a5128a7565640113013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2308] treecertify1092_2308 (by decide +kernel)

private def treecertify1092_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a4435bb5982870462878714a597a1987507ba925631392021340, (packedPaletteRows 10 0x2b80178806a101c482e181709018423409220244c20)) [(0x437ba46785985a0469a8201567986039178167395621245021340, (packedPaletteRows 16 0x3a801d200e8413408b9803ca0224815110a8825440a6091104268125b20258416c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa2356738a45624795197368b878047656584a7b012123013420, exclude, exclude, exclude, color 0x62049658313458725a77a5062a46873a615a8b0131042721340, exclude, color 0x09534a84a1468956258869078aa50691165279a231342021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x015874634a9ba16935927056a694796ba28973545631215024310, (packedPaletteRows 14 0x30091300894014809e280f120b8601c212e0a17048b82153202d8210c02)) [(0x0b5474a148b609a93592785a86737ba8628973545631219024310, (packedPaletteRows 18 0x2f80158200c080601069015420ba085d022e804520268a03c482622030c0384244121a0854c02))] [exclude, exclude, color 0x026a374785792b615a09884a9483a7387951456132521014320, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x238318a5b03a54b4025b77b907a938397b28a56941512042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0935249a73860179a56758494658475601584673b621213034290, (packedPaletteRows 12 0x9a404d02068045120288154301a121108488121b082d8216c02)) [(0x064a286194795883ba783950b56390651951b7365621248031240, (packedPaletteRows 14 0x1a840f410a9205480922805120288124301e1209048780a5b08298214c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6145877b30651a73989428a949285693246a525021713034710, exclude, exclude, exclude, exclude, color 0x39b5a11672b69285704834a9ba6549253b7a680021813635210, exclude, exclude, exclude, exclude, exclude, color 0x4657a7396048a4670396868a08497a23a487197112223031460, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a47189239595834845a763510b4a580a943a42969127210718b0, (packedPaletteRows 7 0x15202a82174083901142126090f012)) [(0x019768ab341756b884a536705a462287a31a843b5921025321860, (packedPaletteRows 13 0x1a00bc405d2026601328099204c809a240711078605c2112090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6354482397b98a98b8062454567835699653715021112062340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0879b5a3614690746654391b822874907345839121326028710, exclude, color 0x857aa2131a40539860457b646890364a765b265231712042310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5168350b4817ab63a6340a7946593ba712b739868021052421350, (packedPaletteRows 14 0x17100f8409c025d202a840340269403c901e2817090984224120a0853024)) [(0x0ba37a895313894a475b85b029719083a628b3515641225021340, (packedPaletteRows 12 0xad003d402e810d402798034809e220f10468814c241a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x038675798193a04a4b8a75a1a86590259748347112223035910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06a895383151648ab435407278957648924a67584921312027610, (packedPaletteRows 11 0x56800308018049a8035201e811330098904c40960487012)) [(0x09b7568741315a76a3263480673380567835692a4921412028510, (packedPaletteRows 11 0x5e802690134109a044500966017280b9205c80962415024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x068795a42325147566480986180597735689149312324018520, exclude, color 0x387a32ab756824525a63995a5874601796a58b9021113083720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a3a93bb818506837620675b78a0527b86752a345621416042310, (packedPaletteRows 14 0x1340098209a8055082a821330039404c5022241311098824c4086180f048)) [(0x2b659243a078395b87a0962446583069b79a3b651641112052340, (packedPaletteRows 15 0x56042300858025a105d021e805330079015444222091084a8282c0922028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x493a578871310659295a2a486873a958778423a95601214024310,
    color 0xa3780575812254694961204a9834386a976a54180912031638520,
    color 0x297a643842538739a76085a44565a83697869a521501112062340,
    color 0x324a9687816027a487956970a8456a07961583925611342021340,
    color 0x0a3946334567592a7882197078695786a6892a345611254024310,
    color 0x01546958782a49a7832948a04657a06959328a615631362021340,
    color 0x729a315833450aa24808194265980593a93a16855641662021340,
    color 0x04a952446a221583857362908738978a943376459a17016316420,
    color 0x57800a936474267969847a385159458161354689a821023123470,
    color 0xa7058a9369862347738540194659874a5195738a5021062421360,
    color 0x0728496841913506a5a268597a8953a806983a745631214024310,
    color 0x426076837315945843267058987a946738754a290a15012326410,
    color 0x245a3935687064687910258a4657681593587216a901342172340,
    color 0x45587a923849015aa4130634786948709517a8393912223017540,
    color 0x79a73469315283046a851258794679876852976a5601a42021340,
    color 0x298a743435662457948aa819a7815086737196a25601352021340,
    color 0x25a7649539446302a3703a6937a08579494657818912126017520,
    color 0xa73498a2a3783979455260844566875a986952a71501112062340,
    color 0x2483476526890497a5703985367098736a5971325612145032140,
    color 0x8235913a5602a7a798287095769097624954768a564131a024310,
    color 0x756591368092758793902841a8628075a327a4855641364024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2312] treecertify1092_2312 (by decide +kernel)

private def treecertify1092_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2657b854a7331806a93489571827907298a916525643416012430, (packedPaletteRows 18 0xb1001804ba8035081a8217300b8a054482e2117104988144240e09010148809532015840ac08)) [(0x04558a62b9434705a8671876967387a934063594b712132012580, (packedPaletteRows 8 0x3c204e0212a0054804a0444c025900ac20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x179248843635935869628a7236087a456597156420179012430, color 0x2a478b5339814981347658b9425197b8b25a303170023527140, exclude, color 0x854243a428517636978387993b7876ab4254607120051612430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a5928b689a047b967732581ba63764ab13475865620115013420, (packedPaletteRows 15 0x57001304055007a085500a6600d280990114480a210710438422b20158416c08)) [(0x3716924879b056b9a8a841254b848756914583765620351014320, (packedPaletteRows 16 0x3c401e081e840f4107a0434c0262813108988154242a0a17024a80a5404858416c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a569437a36b2812758856a906843998b352a49110562027310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96a53577b07618a496813412749b5897623849574b10223023510, (packedPaletteRows 12 0x6e001d401a900d4086a0154482e2095024b80a2308298106c02)) [(0x4b952563710746a58101487b4a98a05b792347566713223093510, (packedPaletteRows 15 0x2608130097500ba4055082e82174029901144222209108418244c0499840cc08)), (0xab851379404683471a37598b951754b9a235497b6910223025410, (packedPaletteRows 10 0x2b8015840ac041600aea0174207842330819810cc02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78042916875158729348563aba26346315836547a910027346120, (packedPaletteRows 8 0x7c105e02168211408b8845c12260489014)) [(0x2608a2487451573243795896b6589947653365477910021318420, (packedPaletteRows 13 0x58086a8035082e8115300a8a054482a2115104a8814421060a17048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4ba7a3185452863374ba3b7637898647a254605210051621430, color 0x42817aab362345698861bb582a6398ba374659a010521451320, color 0x4a3698a756278876228599541a78a9513754609110046541720, exclude, exclude, exclude, exclude, color 0x4530a85690138a956843b2639ab85930374566a121624024510, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb813598653792634a72476a846534786128b91a40610052421350, (packedPaletteRows 15 0x5e802f1013840ac105e0116a0114207a080ca02a24130c078284c120e0485012)) [(0x5706b5a39a16234793b78249465143ba72a97186a710052421350, (packedPaletteRows 12 0x5c401d20228217300b8a04c482e211710268604424260483014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8a973223482576a983759196046958916548a56450113013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4697b368a2302156742ab738ba91387b6a57b9815610485013420, (packedPaletteRows 11 0x26801310098028a4035021a8053280a9015c501e2415042)) [(0x3608a81549b729b14513a5b5a7829486797253488a10023423910, (packedPaletteRows 15 0x1e202f010d5005a4035041a810d402a9803c902a2815120a8824c409e180b084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27049a637183744985865256b1ab5867a672845ba310012526710, (packedPaletteRows 12 0x2c105e0126a00942099804c5026211310498811c240e1089024)) [(0x2608457361b594ba23a75279b1a54a76b97a4b868510012327410, (packedPaletteRows 11 0x160092a00d4089a014c809224070c038481c21160493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2741a537964a5344967b649a637598975a3b15a010221621340, color 0xa39974537644892185287b5974b653654318706210061531420, exclude, exclude, exclude, color 0x50a1343598764624973849514976857659824a7210012825610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x42a5683376101849947152983a6a3946882945a365105a2023410,
    color 0x08735962317146795a468016487a8054964283959a52312042310,
    color 0x36955367624047259a78483621498827a498a497a710123013560,
    color 0x42a75837354298a91686a59132606a98338964a16510425013420,
    color 0x761645734248658293376995a83a897415a841720910052321460,
    color 0x138717359045919a464268659a7a9823782765395620614042310,
    color 0x7a04468825731526589368a9267a89574a336547a910021317420,
    color 0x2a8552938576134a763aa69846593864749863720710012412350,
    color 0x2aa9984372551728756346687a904568743987a58610321014320,
    color 0x3a0194a28397268a456975a672985716a59673184710023563120,
    color 0x8201748369a35429633a7245367649571a7851695610042721830,
    color 0x1883a65a4925717a532786a761804678a39278a45640312024310,
    color 0x8458276376979a324598a54162a98961a78374560310023156720,
    color 0x349a68723a6874a978944780a1596376519285365602112012340,
    color 0x23485676973a75813a89894254694387172491350510062124360,
    color 0x950973446a882a1545a739578a62487613a279486810023123450,
    color 0x763a52918a7472439a654829486a5496084163579701321061320,
    color 0x23083a546724936497857a5a7184985a1a5874199710032125430,
    color 0x73a2449560258a98173876276516598a184a93755610423013420,
    color 0xa84a9749302518358626576a4898956a497243685610312024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2320] treecertify1092_2320 (by decide +kernel)

private def treecertify1092_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x37558b7162490657ba0894522986447089a64a1ba421331038750, (packedPaletteRows 16 0x3c040d201e840d40289804c9026280510888814c300612130424812340499900ac08)) [(0x37954b7671408693b820a691a6384850b7496a781421231025730, (packedPaletteRows 9 0x158084a802cc016500910268425412298212c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x628069584727a53a97081945463971854789294113062521360, color 0x25130993478046146985b68159047856a947357761223823410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06398a37596271b74829a037458190387a2186935641552023140, (packedPaletteRows 15 0x5600a2a00d4206a0835021e5015202488824242a0857024b64043042d8116c02)) [(0x0923a5bb541278784873a0673458903a513a58925641192023140, (packedPaletteRows 15 0x5e2026a0134806a0454c02a280d108b8605c242e108d04878125b042d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x42629531a9578b5890163ab8629a053b5736406108421341520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7285459a985a0bb60412699346260745839a481b1621331034520, (packedPaletteRows 15 0x3f001f080f8107c043e008a8411240590144302a121508488245c09218114c02)) [(0x67580465920581baa72964438a994785038645711921331036520, (packedPaletteRows 16 0xac0836021b008f4807a103d020a2815090a8281412260495014a8095b042d8116c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x51356aa69474830921874681276954892675a9a021073432510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a885b5391956a86a26347074b6337049a143b8b921152024150, (packedPaletteRows 14 0x2b40115006a103d022a5013240a9014c501e211110428283c12260847024)) [(0x09a8485635725608b676a3248476117ba50537a83912312017560, (packedPaletteRows 10 0x2b40095009a404d0826821340849802441122045042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0897573145a3650769456a91ab92893707314628b921421028350, (packedPaletteRows 8 0x8a804520264049110588454121a048f012)) [(0x08a896b63b526481341574907594708b354397a6b921526027810, (packedPaletteRows 10 0x2b40135008a100d04228055300a9404c41121085042)), (0x03a8896297575421455340b967b1458679b87361b621023143820, (packedPaletteRows 9 0x1a007c201d202a6015280a9204c80a2280b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6847368781909574a5905112756504a682546987ba31223023410, (packedPaletteRows 7 0x26801b10114208a041c409e1093014)) [(0x2a8b3ba96151490a465486b74980964577a865b96831223023a10, (packedPaletteRows 14 0xb01018042c014d202a840f40289800c901e404710218280c121e0841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2534a57698a62164957972b5b07456a54769b6b013321014320, exclude, exclude, color 0x0b443b9485a06a69a8b38561638540278954356121952023410, exclude, exclude, exclude, exclude, exclude, color 0x43b8b785016721680697246560b457a6b758158253321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31a86a9b79410a4670921b5ab76078456297b45a8b21332032410, (packedPaletteRows 11 0x1e020f00494201a0434c016210d10298605c211e0a13048)) [(0x31846a956a8709467092859a871078456297546ab621332032410, (packedPaletteRows 9 0x78083c012508068215240890134422a180f090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x59b84562467a62071484738273684a168473589012531031620, exclude, exclude, color 0x5a905a604859626174943b617b46a03a46278b4121332732510, exclude, color 0x09a57b3665324b678b0514793823675967493841290215176b0, exclude, exclude, exclude, color 0x830661579484813429074b81965478295876ba5021352732610, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x26379953a788a545140369a614750746895a68478701223423510,
    color 0x0238896745aa25469a6573804985737098aa67825611142023140,
    color 0x239756a934580a457089166a147057864a4798538611223023510,
    color 0x0265678291462a45894075a835773986a578a3919a31024143620,
    color 0x2746887391970545306914a814605746893a46876a51223023510,
    color 0x5a94350428667129740869532978486419737654a011025378120,
    color 0x548a05972361752a4630a896379963851a9736846821024143520,
    color 0x5467074431a805967896711265796854a2a59348a831223023410,
    color 0x49068695a73957463850127345a6238571735a89a021041823640,
    color 0x05a963837413752a9680428761978963a3296a875a14012426310,
    color 0x36958681a8476945173450728515074682a76359a901223423610,
    color 0x7007694436586902a3951a8754a73285a90538a43912461815260,
    color 0x83356a8947116475457a1089a29589a6328693a55701227023610,
    color 0x4528395936706475a770a842249670a5954396818912163013520,
    color 0x1a9874a59348510a45081962897045867279534aa031223723510,
    color 0x8396345691716545149a37a27945784602a647957501223023610,
    color 0x2394516970a59845a97826876a2387560768a4316512431031420,
    color 0x733a997188645a45189460a246109846a2a867936451223023510,
    color 0x7693835196915a451376402a9475407688265a49a701223423510]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2336] treecertify1092_2336 (by decide +kernel)

private def treecertify1092_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x62557868934b723b92487963976480457821435aa320113014560, (packedPaletteRows 14 0x1b040540859405c901e240f102b8605c14260917042080a2b20158414c08)) [(0x1455ab637a42799a257934566b8750426788693ab820113014250, (packedPaletteRows 17 0x78801c044d081e82094084a0154c02a211510488811430220853024080a3c049d9006c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x679a34474b6b1a829013738b6a03754884b9a7a120261823460, color 0x46561b843728a39b39a54625b80546b89a856a9210123036120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29554a68737963b117493aab6710456787934b56ba10223024510, (packedPaletteRows 13 0xd8202c041600a290134201a084d021221110c0080a2b08198110c02)) [(0x47551466887538690317abb6a819a5478ab942362710223034510, (packedPaletteRows 19 0x26041301138047a401d081e810f40289202c80862417108a88134301a1091042080a2b080d820ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5139322689ab767a345b2457a6b5497964a1b40014023563120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32487aba4738ab6b5302846717b859a687bb526a5610312012340, (packedPaletteRows 12 0x9c0215201a840f30049204c411e205308418244410a60481014)) [(0xab98723123a2456b4a058193549b8839b5a365744910621081620, (packedPaletteRows 15 0x36082b010f500ba082d021e6013240990134481e220f10878821412220481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5966753687447b13948b57289108476124367ab110223029650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x320474992b615857868b62544566987b0b6a8379a810312712340, (packedPaletteRows 13 0x7a003c401e0826900b4202a015c809e220f108b8814c3006084b024)) [(0x82ba369a9b3157675a72085445605789a53a72899610312812340, (packedPaletteRows 12 0xbd0046080a900f410b9805c902e40471204884543006084d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2569658337687b373419ab780487956574b98a9110223025610, exclude, exclude, exclude, exclude, exclude, color 0x87983254157537b0567844566741899b43682a4210312092350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793405a18ab2756583a4704917b80b9a5b3459a85621312024310, (packedPaletteRows 11 0x3e081f008f8026a105d008e500d120888214109a0497012)) [(0x814a74994862536ba30657b65a430574853b7894a721612028310, (packedPaletteRows 15 0x46802710118085c013d40069003408789004441e2113090984204142e0905042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39ba5a928b347664146075862ba076458ab46319791232101b320, (packedPaletteRows 10 0x3008b5009a40450216600924058842c40920915012)) [(0x2b157398a9b9814553017aa978b0745683867a596b10223a23410, (packedPaletteRows 7 0x16020b00575008a402d042e804f120))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6859563174275710748634a2765248a94a385a8130123024160, exclude, color 0x645b56a2274a104839552b989846ba8194a3639130123086120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x483b768a716828b302a4b7b741a9ab4766374a285610312024310, (packedPaletteRows 9 0x138042a1045020e501310498425c12260481014)) [(0x48b876a361582a7b62954aa7b160547689ba43275610312024310, (packedPaletteRows 14 0x1301138028a80150822811140279801ca02e481320298814c1082028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23972a95863613576a9a56420a369443a791556140721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x89354a632642757a58018394a742656984a475866910123013520,
    color 0x475a693893569362a785433148702475918247565620116014230,
    color 0x2a45426a987297315369846978a06a487318479a7810123036120,
    color 0x81a475196753a938034678975a146987a62873493520213046210,
    color 0x854a279a192783948a32018956a32078536375646910451341720,
    color 0x36407392597583694892a08745687a134a8736450a11012542390,
    color 0x71381956947048a274065754871460a98956a8248a23512026310,
    color 0x23893617a9557145a10936465a905746897468a56810223a23710,
    color 0x279668a37735483135094159638047658a1985468a10221526730,
    color 0x059631385647a748489520541787a045632684578921312062310,
    color 0x352979aa824457827503849254a2867854a473659a10113013720,
    color 0x98856323264267a95873408941795792517295865604113013240,
    color 0x924a317a98528753690876494568741a564a38127510312024390,
    color 0x843527613670487829582a9a15647056952a8374a961312045310,
    color 0xa55879a2a636914534019a9318707356849862578210224743510,
    color 0x84326953754673540613472768348a56995a6182a910281021530,
    color 0x1238a6795832a935016987257469a736473496155640521014320,
    color 0x678959a13a4539a4456072147a906745873482695821312067310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2368] treecertify1092_2368 (by decide +kernel)

private def treecertify1092_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x91b4b23879601763738a38a025679209a5bab5895654418012430 (packedPaletteRows 10 0x2704058047a101d04068057280b92024482a084f024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, color 0x593228b4a9643b4a94735988a51a856268b1a30012013512640, exclude, exclude, exclude, color 0x203a945771264698740a538ab958162997852871460135236a0, color 0x15762a948970376a40379b5a2b40b6929b86a6b342113012870, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x289089a496b6043ab354178571a5b376580a7b895645162012340, (packedPaletteRows 11 0x16400b1017820ba10450226480708468243410ae0483012)) [(0x184602ba35937658b59497202978408976b7b3985642115012340, (packedPaletteRows 14 0x2b10178201c0435402a901142049401c901a220d108688154302a1215084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x720549ba01963b574a825126a78a27606178b56334415012430, color 0x076482359aa169498638570497ab27085678a56123341012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x24805363962739ab621ab450ab976b094569ab175614231014230 (packedPaletteRows 8 0x7c20250222601128079203c302e0493012) [exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x03923469528197428437086b796575b39a5b956148251013240, exclude, color 0x1804372a56385a7a672896578270935a9851656423614014320, color 0x206983479b4a3a5309152567b885469a4b758b8131062521430, color 0x0a34497b659021598375481b6737b620769b156242165013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084159826769039362a743955436138a456b74a86912217078210, (packedPaletteRows 11 0x6040300954105a045d00924817102a8485c10a60497012)) [(0x049645b372381486a7ab8057172a97a36b25b863b812015325610, (packedPaletteRows 11 0x35401284094104a0425009a6013280a8485414220495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2750615846078387ba3a4b65a415b9b1740b67a84831223021750, (packedPaletteRows 11 0x36100b0113804aa044c4106121308468244409260287012)) [(0x08b6734594510798b3714b29a9648175860218b65623352012340, (packedPaletteRows 13 0x158089a103d042a810d300b94024901a2813120a884541206048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4527359409648a74996a0758a76110865457378632213013290, exclude, exclude, exclude, color 0x534a37798359678276140a85960476388361961102251924350, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x0944568678a805792a81a3973a594a27350172655623146013240,
    color 0x04513956354609a9749a2857726a3872a563a6846821134072190,
    color 0x0468a723884a0519543a7541a78969136a0516786523265013240,
    color 0x35608a7a1382913697658029547486a4619274565a12035428130,
    color 0x06731a0a8299782359388297145466497a54765a2a13062451380,
    color 0x23595467684a0731397a809664589071584897454a11223025760,
    color 0x86515a673542074679628019a4738097a54328579a41332021560,
    color 0x596415037763a5a72908a6429a784243687387918012051421350,
    color 0x7654638a409732937515306aa24964075a868a598a21123014720,
    color 0x617239438a914605495a854769a7368876a985735602215013240,
    color 0x5972315356407681a846608a2979a9608578a4534a12213073510,
    color 0x378482a72591369aa516876569a382a0879965725604431012430,
    color 0x5a63825a3744570687046951269a897426a746988912331012750,
    color 0x74693288735462485a39a745a1948250678185965602113013240,
    color 0x97658a0472396535640a893176238421687857a6a014025127430,
    color 0x74458328687594192a63945a98a76256780a63285601173013240,
    color 0x7295397a865904a4864098678a74108a593367855612216013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2562] treecertify1092_2562 (by decide +kernel)

private def treecertify1092_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2a9049367484ba1872851730b98a63089ab726895631247013240, (packedPaletteRows 11 0x16202f010d480aa085d021a500d090684224121e0843024)) [(0x2b93047a964057478273a8541476868a3908a9615651265013240, (packedPaletteRows 13 0x58803a805d202e84174101a041cc0224047108388154301e028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8430b627428a7b62932a1890b989056b713874565651354014320, (packedPaletteRows 11 0x3e202304118047a4025040e5015140a86014142a0915042)) [(0x96405a287b9b762a737b58a21b8a843b031876545643116014320, (packedPaletteRows 12 0xc8016082702138049c0115081a8207402494004502e084f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a70743398225ab3629ab6657898095a1185ab345621b54014320, (packedPaletteRows 15 0x26202f0407480aa040d009e500f20208a004441a210708428244409220293012)) [(0x06b937428b7185a42680377952635b976473859b5612451013420, (packedPaletteRows 13 0x158200c024d401a90154206a014cc026241311028480c10aa0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x39b27a848530676974b029a58b28059b619473585621354014320 (packedPaletteRows 11 0x56021e82134081a0114c02e5017202a82444091e0283012) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24713a378565909a647a86493405686a4983196170221821370, color 0x0885948a2071b41793565978794250a74261856323661014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x596806a37a164725093748187457b95822689375b412013523610 (packedPaletteRows 8 0x4a104d022260150c0a82854122a0849024) [reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x491580a9652ba3076458a5b1682539763542809213014638210, exclude, color 0x0685b4379765a86793048289a5a625713a92547121023513680, exclude, color 0x5819b3374a59b373849b2843740685279a581a8010221421730, exclude, color 0x258b37815195a75a946ab75943768097b86a16a010221927850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x07349a4b88059862218b69b928665a93017965345632154014320 (packedPaletteRows 13 0x15880bc043d201e840f4107a041ca006404d104a86014242e0911042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x07372887969a594185ba5b431264b74897b2656231539014230, color 0x962a57a9041a496352987418798a14703756478102315435620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x8a4056a3541729745087439728671368936179826a12065325140,
    color 0x0675934a5a0889239358761a47378a95021876545642116014230,
    color 0x978460aa295327586901a7382a859638479473657510521314620,
    color 0x2a9305a749286aa72949128058208751613864575661354014320,
    color 0x48930a2a5732968a5728407965807681563984575611364014320,
    color 0x278516a39a7a9854739041964850475684a893756810223523a10,
    color 0x264975337846594a71a049a5387046538689a1533a10221821670,
    color 0x3a805683273592861479a0a768909a71525967a85641234014230,
    color 0x68045963678a7157a2792058234898a14635736490120153a4620,
    color 0xa56432824373069a6717459881967952a7981a565602134014230,
    color 0x7480526498a517386aa798635469a721423a79816012053134250,
    color 0x658942a4987275a815783672a3913067937946855601425013420,
    color 0x738068a4597256543049a8a867952186797253a66914023123540,
    color 0x4a05013377a6957826894568571836527392548aa712014624310,
    color 0x12435819aa9779a62578406784194738a3847a295603512024310,
    color 0x7405624680a36928a192781879685793097813545632154014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2624] treecertify1092_2624 (by decide +kernel)

private def treecertify1092_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x08695bab537b097342569784a43811834902948a4912215015270, (packedPaletteRows 14 0x2b010f420aa0434c00e480d20298841c302e1217084382854120e084b012)) [(0x04b95a4857683ba46b2790655327918297a396ab6912016712850, (packedPaletteRows 9 0x158204a40250412810720298903c301e0845012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x09643b85397439b173056a41722819747834969521026721850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x495308667087497645236985b261574808934b17a712213013460, (packedPaletteRows 4 0x9a102c80ae0905012)) [(0x3952b367808749a96867a04545610a5798a54713b412213013260, (packedPaletteRows 9 0xd8109a803d20268051202289014409a1211012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x526bb6136987b9838a5479ab8975a2673425940012013532610, exclude, color 0x684735375890475ba3b56b17208647a4876211a021123423850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x624903b3613874b754085678b59a5679284962575a12031712430, (packedPaletteRows 12 0x9c8036081b01054088a014cc0262215104a8420c10aa0495014)) [(0xab8549b3713604476a21586b13909863b98546b37601295325410, (packedPaletteRows 9 0xb900ac2056022b0095802ba402508120485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x98508167a36749652a6940437a8107348a594321b421532021560 (packedPaletteRows 8 0x9c044e012290094088a0154809e1215042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x368b531093b45a7964886297247860957b26179012531812530, exclude, exclude, color 0x9a5739372b0a4b148577a8b5480679132748680051123423150, exclude, color 0xb5366504792422075a8874b1760b843524769a21a1332045610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x985063b10746b7186a715972695a8576025947834631223023810, (packedPaletteRows 9 0x138209c0245202e2415104a8420c122a048d012)) [(0x8751795456076a893064a1a218907685926945a8b931223023510, (packedPaletteRows 11 0x26101e840f4107a043d0086241510848601c24120907012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2a879a615178b3568a4789a2b694a7631478940041023563120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x8929534a643554864017682374915879367a51297a01026321540,
    color 0x0a432858227614765a9840536497a59631737456a511028398120,
    color 0x4a61875588074375433650a97950267a49364a27a921123026150,
    color 0x637149535209349a279867527a8480752a7826548501136426130,
    color 0x2aa035837462755a8031499786158467264259877911063423510,
    color 0x637507948a652a98075142a48293546799165a388912031431620,
    color 0x09547684761998761348a0821a57604a92a64987a531223023610,
    color 0x0a97840352075646295963488576464278034a97a712113813250,
    color 0x579683a344530674a526875913628473aa1249738a02115012460,
    color 0x3660985519071a8a97a35248a4645a96028743567412213063910,
    color 0x924143035583742a864562861a963975879a5861a701072621340,
    color 0x6372a95a8876095440165a5927308376236748199412431012850,
    color 0xa3641959478a7952852063267a45768a418643573a02113076920,
    color 0x45536288971a9315147a6367a247645803a64759a201223096510,
    color 0x62685570879a8a9770a364976454108651954a68a532213013270]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2688] treecertify1092_2688 (by decide +kernel)

private def treecertify1092_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x27a9559241483a834a0792864a872b58793376546810016317520, (packedPaletteRows 12 0x2c105e0116501520298a024422e2093102b8420c122e0497014)) [(0xab823758a12b49942563a9274978a5ba478376540810013413520, (packedPaletteRows 16 0x7c4056081b0217500ba404d081a8217408892044808a210d09068280c1226048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2ab36857918374698a7459a24569783465a264980610012425310 (packedPaletteRows 10 0xb040750089405c9016404314038901c4086180f012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x574821480849a675a89017b3659a2b434b72aa6120721951480, color 0x092774a5a1602b96476b96ab15b3a0489a57156323427013420, color 0x679a54b128317b803748936581769547385b6b5120024634120, color 0x48698725319578309b74835671b596ab61475b3120024524180, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08747b46361837a91b208938b6a95826717249565632451012430, (packedPaletteRows 14 0x2f1001840ac100601228411402b94034901224170c0b8484c212a0483012)) [(0x82b3aa53903867918510657a68960987a495a7185674435012430, (packedPaletteRows 12 0x2a8015202684054082a015ca02e4817202388454301a0483014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x746392839837059705a671b4689a0b4591978a645612231014230, (packedPaletteRows 10 0x1f010f8044a805d021a5007108a84244142e0915024)) [(0x03a2872699b715458490a6687921578635941687b613024543120, (packedPaletteRows 9 0xf8802a801d200e8107402a920548086108b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x086594b7386b2a3b25021985730689157b49856429114014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa285b37631749b7a79a358b7892458632125b6a4061006a325170, (packedPaletteRows 9 0x98042a1044a022404b10848820c409a0909024)) [(0x2b85637652844951078453a679b13762978493129b10064327150, (packedPaletteRows 11 0x26080b0117500ba105d042a811740289402c422a090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x24839475351a82a9769a826768279765a80374650510314614320,
    color 0x537376a9821a8389a5928a46465469537a8234750710012524310,
    color 0x1240a2893705345648a268a3679845a9797864a56539112012430,
    color 0xa574793a8829164568935a59867218764362a9470710023623150,
    color 0x72636378137559a42689404571908a6359a34827a410412526310,
    color 0x38a94a7016787a954930658564960a58727546385612213034210,
    color 0x76a6a27868942a549808491543271951467574633a10028157620,
    color 0x618234325a8269759a374980198755a2692a68155604713013240,
    color 0x297673a54963a787a352849165445981aa3451270410062125360,
    color 0x72a3528478397a613982361968545068797a86415604152012430,
    color 0x6947335465278154038694947a6285761862a197a710023123540,
    color 0x17464213651893a83650748a97675a4695467938a802213057210,
    color 0xa64743762935589a0359473a78124163895286a18910025124670,
    color 0x983376a031a86917a5902618a977069a141862975624432012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 2816] treecertify1092_2816 (by decide +kernel)

private def treecertify1092_3074 (α : Type) (reject color : Nat → α)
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
    color 0x08a62307946583a2968517983437945983a37465a421021517620,
    color 0x960a764123a289047685419385a265396a8473563a01721581720,
    color 0x845728994a30a2516a607328a3519570839374651921416067420,
    color 0x85073694a12385653a9a706447a29a95741374650621026417320,
    color 0x746a162a850924a8571463982546393814037465890172a351720,
    color 0x38924a7735a0a439a78960452845761085a968575612612012340,
    color 0x60880a19315a532874394685a9576374261563472912029461380,
    color 0x957164072a4248763a586a13a5729689375463578901021351420,
    color 0x46576919368803217a0a13495938a270a9837465a812524054610,
    color 0x231684784a5a927a8213607549357a2365992a685605148013240,
    color 0x4800832736791296a5a49783751982a69753745653120146a4210,
    color 0x243a9923839a7478468a547014785673a59a75625601812012340,
    color 0x21a4673599217aa7895890433972884513747356650102a384120]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3074 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 3074] treecertify1092_3074 (by decide +kernel)

private def treecertify1092_3080 (α : Type) (reject color : Nat → α)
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
    color 0x0894375659a12497a742a8202a874081998576a15631663013420,
    color 0x17a4028a7566529395827a9026a03786594a53865638114014320,
    color 0x7650a97831083439648472a5486936570a2395765621a12012340,
    color 0x05a8772981469336548945a046aa305979763a526521812012340,
    color 0x3a780746352563a874a925967095408293a693784912116012350,
    color 0x984426a7a2538756674923708913a8456a1867455605112012430,
    color 0x678a3929536873543954a62918a240867418a7655602115012430,
    color 0x4a7638035a989514540469877a628576156987239012023123540,
    color 0x767853429a5a74a2493a92769681406784368a155601513013420,
    color 0x2083a46576738474694580315799256178675129a013024125630,
    color 0x86039a2941384734682940654569563a756732980871012512340,
    color 0x9405a348681735791805297667aa72958187469a5623431012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 3080] treecertify1092_3080 (by decide +kernel)

private def treecertify1092_3088 (α : Type) (reject color : Nat → α)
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
    color 0x34570a992871926a730845a86278a4657647358a5621361014320,
    color 0x539749637085a4a27321634685987056461a28759a10281421730,
    color 0x29487796507623657aa0894a895805436139a6855631a21014320,
    color 0xa6205845428380a6269779a283729976384673454910115315620,
    color 0xa759483273813409489536a7691a874a881492a55602512012430,
    color 0x4835930a87427a839a86076164565a134345916a7012052124380,
    color 0x65873a994870618a54a13527154490567329a6748510223423610,
    color 0xa8935827a23765925a47922849114067863914855601365014320,
    color 0x4647a807506843936531498293a5896a725a7618a910221327640,
    color 0x96473453aa8567834a74602a59437596a12678355601221021340,
    color 0x7052848a210a6394378369296a8624980a7869425631551012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 3088] treecertify1092_3088 (by decide +kernel)

private def treecertify1092_3104 (α : Type) (reject color : Nat → α)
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
    color 0x94835403721364790698576a51857a6348435792a012012625310,
    color 0x21493a6578a6494557a610637813074687869a539501225823410,
    color 0x3278059537695a24764617a0a483708429394a386912651018250,
    color 0x9a772384862135076584795a35a6949a62954a815601231014230,
    color 0xa587054631905318362689747a987349094368254912612027310,
    color 0x2849a73a7951295848a6376852a350678798a4655601421013420,
    color 0xa6573484837a25893495a7198632706589172a865602114014230,
    color 0xa58357067263948a6094319356772859a49261850714024125830,
    color 0x916842a37628a5453547898962758916a73a9146a701023563120,
    color 0x743683854859029a608291a4297075a84194376a5621351014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 3104] treecertify1092_3104 (by decide +kernel)

private def treecertify1092_3200 (α : Type) (reject color : Nat → α)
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
    color 0x2a56937796a5587117a3408497340563863548199a01221324570,
    color 0x87960a536038944a67287456a6587543780342599512112012360,
    color 0x59345673668035847916904727489a7537235148a901221821560,
    color 0x8673015a976841945a05928348a58963423a46974912012372610,
    color 0x24558a03772814869489651a76969357a9453762a701012623410,
    color 0x79750984305a273a8643a1a456338792023164976912651014250,
    color 0x7638a69374565794150749a2537460538294513a9401221a21670,
    color 0x7389587a960127830267959514740659863598245614312024310,
    color 0x847a837152942a766390577921aa4569252493689601013523410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 3200] treecertify1092_3200 (by decide +kernel)

private def treecertify1092_3328 (α : Type) (reject color : Nat → α)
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
    color 0xa03825986278644893352970623499473a6675347610115415820,
    color 0x2843597a363a45754a427089a197896351a392765608112012340,
    color 0x90763834624871a928728a90645589a1636542914a10352156370,
    color 0x8355aa629084717a9340891459690854643682576921312042310,
    color 0x989255316761a86434a1904a789076458683a947a510223473610,
    color 0x75a431356458a629654079896a107645834a97629821312027310,
    color 0x27361754a89382a3358a40a4586085647596a4729710192425130,
    color 0x308438780952197a9a536767194a87521752a6185624643013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 3328] treecertify1092_3328 (by decide +kernel)

private def treecertify1092_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4a500279678224853a5967928a1386a993158657364861034147520 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6146] treecertify1092_6146 (by decide +kernel)

private def treecertify1092_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x97835926245a3a547a86372408941a86a9761639785650112012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6148] treecertify1092_6148 (by decide +kernel)

private def treecertify1092_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x780a365885a462319593724901764597a3184327985a01062124360 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6152] treecertify1092_6152 (by decide +kernel)

private def treecertify1092_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x217948639354125a6a475a97856927370a968a36795650421013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6160] treecertify1092_6160 (by decide +kernel)

private def treecertify1092_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2a573089934864a15544967a8a87698257617596a23061023123540 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6176] treecertify1092_6176 (by decide +kernel)

private def treecertify1092_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x57a349682a47926928376259a819a514057838a5714650316014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6208] treecertify1092_6208 (by decide +kernel)

private def treecertify1092_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa805306746248154759869a375978692476573245916a1023123480 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6272] treecertify1092_6272 (by decide +kernel)

private def treecertify1092_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x624396394714a85783a27846095a76a138658a15239560712012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6400] treecertify1092_6400 (by decide +kernel)

private def treecertify1092_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x780a39364710a6893525964a3a71858459a041a5798652216014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 6656] treecertify1092_6656 (by decide +kernel)

private def treecertify1092_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x1802a3739aa798269579564802a1568095a1318765a564324014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1092, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1092, 7168] treecertify1092_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092 : Classical.choose (branch_form_goal 0 4 [524, 560, 1092]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1092] [1168, 1282, 1288, 1296, 1312, 2066, 2068, 2084, 2114, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1092] [1168, 1282, 1288, 1296, 1312, 2066, 2068, 2084, 2114, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 1168])).mp certify1092_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 1282])).mp certify1092_1282 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 1288])).mp certify1092_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 1296])).mp certify1092_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 1312])).mp certify1092_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2066])).mp certify1092_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2068])).mp certify1092_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2084])).mp certify1092_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2114])).mp certify1092_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2120])).mp certify1092_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2128])).mp certify1092_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2180])).mp certify1092_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2192])).mp certify1092_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2240])).mp certify1092_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2306])).mp certify1092_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2308])).mp certify1092_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2312])).mp certify1092_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2320])).mp certify1092_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2336])).mp certify1092_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2368])).mp certify1092_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2562])).mp certify1092_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2624])).mp certify1092_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2688])).mp certify1092_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 2816])).mp certify1092_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 3074])).mp certify1092_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 3080])).mp certify1092_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 3088])).mp certify1092_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 3104])).mp certify1092_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 3200])).mp certify1092_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 3328])).mp certify1092_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6146])).mp certify1092_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6148])).mp certify1092_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6152])).mp certify1092_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6160])).mp certify1092_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6176])).mp certify1092_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6208])).mp certify1092_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6272])).mp certify1092_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6400])).mp certify1092_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 6656])).mp certify1092_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1092, 7168])).mp certify1092_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1092])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1092])).mp certify1092 ht
