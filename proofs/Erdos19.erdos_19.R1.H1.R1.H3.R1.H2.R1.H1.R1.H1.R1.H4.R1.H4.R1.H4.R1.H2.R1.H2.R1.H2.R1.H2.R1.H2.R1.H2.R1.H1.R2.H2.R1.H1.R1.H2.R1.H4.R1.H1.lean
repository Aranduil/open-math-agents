import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H4_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1092_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1387ab7883950964a25493975aa2567456764a9b5601221021430, (packedPaletteRows 24 0xbc800e200700474086a015cc0022817120a8845c4122181109048425b20218410c08860152c00d5016a2074811a30250916842)) [(0x27b380761965b394895ab347566a58785b7a13965601221021340, (packedPaletteRows 25 0x58202c044d081e804728008a05440921217050b824541092061102446402308118116c02758022a0114408940a4843a408d1814848))] [exclude, exclude, exclude, reject 27, reject 27, reject 27, exclude, exclude, color 0x197b03a2548673385744756a289b786a8935a56402115012340, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, reject 27, reject 27, exclude, reject 27, reject 27, reject 27, reject 27, exclude, color 0x57496802a168679435403a647653a387328a590112042372860, color 0x283a04b78247a545618964aa146862a31ba3656305125012340, reject 27, reject 27, exclude, reject 27, exclude, reject 27, exclude, reject 27, exclude, exclude, reject 27, reject 27, exclude, exclude],
    shareMany (0x215603a98967a3b854b3708346b67415647749569712012812530, (packedPaletteRows 20 0x2c405e020b0049420a92024880e21150c0884254142a090f042460102c02d4814908a4814a30251206848)) [(0x36ab885096512b93a79640234849ba15647a42961011052425630, (packedPaletteRows 27 0x1f000f40078087a105cc02e500f22088a03c4822211110488814c2426108ec8076043b009d600ea8075203a5015210e90274605a141d090e842)), (0x3975a60728531584b7a9589a34b41964a67a26b70612012412530, (packedPaletteRows 21 0x7c003c801e022690174089a0134c01a2409084a821440c22028ec80760402c0294816902b4604a24250a0a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043b43878729a93057ba49a8627a42a9350158b75615128012340, (packedPaletteRows 20 0xbd0025201a8117280b9201c481a2105104388134122a084f024360122a0092116902b4603a21250912842)) [(0x0a314283b72a3975465ba85042b9a7a063b9567b5614125012340, (packedPaletteRows 22 0x2f1013402691034480a20870c0884844140e084f024780a1b202d8106c0285804a9021281090884824240a51816842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x9314603b497805a67b94a395b813a7502869b65125412021430, reject 28, exclude, exclude, exclude, exclude, exclude, color 0x2697a569713408389754746789084526a359680110321425370, exclude, exclude, exclude, color 0x0647923ab18407a78448bb28a58a25b77518a56315321012340, exclude, exclude, color 0x04857a3923a3879665b506178549087a2764a56a32112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4ba538502897986b3716910674a96b472a4596540613021412530, (packedPaletteRows 20 0xbe0015202e841740259402c9022241110878824440aa0910c8076101aa02d440e920b4841241211210884)) [(0x4128920ba3569a583b85a6a4b178643b572685780613021412530, (packedPaletteRows 18 0x13040f8084c0255200e441314028844c302a108d05078245b08098100b0035403a881d208e890))] [reject 27, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 28, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3127a945b497a758a4806b1ab62328576a57806613021412530, exclude, color 0x35a6025ba685b7948136104699b86492589788b213021412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8253964b53470486b27617a194465107896a78329610352125340, (packedPaletteRows 19 0x4680230411810ba10550082480722068812c211e0a15042b8185c092d9016c0295804aa0291216884)) [(0x825066ab7348b47a327a4a418b4655089171b8329710352125340, (packedPaletteRows 21 0x11820794004900e440d140689034410620570c058425405159012c2096014ac00d500ca2094905241252052884))] [reject 27, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 28, reject 28, exclude, exclude, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, color 0x295a039870ba418a4574a56467a386908739656612712012340, exclude, color 0x4567903328401ab79a85815938a82910ba94556137425012430, exclude, color 0x647bb0a25567917583051864658316a72a763a8312042142350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x195a87368245374a49a38635b73a80457682a8955602112012430, (packedPaletteRows 22 0x704038089a404d0212440f120b88404411e204d090b8245b202d840ac08b6015ac02d5012a20b4905a412d2056884)) [(0xa75360b74285b9431348257627698846970691879813221015430, (packedPaletteRows 23 0x57002b4001900ac4056082b0115804ac0124a02e4801140b8605c121a084b01456042b00ad600ca80b4905a422d2096902))] [reject 27, reject 27, exclude, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, reject 28, exclude, reject 28, exclude, reject 28, exclude, exclude, exclude, exclude, exclude, color 0x0135769a2a704249a5576927363a6570865a978412831013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    shareMany (0x04364781368870b512929748a79461a3970928655615235023140, (packedPaletteRows 19 0x5e08129009420aa0434882e241510878814412260857030b8121b022d8056b0045104242212096902)) [(0x074831b74692a4a52b69ab01b21a7380a4767a595613b26023410, (packedPaletteRows 19 0x4e041e900f420198024a022481122038423410a6061301456104b0211804aa2094904a42212096902))] [reject 27, reject 27, reject 27, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, reject 28, reject 28, exclude, color 0x78614983b754216b6b948284a6b06897a39179a013223023140, exclude, exclude, exclude, exclude, color 0x289447179a68085a79a06933a2870928173a556115325032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    reject 27,
    reject 27,
    shareSome 0x243380b71b6973ab84987546b4586653a7019a6856a1221021340 (packedPaletteRows 14 0xb04058084a404c900e44130c088484c14260915030880a1b080d8050a80) [color 0x4765162794378934b964a634b90a9b6782a7ba8102132032140, exclude, exclude, reject 27, exclude, reject 27, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 27, reject 27, color 0x2703b5965176b386a2a549759a43819a504654a103227b71630, reject 27, color 0x298b45b823364346619a55ab98042678958b1a6103521012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x748956a2367b0684374125366957a0438578a2b7ab10142312860, (packedPaletteRows 12 0x5c80250216601328099202c501620570c0b8285c12158114c02)) [(0x8ba6235754a50478364a4b674956b068253178939b10127312840, (packedPaletteRows 12 0x2c803d202e841740269401442160a0b042a818540509810ec02))] [exclude, exclude, color 0x095a674a1590276b687b923a17b7951a847563912281608a520, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x824b3296938a07459167049b1a746078236916755635125012340, (packedPaletteRows 18 0x2380118208c084602230045408b98034a0124415140388154302a0a1504278185b20298116c02)) [(0x2a1870b439515a3579897b046a549089715b96375642312012340, (packedPaletteRows 13 0x58802c0125202a8415402798044a00e440d10818245c10ad8402c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 28, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 27,
    shareSome 0x391709824637046a4a897a879685a21b2a9106355614326012340 (packedPaletteRows 10 0xf04178042a404d022e209708478243c10ae0497014) [exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x35884b49a201956a43a05481259a270819ba865962316012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    shareSome 0x2b705a945a38647935409857a85b11487639746b6b12012812450 (packedPaletteRows 7 0x16200b00574809a011c482a0911042) [reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 27,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa5066293821408375793173496943862976486458a10125452130,
    color 0x83785a6194a37948a29384650724a9676589163a6501221021340,
    reject 27,
    reject 27,
    color 0xa230264639a84957463492377569a087456578a69a10112712830,
    color 0x9614328a835a764973a817562a15473021a57a636504826012340,
    reject 27,
    reject 27,
    color 0x893a4984a71503a4376075a16357940529815a945622661012430,
    color 0x78013931440985a4756157685697269a8203a8978724321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1296 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 1296] treecertify1092_1296 (by decide +kernel)

private def treecertify1092_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1869307458a6b4567257749b1662789ab94395a84a01221023570, (packedPaletteRows 21 0x3880bc200e00a28207402b9204c8802280710258425c122e0855024b60433008d6006a80b5102230110908842)) [(0x15783a6468b504b97257497a1692836b894394587a01221023560, (packedPaletteRows 23 0xe2007004d4803a0154c01a501122008a054422a209510248485c092d900ec08760132c00d5016a40b4845a40911808848))] [exclude, exclude, exclude, exclude, exclude, color 0x2897869934a0673145a7b264b5a11567a5b38ba402312015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a847031b1485268945592a35ba49b568a65b29102132063840, exclude, exclude, color 0x4378a036a1b75498285453752a466754b65877b101223023810, exclude, exclude, color 0x863ab3a8749470b927b659a52a9897a62174646101234023150, exclude, exclude, exclude, color 0x2935864174b84109b567869a168b67544b89779301223023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45830966194a892372a3a8259b5651869a24b261034120a1430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1488b9073295043b6a467ba428b67455670796382532112017340, (packedPaletteRows 20 0x1c041d20226011280a9104c502622131085882340c160290c8086045300a95014a40a4885230290912842)) [(0x1659a07b84a640329b5764a589a895656703279a2938112017340, (packedPaletteRows 21 0x38083a0144a012480914038814421120917030b6405b042d8104c02758022a01d21168c0b4485a142d0916842)), (0x4a368027896a109349275983a6b71a856702a8963614213017240, (packedPaletteRows 23 0x26801302098087a085d022e210b10458425c122d900ac1076041b00ad6016a80b5205a50152216902b4602a24150a16842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x0256371b5678958394381940bb784280974654a123421027530, exclude, color 0x4129507381370b9a6887659a981778903b95856234512021340, exclude, color 0x6a884029a23417359a075642596834985347979171021582360, color 0x0632896a597740468973a257148aa460342765b121813023690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb5298a0725a3135496a0754674b9a372648491b78a13021412350, (packedPaletteRows 18 0x2f4017880bc205e0116810d220a88854412a2044c08660102c0215010a4064843240991086842)) [(0x0598736062b39541a467a89ba38971478532a348b812052153460, (packedPaletteRows 21 0xd4807a082d02264811220a88434301a120308428215b20258056b0075403250192116904a481123011108a848)), (0x7468a32b2935b3906a708645549a760983718b7a9b15221018350, (packedPaletteRows 19 0x3f001f100b8081a011cc00e20570c0b8285c1206084d02466043300955006a4024844240910906842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2ba5096652983a9a08547a4975732846371a686413021412350, exclude, exclude, color 0x2475346890971464a50787319550837496a728a112632053610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23748a3675918704b4909843a79a4851078566a95611223023140, (packedPaletteRows 20 0x2c1016020e8055300b9105441260917030b8122b202d820ec08b5802aa0214416910b4845a41151216884)) [(0x0b386689a74374052574973186326499a7b4059b1411221023560, (packedPaletteRows 20 0xbe0055202e82174085a0144a022440d140588154302a121308478244c0919500aa2084844241251216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x09621483a3469a85279807637a967a6943837651412a8023410, exclude, exclude, exclude, exclude, exclude, color 0x35664077a450a698b9291584a8a5478650a7495122332037610, color 0x8263079b5a45783925341671a84274b91845669013026124530, exclude, exclude, color 0x056a947a8418727983a05943295619a35778365411228023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a78275a52bba0481432867595b8194850645a89b33712012430, (packedPaletteRows 17 0xd8026a013c882e2805102384854212e0a0d0426640530419500ca2064884a411d204c884)) [(0x91a56204314a08176574276859a5783a510b72367b48912092340, (packedPaletteRows 17 0x13a008c024e008e9003408ba012cc00e501710238605c1092060d024a6085300995004890)), (0x032678a3168558b325a9850726465746a31b3716ab14042127350, (packedPaletteRows 21 0x1a009c084d042e805311088843c4122205309098284c0c260292c8026013ac0255012a20a4884a41252048884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09537844968b762b8743b09239b103863a75856141227023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x985183064b97745627b53489a247906854763798b411223023610, (packedPaletteRows 19 0x4e802b01138048a043500865015108a8242c0c020294c8056042b00a96014a8085105241292054884)) [(0x465a9306b871749a27558439129750685479a3568b11223023610, (packedPaletteRows 20 0x4e001e401310098084c0135202a6017280792054882e1817090b8423c10820286c0285403a8829204c884)), (0x9b84730613ab6854a2953498245790685478b49a7511223023610, (packedPaletteRows 22 0x2780158209c025d042e8103280a9101c409a180d04258185409020290c80860452c01d500ea20a48452412d204c884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a8610348ab956332ba398b476419857469564a0815012421530, (packedPaletteRows 23 0x3f001f400f8407c043e008a820540289105c502a2217048b821540c2a0286c10a6045b00816012a40651002442d2116902)) [(0x083a97849752570b1463749685419565670b65396b22113013240, (packedPaletteRows 22 0x2b40114808a044500aa6015280292054881e210f102384824120a0854c10a6043300a16012a20a4a05244212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a846b184992024a6394a85856a456709b52a1a323113056240, exclude, color 0x0438b49317762089756987b3a5176460256b9a8122513051240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41835504a292389689707654625749a23687691ab713021681350, (packedPaletteRows 16 0x4e002601130055480a9403c10a60290c08860102c02d480aa20b4a05a42292096902)) [(0x4155aa933647064267907654b2a792609588391a9b12321051370, (packedPaletteRows 21 0x9c004c0426011300574088a013c902a2217108a88244409e181704888212b02158050b0085203a88212810908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x217590878a376b56067546825a3465288a519a6413021421370, color 0x825710969334b68b0785472159437b26968b7a9513028621350, exclude, exclude, color 0x4727026883649985086546a587592467b695115311021472380, exclude, exclude, color 0x25b4160a975394b9a556467b9a308467491a77b013221621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043857a9687b40a82296548794b37378950127655611236023140, (packedPaletteRows 18 0x268117240a9105c500e109705098245c10aa061502496085b02296016a20a4882242292094902)) [(0x274376099840b4ba848a5b97895b7138750a59785611226023140, (packedPaletteRows 16 0x2c1016020e600728068a034441a2053084a821240c2e0488c08b60152882d2106904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27815ab9375a64693059b7287a59967aa397b64011263023150, color 0x05482764656943a715b97043957b0a929625ba9211334032610, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b1568447b76097224a36b58a495a9756025a56311273023140, exclude, color 0x0a1538696849752469a07a3b487903648b45264211532023510, color 0x1437a0940a489b98a2b744ab785368707268b65263112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x357a025b6a9643871a608493177296b9572b64658913024142530, (packedPaletteRows 11 0x5e200f010b480a9805ca02a4801110b8480c09218204c08)) [(0x8a31a082b474096a354746592867843b978a09785212132037140, (packedPaletteRows 13 0xd808aa08550226804328019105c410e0497014b640330419500aa20))] [exclude, color 0x65420841973658599705b167b349a378b4b7419021231637250, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6530a72b959136717b80793469aba5b6924657432401421a530, exclude, color 0x214657538ab34a84367418b8a6b770865a45697013221021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x049647a25a3867093189a54b261b7545670a2b93b732112015340, (packedPaletteRows 18 0x230809480698044501e220f1028860441422091104298184c05219010c1086044300915008a20)) [(0x3194507b7a2706492489876435a659856706a8258b13213051240, (packedPaletteRows 18 0xf10058203c010d2006810d402b94054422e1817090b8423c121e0853030980a3302258044a80))] [exclude, color 0x4937a98146075624b9853472564917563758156801223023140, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4975875264016436734589ab8a97a986695283b203213015240, color 0x2468743956b91a47037684297b8617658135765501293023140, exclude, exclude, exclude, exclude, color 0x0865a82b37963043147b8a61457b56708ab5272432112015340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3462507a25b60458198943672b7895784608b943b812113037520, (packedPaletteRows 19 0x56200f04154804a0454a01a481311068604c242a108d04868212c0926028cc80a6083300a9480aa20)) [(0x01a7938a35b28a048b44285769671b57860976a55642912097340, (packedPaletteRows 15 0xf0006900941039801c500e2087102286054242a1085042b80a1b20298206a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x978708ab51435696649580a54b30745112647ba213236021780, exclude, exclude, exclude, color 0x30a6089a83420676747895432b498476a054a1b213112728630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86431461924579b6a5829813b357806854772b949a01352032610, (packedPaletteRows 14 0x2380178088c013500aa440b1404884540c2a0488c08b6015aa01d4816a20)) [(0x05b967a49a3328076451765827369854290a89b4ba32621051430, (packedPaletteRows 15 0x252006820b4085a013cc012500f10478810c2422109504216405b02058048a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x294706315a8577ab8a604b98461078655678b65431223023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04274b998aba8361a89b26471a94b356780236895673112012340, (packedPaletteRows 12 0x4a4045041a4417104b8814c212a0a1504226405b04115008a20)) [(0x175890742a69aba7b28ba749b49686ab9303b8275634112012340, (packedPaletteRows 15 0xe080701054107a041d00a2600928089104c109a048d01426402b0415810ac02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3674954958a527760314921467057648a83468a101223923510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58b9a043641016b54246978563984173860b856a7a21235023140, (packedPaletteRows 11 0x2e400e901530099404c902a2215108a8825b202d8206c08)) [(0x06375963a42b24054149a78598b47273860a57b98b12135a13240, (packedPaletteRows 12 0xe0035201a820d4086a013cc02e48170c0b82854108d810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x264980ab357a694b839a46077ab580178651793b5651223023140 (packedPaletteRows 20 0x8c8016080b01074106a043500a66017280491044442220550c0b8485c211e09030423640430411810ec02) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04747a69a68935819075a39584285a765a81965122331031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27493568649b07b870389465a7b481085676b3715611223023140, (packedPaletteRows 11 0x16080b011540849204c882a2115048b8185c09298214c02)) [(0x34a7625199410aab420894568954b018657b56a85681332032140, (packedPaletteRows 17 0x78203c0415042e804d30079203c881a280d108b8811424260855030a81253041d810ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0a49782365456938605746541981467979368b4122013731250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a8b091477089b65383b25474978a1758903a2715641392032140, (packedPaletteRows 9 0x58809a4055041a440d03068125b04258110c02)) [(0x98a402476605783177892a46a7b61168950b26a95b34312012340, (packedPaletteRows 13 0x138209c041520228111402b88154122e084f01456402b04158104c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x849a30772a309486138a47b9152b8475628a0ba56716321012340 (packedPaletteRows 11 0x46041700894802a044cc026440b10438812c212a0a17042) [reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x8a60482965904781391675872896652b70531ba475321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x085a274b5987390441792a87b5165a953803829a6b43112012340 (packedPaletteRows 8 0xba405ca02a209508478243c10920615024) [reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, color 0x026485795312408a497a29893a5394108a9b565312718013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0863197ab942480647536758b5183914860764595823712021430 (packedPaletteRows 13 0x15880aa405d02228055280b88454300e1215084b8241410a60493014) [exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x048214b2768904b933a98b74a786b7b986093a725612361031240 (packedPaletteRows 9 0x940889100c442a2103102686014212a090f024) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x540a93726733296aa76759081349a1768a1946548012025145630,
    color 0x94394878a3116a57725518390623769a547a76986501228023410,
    color 0x39a82705483467197a402481a6645853a1763a989015052162340,
    color 0x97a530673618975a6283480524871068547584964a11223023610,
    color 0x457003824356845963697a14896429217585a897a712023163540,
    color 0x6a54306713a1a6259138590a82975068547a75984891223023610,
    color 0x63483705794a53259098a4138a96252168776a98a014023127540,
    color 0x276849457893a63194295a761a674a5637073a255608112012340,
    color 0x35635714a94708a740894352498761085678a7915621263023140,
    color 0x7820987260946331592874a61a648653970a3987564a112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_1312 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 1312] treecertify1092_1312 (by decide +kernel)

private def treecertify1092_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2196b0724435a79ab84a73a4b9519ab84b9263755610321012340, (packedPaletteRows 18 0x2304058088a1034c01a500d240891004501e180f0507824440c22048ac8096101aa015440e908)) [(0x349840b576a7bb9657813a984276a7b84198b2635610356012340, (packedPaletteRows 21 0x78804a4025082a8105402892004500a2053090b828541226060f02426804b20258404c08258022a0114404908))] [exclude, color 0x4231a378a7b6046886b74a5b26ba479b3ab8556120132023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4257a01933a438a987694936875a98768a67556120412021430, exclude, exclude, exclude, color 0x3467a0592b93ab675976303715894a2364b2887112045142630, color 0x03172453879b569498b47480572b48a81327b65139215021340, color 0x26749053183558a635a792a31834179678a8206714062142530, color 0x243970943875a689a68853a0779a65071558a65116223023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1264293a7563078438a9758a6875469ba5a7656430112012340, exclude, exclude, color 0x149573a294b80648319874b956a5843657785562301a2012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x417780243395694a7a59b8269b848b6b5a163a755610319012340, (packedPaletteRows 17 0x9880ac10150422810f22008a05c410a120d042a81813401d8414c02258042a0154404902)) [(0x06a7b24b3a9424a563179a8903b612997b5b75695632116012430, (packedPaletteRows 20 0x3a1045041e500924088881440a2121508488282410a20610d0086404308158048b0055404288112408902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76b9224583945840759b3479b68b8a78a326556110316012340, exclude, exclude, exclude, exclude, exclude, color 0xa2453607a85b758794103846536bb432768344b121028123750, exclude, exclude, color 0x5389a478a9470695872534a587152a697396a61120124024350, exclude, color 0x03768594435125a7a62710ab9a2b936584a7956112437023410, exclude, exclude, exclude, exclude, color 0x28475948ab0a47713589523bab7aa79b192b556330182012430, color 0x873629619ab457036348a49318573bb769546a2140225051630, exclude, exclude, exclude, color 0x6a3405413670349b62a2b9564a78467358379871102a5925310, color 0x9567323b690487741862a5469b9a172ba2b9556410315012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b513843a968047784b1376b8949856a936671b55610227023140, (packedPaletteRows 17 0x17c002c10160226901740899400450222091102a8425409158412c08a60152c02d4416902)) [(0x295b3843976804748a51a76489398561a96671b55610227023140, (packedPaletteRows 18 0x2f40058202c042508268057280b9205c88022811104888154242a0a08d00a6105b02112116902)), (0x2731584a635804768ba1a63b87498569ba5b71955610227023140, (packedPaletteRows 19 0x16080b01178027a4025020e5001140888244408e1095050b821340911a016c2036041b00a94408920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x578b94628657043ab576547819b59ab4a749824120126016350, exclude, color 0x79140083aa786584b97349672b642641b382469125013213870, exclude, exclude, exclude, exclude, exclude, color 0x0479a364381785a25378a076482b2a685618a65141327021340, exclude, color 0x264739584ab047576b3a68437846837ba8b6556110225023140, exclude, exclude, exclude, exclude, color 0x398754a7b640796a84576b224397b39182b6556110235023140, exclude, exclude, color 0x072583a4b3a98b74219780a39812a09848b5756112437023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41763b94785a0a95339826a63127853a6986a2a85610451021430, (packedPaletteRows 19 0x26201304175002a015cc01e5001140b8905c442e211710478603c212d9016c20260442a02d4804a20)) [(0x218847a663570734939458a93167b569895864755610221021430, (packedPaletteRows 16 0x2c1016020e841740808a03c421e2095090a8285c122a0606c80b61022a0294812a20)), (0x2178b7496a34053873465aab3169b356a95b748b5610221021430, (packedPaletteRows 16 0x8d0016080b0115410798034a022440114078883c421a108904296403b02295016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x21783345a4960a4959a7878a13496378b745668510221021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x214708a78699b56a357a731698396795a84a856310221021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25940473636a54489566385977963859738b7b7110221021460, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2376ab4778510546384a3919a68746a93a5a31875610228021340, (packedPaletteRows 17 0x5820ba8045082e600d22008a05c482e2217104b8813c21219016c20b6014aa0154816a20)) [(0x41278b846a53032ab354678b64522a4a3189b3585610615021340, (packedPaletteRows 19 0x3e80270053402b9803ca01e4801140b8905c41262051090982154091d9012c20260142a0254812a20)), (0x4156ab9873a40b9a639b56864b2a248a51898235561031b021340, (packedPaletteRows 18 0x1f10098404c103d2022820f280391004502e204f0c078483c2115900ec2026011aa01d4804a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4127339887b5089a3a4658b676a49713a936256210612021340, exclude, color 0x4916884739855306a73155a64795b976736b826120224014350, color 0x412680838349a567397a497567599518a769856210312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x078823b4a7411b70646b23894764a5896b8b317a561a263023140, (packedPaletteRows 10 0x1e81112809882140c26048ac8096042b0095500aa40)) [(0x0158238a9361749684a52b54086b945a056b83915619263023140, (packedPaletteRows 18 0x1f0809420792024881e2807110b8813c302a108f05078243c108a060ec8076042b009d5008a40)), (0x3198a074a439785b14522b38496b49a98bab28595610273023140, (packedPaletteRows 12 0x7c201e00aa900d4081a01448802280d108786054241a090aa40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x039a6835614b892a5643a0b928a57516a517656418223023140, exclude, exclude, color 0x07954a3a43172409b9ab7a56928129b43847b56113827023410, exclude, exclude, color 0x036498b911a204267376a9ba928b7a6997b3656412883023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x497837253264ab5b8413254987651840675198b75601362012340, (packedPaletteRows 20 0xbc104d40268413408798044a02a480f108a86054141a0903042b8185c09299014c2076045300a95014a20)) [(0x76214a93285748b3916484ba67957610765b38275601352012340, (packedPaletteRows 18 0x2f00555006a0154c02a2411110a88454412a20490c028482412220614c20a6045300915012a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x421370a55688a772568679a53983167aa986256130912021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x97463a5285447329b6397585762b0465a3b618b101223016470, exclude, exclude, exclude, exclude, exclude, color 0x431897aa28389567154897a7596a057939a2156201662012340, exclude, color 0x7668451348953247a9a36752a763087654876a5101225021830, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0283975b739541806613a6487b15b29b827827655649316012340, (packedPaletteRows 16 0x2a084cc01e5013120a8884c40921815090b8425414120915030a6805320218114c02)) [(0x27880a349763b498a1ab427856a14563657635275650112012340, (packedPaletteRows 18 0xb10178409a403d022e4801140b8602424261097050b8245c1092060702496805b20218110c02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x79528a619854a073345503786b4695a7a3b1960012143742150, color 0x832a9634351607499470ba75247b70632715356151a62021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26561093856a4059897948a35497387a4654607130221821630, exclude, exclude, color 0x4770a4562b485963915b974ab92423579367b56310126012340, exclude, color 0x19725382905b74678259784a48698359973b656430112012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42570243a865b943784a9a8b7169158872b13765561032a012340, (packedPaletteRows 15 0x56201301134102a043ca00228150c0984834122e0853030b6802b08258116c02)) [(0x94583472b2370861764972654ba1b572b956b9a55630116012340, (packedPaletteRows 15 0x4e021290094088940448802280712038821c40ae181504886404308218110c02)), (0x92713567729b0844b5696b4571b84268a63a13b55630195012340, (packedPaletteRows 15 0x26082701158022a08150092440114078425c122a0851024a6403b0811810ec02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34272056678995953187b46a914883271897356041625012340, exclude, exclude, exclude, exclude, exclude, color 0x0385674791a80442a952495a74579a38a723565131662021340, color 0x487a82b739216439b75a891ba6486758215a756052361012340, exclude, exclude, exclude, exclude, color 0x1397272b50b48469a246a516b59aa56395736564301b2012340, exclude, exclude, exclude, color 0x75a029636288b74736a819593b1a5746287a5b9110332052710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2748498b1605734b8967a51b649ab583675613a95630221021340, (packedPaletteRows 16 0x7e0016080b01034807a083d021e804930008a024422a1215050a8181c09118102c02)) [(0x523a8b1034142757a546093681678594a7b98746b012053623410, (packedPaletteRows 16 0x6c044e008a84054082a0144c02a480f2208890444126204304878185b40298406c02)), (0x41970164b48a53927ba99ab174627a43576ab3765630221021340, (packedPaletteRows 14 0x230803402892004502218170848828441222084702486802b0815810ac02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x127b49a287048593849b8b7415695279a577518a5630321012340, (packedPaletteRows 12 0xac400e082a900d408a9405c90022809108a8483412298414c08)) [(0x24b895346908a7ba537467a15bb79641376731b95610225021340, (packedPaletteRows 16 0x2c1016022a84094103940448802281312098884c410e180d050a8125320258114c02)), (0x421984627b076593864b1ba48979524b95aa59615630321012340, (packedPaletteRows 14 0x2b0051500aa0104501e2111104888134241a109504218185320058414c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1679278b8543036594b753a9428698b64b9683ab5620112012340, (packedPaletteRows 11 0xe0807011541079403c90124401140a8485c212a0a15030)) [(0x86473452a24905398197b6287645b12879b387a65630116012340, (packedPaletteRows 13 0x11a00ac405e022a9017408a9402488022807120a86054242a1097048)), (0x1868273aab7505b9849b76b942a89a5873b6a7565620112012340, (packedPaletteRows 8 0x1c100e022a9009420491004500e1087024))] [exclude, exclude, color 0x86b79a487b5a0456a419b270485458670786356121362012340, exclude, exclude, exclude, exclude, exclude, color 0x039a3846851456a727a3589730ba21b370a9b56141225021430, color 0x34b458618799074a275a3a9742b79a15596a856021352021340, color 0x2787359394b08647968ab4b78924655617a8265110352021340, color 0x387457628631094597483947649a866975a2856012351012340, exclude, exclude, exclude, exclude, exclude, color 0x7282864733a749935a61a3857a93788a2445650016021612430, exclude, exclude, exclude, exclude, color 0x12498657b08a434385a8b72569b457a28776b56320116012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46379536a3b20847571a9828a495146b293895ba5620115012340, (packedPaletteRows 14 0x2b10098209a8035201a840d4106a0154a00e4801140988454211e060f024)) [(0x09452b5384293170663ba7b367891a979b1a96455672416012430, (packedPaletteRows 14 0x2310158028a4055008a6011280491014420a20470c088425c140e0915042)), (0x4a379568834208475715a32ba794146b2a8697ba5620115012340, (packedPaletteRows 11 0x4d4022901330039200450262413108988244242e108f024))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8973714b4816083549365569738a26781569756021425021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9686708aa72b537613540b5486b45294157287941b12013432760, (packedPaletteRows 14 0x2740138805c2035201a811128089105c422a1815090a8425c12160847030)) [(0x1a370489629b85634b477425b9487599635295a75630112012340, (packedPaletteRows 13 0x38086a4055042a8105402892004502e24110c068484414220857024)), (0xa823580965b80473a354172386764ab462792a71b710541612530, (packedPaletteRows 9 0x15a009c01450222804124058813430121093042))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267a17a93505834b384543b67aa948654768456a9b10221021530, (packedPaletteRows 10 0xb04058088c015d080e500f22008a00c44062057024)) [(0x2543086735ba634148a99a4617764a8657389317a710221025340, (packedPaletteRows 14 0x2f08058202c042d0416810b402b92004502e181309098285c122e084d024)), (0x279367a0358ba14a638b1b4637b458653744a8570810221425a60, (packedPaletteRows 13 0x13a002c1016021aa00f40869804ca026481322088604414060615024))] [exclude, exclude, exclude, exclude, exclude, color 0x34980197627584b2a348b5967541a9657623b69150312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1739b6634a0a748873454b8791249aba326985735620128012340, (packedPaletteRows 14 0x740038081c01352022840f408b98004502e2417104988134301a1215024)) [(0x28b7089524a09361376546278969174763838b915641552012340, (packedPaletteRows 19 0x5e802b08058028a4045020e8057300b9405490064415140088804412a1813084a82854122a0849030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0797a431b6b37a89326289604254309ba56395614a216021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0499ab7a568304135765698a193572942567a5634a116012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x15247093a8642a8973476578654a9a6452a23a866530118012340,
    color 0x34658072372a9a478395648a562135996488a795651012a012430,
    color 0x1672a0853834549a64938779628a92847a2755a95630116012340,
    color 0x04725836a748987456a1399206a4952a72832a565611386012340,
    color 0x49237a0392874385675814a8568a621679a1956a5601425012430,
    color 0x436590193874a287983a747283599a163a6278566510412021430,
    color 0x439560178784a3746725a9a586286a996a88a1356510221021340,
    color 0x3574109164896a89a475a94578723a98371286756510235023140,
    color 0x2917394587a608a644a79358a19636587a7584656510221021430,
    color 0x6a97472542390a38713784269a458146956958a65830112012340,
    color 0x2a147375894a086479623a7896a446556173a9826510312021340,
    color 0x1a8243955729307a4491364a577654987359a3216502661012340,
    color 0x03a71394467a2465996554830aa286780529857a6517123023140,
    color 0x2a7454293857184198a37482956a1579a67839755600312012340,
    color 0x257a04394896a9783345762a49968753657812a66510152012340,
    color 0x25710869432894694867a457818a9277a9316a356530125012340,
    color 0x0348a1803569254271469a36185a27849758694a7512053623410,
    color 0x047481136589a572a89495a80771296a095569726532318021340,
    color 0x174804838592a37966941576245892a642a73a785630195012340,
    color 0x433207867924a8953819a3962a176a729865a7466510485012430,
    color 0x1a370258486974693897a37a86a39659a746584a5620112012430,
    color 0x3a790846678485a794534925165269425a7915a6a610331012840,
    color 0x25a4610335089749748587a65356893487a7a9463910221621450,
    color 0x28791337140469a5a687158674a62588a52937656540321021340,
    color 0x6a800819a97642753932a638a1975793827585467514021421630,
    color 0x62058617a39827a3449865970682546397a783a55014012421360,
    color 0x692678503728a3761453081946953a889574a7295012034142760,
    color 0x85a37824394716594183475896126942067679a85601325012340,
    color 0x79846a30455724328a75051684458913879a62799312036126740,
    color 0x68979819437364a2a345457806a4718367985a395601225021340,
    color 0x2a05977253a3948348a6468a71974268397683a55610125012340,
    color 0x4903a5348aa17468736975698a9a6751875687235620912012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2068 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2068] treecertify1092_2068 (by decide +kernel)

private def treecertify1092_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013973582782aa6944b87647031a896472a68ba65621553013240, (packedPaletteRows 16 0x4a100d0206805328049101c409e109104868182304258116b00a5405a44152116890)) [(0x013874529a87b2ab9b85a94b05713947876386985612531013240, (packedPaletteRows 19 0x56202a900d40249801490122809120388414302a121508498184c050da014c10a6045aa0152108890)), (0x02347358298b51a94a4b784703b5b91476b2979a5621513013240, (packedPaletteRows 15 0x5e020a841328068821c409a109105088183405299014c10a6043aa0152114890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3588643745a9a416295a721981a467953676860021032123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8325a0b4742907989ab29354747981b7a037556121583013240, exclude, exclude, color 0x19807625a337ab972353b47966b394a2604657a024115415230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a2b84a952549370678239738ba4156527069b788346113015240, (packedPaletteRows 19 0x5e802a900f420aa043500926017240b9101430260a0704298182c051d8204c02a58042a029204a890)) [(0x13568802473692a6847590743598a9795a6b98a55642113013240, (packedPaletteRows 22 0x2f00554083a013ca00a480d220888444412e20450c0784204140a0841014b6805b20298216b00b5405a44292056890)), (0x04384795228a5b90491a4a7b36586981670328a75615213013240, (packedPaletteRows 20 0xac083d40128209408798044902e280f12078845c302a0a17042981854050d900ec10b5805aa0252212902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x023b495787898ab3a973650747a431b8584a949112025125370, exclude, exclude, exclude, exclude, color 0x09b34a252317a60414832759685951a075ab2b9417312085340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x947682a39a487b4821b57365b8715460657832b55602113013240, (packedPaletteRows 22 0x2780138809c044e00aa90094204a0814c01a5017240691004412a1807090a8423c1229a00ac08760152c0292114902)) [(0x427a33869b9a71b45746b6b24a9517a0567825a75601312012340, (packedPaletteRows 18 0x1340178804c041520268111402389004410e205708498244410a1a012c8085801aa0212114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x285a103244798798a72bb5239a72b938984a556104135013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b3a4104b8a62a53b5689056747625447983b1a96712021921350, (packedPaletteRows 16 0x9c0445202e84174107a04548822180908486804302218040b0055204250152110902)) [(0x27a4037b9a83856496571065749628a1248594a3b413025162370, (packedPaletteRows 14 0x2308075007a403d022a501124008885421220856d00960102c02d480e908)), (0x0165845733b427609b59a649a393264ab50749158912321021560, (packedPaletteRows 9 0x17220489024412a108d030a6045300a1600ea40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x84623705658798469a43a920527a08a637b9565141315012340, color 0x01697354848a840b82b99b3a4b615a90b3a292962131201a860, exclude, exclude, color 0x24908023b863576967985678a87b419b2465474131025152930, exclude, color 0x968304054365b1382186748052b9075687596a5113224724310, exclude, exclude, color 0x27a9508bb239a6567105674879a5129868391a6313026152370, exclude, exclude, exclude, color 0x017864a53254073b78783b46427a4ab0b361889512321021570, color 0x7a3ba28052a41539867b0718a28b97b68954660134021472530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x97a158360354264a1790437a56462585ab868917b012023823140, (packedPaletteRows 16 0x7e004e802702138087a4025022a4411120b6802304298114c02b5803a442d2106902)) [(0x1478a093262497a7864345798ab8a5656702568ba632113015240, (packedPaletteRows 20 0xc800e02128111280992004502e210d09058424c120a084703096805b041d810ec0295805a44252112902)), (0x574038a174a52646915a630857382971679b76389012024823150, (packedPaletteRows 20 0x5e002e022f0057402889044412e2049090a8285c10aa0615014b68023042d8108c02a5805a44252114902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x56719835a9726495863a657462787154348978b012023423160, exclude, exclude, exclude, exclude, exclude, color 0x49385865a264719630479588a237197a57a18a9012025723140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x51068963a69b390a5b3a803741892a854708a4568b14221421630, (packedPaletteRows 18 0x17400b8102c0455202e841330069105c4826210f10438603c210e0917030760853021d500ea40)) [(0x6a8b0978346525731896a53407811725976894560912024124630, (packedPaletteRows 17 0x15c00bd001d202a8215408aa014cc00e5017240b9102c0c160296c8036084302295014a40)), (0x7106ba6559833870423a90374198829359875456b514221421630, (packedPaletteRows 15 0x36801f0115500694034882a2815110a8845441020294c80a6085302255010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x043267a354785706389589163a7a764368a059a121245014230, exclude, color 0x5266b9303874498b847b0b569a3862741845607112025125430, exclude, color 0x0b85aa496974287b9a2b925088b56a205737565113661021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b74923735ab185099428839547a61b56707289aab41213013240, (packedPaletteRows 14 0x2ea017420ba0835022e80492408848341222028ac806608330099500ca40)) [(0x6238007a9482b942716943a49b8745658a178931ab12063163240, (packedPaletteRows 16 0x7c011500ae4811220b8a0044416208709058425c122e084b0143640530415500aa40)), (0x52398072348789a62a5b81043b79465b918679b17a12053153240, (packedPaletteRows 11 0x3600aa840540209804ca02a240904888210c0c0d8048a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x92a8b067659289243b6a63ba745654b97389ba0112053135260, exclude, exclude, color 0x04379356798840a8298267b546b798602571656141235023140, color 0x035560791628a0656984a415892483b8a09a428123231431650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a38407468201323497623598a8756706978597151412526430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48237248b8a919674754aa6259951b809686395b5601312012340, (packedPaletteRows 18 0x2f1009808ba403d0822804730039401c880a2057090b84254141e0615014a64013009d5014a40)) [(0x19748b2782b93459aa8b424587695870576756ab5603112012340, (packedPaletteRows 17 0x38089a104d04268049280392054880e280d108b8821c3022108d0483821540c2d9014c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x92604376ba87564945a53165a96b45193189ab7102023123460, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2803ab851346753984a54562b56471a839248b4106012621350, exclude, exclude, exclude, color 0xa85b424970137b148a475ab97b848ba07925865323512012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1458a0a53694938a89b6978542b46975670782352b23112016340, (packedPaletteRows 13 0x38087c0125400e9009420ba043c40ae0913042a8183b0415810ca80)) [(0x0137b9822548a534ba768a5b73b97a156708253b3a41213018240, (packedPaletteRows 20 0x7d00360426a00d41099802488262413110b8844c412620550c0684834142a08490306640330219804ca80)), (0x41b68093938ba428254724859bb675156703952b2571312016340, (packedPaletteRows 16 0x4c4026021a5015240b8845430261095050a82454109e0614c80a6083302298054a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3492b52a9a87742a6b8041638987a9610676837b5612553013240, (packedPaletteRows 18 0xf2001810ba80252012840940899405c442e211710498604c21020a15030b6405b041d8112c02)) [(0x3b962578978474b467b04163898a4961067a82395612553013240, (packedPaletteRows 14 0xf8001810ba085d022a8045300994014502a205308408283c121e0854c08)), (0x0736482aa46b1972b97394058a87954b6979583b5621513013240, (packedPaletteRows 15 0x56202a900f40249803488122417104a8601c242a1083048b80a1b20298114c02))] [exclude, exclude, exclude, exclude, color 0x01b25937860479484783596a567189b03826756421513013240, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a4598366b8670a2845b3524961b9454a80356747a21213013890, (packedPaletteRows 17 0x13900aa1055040681154029980449026241711068425c14060911042b8185c051d820ec08)) [(0x3155a0864b047188a426834a5bba6599b60264937921213036250, (packedPaletteRows 15 0x5e02069003408a9802c882a2815104a88124212e091301476803b041d810ec02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0469a18453586429a38350682a9b5067691baba134221021430, color 0x863b90a854a6a49705214782785332697694849121034132650, exclude, exclude, color 0x234885b4ab037876a46780b4597a0671a513656113225021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3950667057182549a6385471785987407462398421213036250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83579aa4960b948268743785691946a6570b68355a21213013240, (packedPaletteRows 16 0xc2046020e9003408ba0154a01e480114098824c40aa12150841824240c1d820ac08)) [(0x0a579483b51480a47b35a374b8b81a76570278b33b21213015240, (packedPaletteRows 16 0x9a8055082a804922098a04c4826221310868824c409a108d0146640330415810ac02)), (0x489704a35810a94276357ab9349a1766570b83a73621213018240, (packedPaletteRows 16 0x5c0826022f00515008a0845022e804d10468422c142e084b030680a2b202d8112c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a387178b860b42542685b7395645a60267b565141237023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27a80732398410b5649686419a85936478a70b695651235013240, (packedPaletteRows 11 0x56800b10094207a080c902a441710238420c1206084d014)) [(0x1b28902a854374652a5b6479360839748089b6b95632115013240, (packedPaletteRows 11 0xe02229015420ba044cc01e480f14098903c301e0849030)), (0x1278a4398263305796ba80796ba549758b0589265653112012340, (packedPaletteRows 13 0x159001c0455402290054104a043ca01a4415108a8825440920907042))] [reject 0, exclude, exclude, exclude, exclude, exclude, color 0x034761894b385637b72484029796b4258797a56123951021340, exclude, exclude, exclude, exclude, color 0x41953583967783458b6703864678915b47a6906221012412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a690382923810a76857a7869a53b485670269533a71213019240, (packedPaletteRows 9 0x9a004c40261013021540269105c42161083048)) [(0x8a24409562890a875b47239584ba7b416709b7a35615213031240, (packedPaletteRows 13 0x78108c0135202e840741069405c8806208d0c068480c21260847030)), (0x176732b9b8648036a49570524978a899076293ab5643112012340, (packedPaletteRows 8 0xbc403d00ae501124069105c242e1091042))] [reject 0, exclude, exclude, exclude, color 0x713923644895065763892b065b7908b7942ab56851412012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0483285b6789195043a7974568941a7b7a0a57385621312012340, (packedPaletteRows 9 0x158026a40250826810d280288134212a0857014)) [(0x061345973826874b5a796907a5b21892a9679a315641325012340, (packedPaletteRows 11 0x6102f010d4086a0144902a440912048841441220a11042)), (0x07433846a7591950468a7b56748419a2ab995a285621317012340, (packedPaletteRows 10 0x2b100d4207a011c482e2207102a84814212e0a17030))] [reject 0, exclude, exclude, color 0x45833629927a7604784a271865640864a841969101352152370, exclude, exclude, exclude, color 0x9382a0563898a4b9480ba564a63969b82571656141235023140, exclude, exclude, exclude, exclude, exclude, color 0x71650292853279478508642a684156479467889331012416530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09798785b153b9385440269a4138564762a5486231012412530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b825a74a86239794b67b9508a4815108a9328a3912719061250, (packedPaletteRows 11 0x5e802b010b4206a085ca02e48090c0484824211a060d014)) [(0x179b40b38604a83a582678a52bb5a7656703865b2623112017340, (packedPaletteRows 13 0x13a001c0425400e804930099404c902644091204888244222108d030)), (0x9b5a03983640965653a168547925a788b707861ba712321021350, (packedPaletteRows 12 0x4c204e02270057420ba0815021e804924048a044210a0909042))] [reject 0, exclude, exclude, exclude, color 0x2949867a36a74556835314973859607817498a8014221021650, exclude, exclude, exclude, color 0x84340759672938a87406587135729626595646b131028125430, color 0x08979362a74503a9b2b3a79685864a60627ab36115213051240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a9b088346105b96b357864529b65a456703a8962521312018340, (packedPaletteRows 11 0x26801f0215480aa103d041e220710288423c1406090f030)) [(0x0a7b9524b81a403482a6547a83b71455670865273831213016240, (packedPaletteRows 15 0x16201a8215408aa014cc01e441314098904c4426211310488813424161097048))] [reject 0, exclude, color 0x2867713b18493654b84835906a3795065756496101224527130, exclude, exclude, exclude, exclude, color 0x9467848ab0a77b26028b74a346aba0362571656131238023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01a4063755a22b758432b79a763957467256b9b391012416530, color 0x39605a650763874a4538719a7518279064a3979121423042650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x832a140a8246709563749a57849742875a05683a6513126012340,
    color 0x9a703346776188613524882405a3453a96547a891021012527630,
    color 0x179823857946306a554a90624a87a862089a73296543115012340,
    color 0x842750318176a63789a4603958395a165475a749a421012925630,
    color 0x1a467307483a09827729893856a44a69560825a65625113013240,
    color 0x2418403755a338694a378056745984a9a787a6156716221021340,
    color 0x8534930a7486a8679a40745a9292687a976267156511235023140,
    color 0x2a3486937a15509749874316098a6978a0a674568715221021530,
    color 0x09654237381283904a46849867536174a60275967a15213051240,
    color 0x349764a898132745aa5968079564a290761516386512325021340,
    color 0x2153843579a6967a349a732846a789156476a7858001012412530,
    color 0x384258947a385076456a6705244165907699723869121130238a0,
    color 0x4173503aa987a937284085924363951574692a878621012415730,
    color 0x0a68724a5983147069543587963719a83a09a3686521216013240,
    color 0x0276791413872a686a3a83059295a816547549684a31012527630,
    color 0x367a20478314897a93579235a6851a3569892a850641012512430,
    color 0x327a0878a3159348976493726a941a7a4986259a0651012412530,
    color 0x870993a47583368516458a2906434a319564747a1021012627530,
    color 0x08762738894a134064a299a7435646a6570326a8a551213017240,
    color 0x04514239376aa670879858a4919a874869719a836523162012340,
    color 0x08752738826913a04299a5438754a696570369a7a941213015240,
    color 0x297005683658314a84997a4526647394a738a3763611012527890,
    color 0x078639926319704485a64a8527a514856703a9757821312016340,
    color 0x253607354a89a876397a8704a1935391269786458912024124630,
    color 0x84570a2948a2236793581a07861964576156935895120431342a0,
    color 0xa592234767231460576a88a4794816989a63a7585601315012340,
    color 0xa58a432994825761648684539a713a430572976a5602116013240,
    color 0x5a0420138645867367468793257638a974a894a3a312015251460,
    color 0x963924835617894475868472597415a56702a836a501312012340,
    color 0x39024a6728854634a679a754012459aa856786395613127012340,
    color 0x847043376509a84297a42a5978987656180a35925615312021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2084 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2084] treecertify1092_2084 (by decide +kernel)

private def treecertify1092_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09516743923686405b42aab54949a6b38279057b8a21135013260, (packedPaletteRows 16 0x7c80152026804f300b9103c501e240f110788454241a0a17024a80a5aa011208e884)) [(0x0a2436847873a28b471651836095ba6390287b625614551013240, (packedPaletteRows 15 0x57001e84154109a0455008a481310868824c121d9016c08a5404242252092884)), (0x403b07a2438628605957b6894716759293740a485721138913260, (packedPaletteRows 15 0x5e80130115402b9405c901a220f102281253402d9006c08a5802a42292092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x58996204a8ab34166b79065474736837a8b787b121035135240, exclude, color 0x37981601ab63652a9402847a7b34459a139375a126052423160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78109423784975a6285964a8435635269064a96021137513280, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025a4687b43a6b8a27154365708b2190568978355612413013420, (packedPaletteRows 15 0x56800e8213402791034501a210d102b8605c1426084f02436405ac0252092884)) [(0x085244876b32a9ba6615b365807a2190587a73955612413013420, (packedPaletteRows 19 0x5e202b00574808a0445008a480912038882440a61817090b8424c141a0496c02858022a0212052884)), (0x0124578362743874997ba38956a62b9084764a515631521012430, (packedPaletteRows 17 0x178049a10449026440f108b8823c408a1091042b80a5b402d9014c02858052a0212054884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7058a4809356178257395a09a62391a81a73860421427123450, color 0x403762689476912894963505a885026739758a0121423573410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7931a2463657509a34a6807546b62743078a54978921125012360, (packedPaletteRows 16 0xbc044d202684134109a0424882e211704838125b40218106c02458042902d2816902)) [(0x5987a1438a5132406b2960654789a752948467a96731126028350, (packedPaletteRows 24 0x5d004d202e84134104a013ca00e480f220b8900c420620550c0a8481c10ae048101446805b02218056b00a5200250112116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x02687a516673890a385794513a9693a05438249712512021860, exclude, exclude, exclude, color 0x7124a03698734896649806745569477883751a9251021512360, exclude, color 0x086a87234b61570837ba5ab24a865b807345ab9621321012760, exclude, color 0x0266753881a847485a3a760b3426a0745476a79121521042580, exclude, exclude, exclude, color 0x0258634835790194687945334128853063794a9121627072610, exclude, exclude, exclude, exclude, exclude, color 0x0887654591560759ab964ba63298b870341a9a9721421012560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096543502b3680a75982875613297a9476048a696a21138713420, (packedPaletteRows 18 0x2690134104a015ca0164807104b8485421120855024a80a5b40198116c02b5802a4215208a902)) [(0x08493187a49b640ab75319a7753bab9374027a495612552023410, (packedPaletteRows 23 0x5e012290114208a0845020a804330069204c881a280312018841c241a0a0d048282154092e0294c0285804242212090902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x072365389a78b4284654069b967268941745647113025925130, exclude, exclude, color 0x02443879a9786076153693516769384097a4256112552023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa41706798045569227856932a8489a706984785321135013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58368194267a907617a2506845475a3340867b14a921231038250, (packedPaletteRows 15 0x2e801710094088a014c901e24130c098284c12260847024b6405b02295016a40)) [(0xa8365370b928142574b7a0584657ab82b4a877199821031413250, (packedPaletteRows 14 0x1b40158408a0134c01a500d22038841c412e181709028121b200d810aa80)), (0x813a739076a924168976806745694a75a4318429b012032823160, (packedPaletteRows 13 0x118085c020d202a481522038842c4116108b02456401b02155008a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6372051741519782a28786a8ab4343a85756498021036a36210, exclude, color 0x426184659870528a250584765378a703b6b7473321134016280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x819936402a585463b48a906547762893758b5371a021021712360, (packedPaletteRows 17 0x118407c044600ae8053280592024881a241710238422c120e0492c80b6044b008d5008a40)) [(0xb4298a97837a154623a5806547795ba25686483b5a01321019370, (packedPaletteRows 20 0xbe005e802f100f8086c01254012840940899401c882a221510288600414060845024764013020d5010a40)), (0x5166474023a8a89364839076458925b3568ba3819021021512370, (packedPaletteRows 16 0x5c015d009e601524078a03c481e2117102a8285412120496c80660433009d5008a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024533a9b73448706958676459175895270a6b736521126012340, (packedPaletteRows 15 0x5e202b0053420b9401c480e20970c0b8484421120915042880a5b00a95014a40)) [(0xb467557a238634107634905846a1510695787a399a21228018340, (packedPaletteRows 15 0x5f002f4017880bc205e012300495004a041c901e440b102a8244320198046a80)), (0x374294a556139083b86a905746b9a150938a73856812216021340, (packedPaletteRows 10 0x2b004f4807a103d0212600914048904c14260856c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x813508976542987397359846453741b6a423645012012621380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x284a91985836931357606547b57a67639486317a4701221028350, (packedPaletteRows 17 0x15a002c04450222804b280a9105c4216180f08498284c12260841014a6402302118056a80)) [(0xb79a523087563ba5b36065484627562934713a869a41021412350, (packedPaletteRows 16 0x8c405e022f00978028a403d08068055300894054882210830429640430225804ea80)), (0x2589a6a716984b3b3480654784791394758734baab01226026310, (packedPaletteRows 18 0x1780058087c010d202e840b4085a010ca026481322038823440a20917024080a3b0221804aa80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x697a421998632a5374057752a603758641a698a102431531420, exclude, exclude, exclude, exclude, exclude, color 0x936048653797b645850194893121986467248a0152037123650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01282843736990a4869a9b57b57a63962a067a515641521012340, (packedPaletteRows 11 0x5e022e810f28028843c2126091304238121b20098114c02)) [(0x024738769358854694ab39a015827490b58a76495621153013420, (packedPaletteRows 15 0x56008a90054202a0855009e500f220b8881c40ae0a1104268125b40298116c02)), (0x034a78b4b25889467b59823015a37490a87279ab5631152012430, (packedPaletteRows 15 0x5e200e8405402798034881a2413090b8424412220849024b6801320298108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x065943817389895674b602975b310578a817656142236023140, exclude, color 0x81230496b38a3979480654747b68473893871b9261021712360, exclude, exclude, exclude, color 0x235660aa31875834065489a4758936a77498348101221726350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x49887563b1096753085469246b30428775194a7231521012360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x097a1507788614a3a9645a97b3129289670642855921335632810, (packedPaletteRows 13 0x1840bc0425042e811340289205c42121217048280a5b401d8108c02)) [(0x02669530a917465ba848ba427342838b6595418a4921031513620, (packedPaletteRows 12 0x2a1045041e811330069104c5026240f108988144240e108cc02)), (0x0a68457118b75643ba8752a0931a8280659642ba5921337032610, (packedPaletteRows 15 0x57002f08095009a0424c02e4809120488824421220830c078485c14260908c02))] [exclude, exclude, exclude, reject 0, reject 0, color 0x074486a958783932a79307a62915285a94564a9131027124830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b1a5067903567585874692ab83826a0b739a8a231127912350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x432824a89b17904b5690b568697a570b23995a635631621012340, (packedPaletteRows 16 0xac4026020e9015280891014421e20950c0a8483c2106084f024780a4320098114c02)) [(0x093b3287b9783044a79675a9a2486297380158ab5641125012340, (packedPaletteRows 16 0xac04350426811340289405c880e240d110388134240a108f048782134052d9006c02))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x415a3427b33ba58a499b479284b05a329837156021751012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x632845a1b34829360574674ab2a73648956a748101025725310, exclude, color 0x2147256978039854065474b78930926885361a9631521012370, exclude, exclude, exclude, exclude, color 0x7b05735874a5b26465041a4397832657219a890182031213840, exclude, color 0x93a68a31a76bb56906845568744235873b14880251021412360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa146604a57392473836870854678a95852a97b81932103151a260, (packedPaletteRows 8 0x7a04149012440d108b88114302e0847024)) [(0x098a4b35a98373b0415982ba56b1a98356ba067a5624112012340, (packedPaletteRows 13 0x11a007c2025402682093007920144412210f0c028483c141e0907024)), (0x67a98a102867341299a67085461736a534a27497b021038438210, (packedPaletteRows 6 0x1700934202940444096108b024))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a57410b85a438212348076453a85952a869a80721031b37240, exclude, exclude, color 0xa42805ab5a694b68650783187b256172455977b132043143680, color 0x512a03937569b2a65808547b69a573b9268719b621031713250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b995726718a352958580467a5b963a2b7a6b8b321031617250, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47270b9a62a33097b1645b269a935a827b089b465613416012430, (packedPaletteRows 8 0x4c4056011e840f4107a014440a20843024)) [(0xa1436429b57670a39237a085469725902b737a818b61421015360, (packedPaletteRows 8 0xac4056012e9017280491034482e1817090)), (0x43908b6a537678341a4870854619b261837b75396a21025125340, (packedPaletteRows 12 0x4d002e202a841740299403c90264401110888444409e0905024))] [reject 0, reject 0, exclude, exclude, color 0x2394a02b65b3763a4857652b9819476878a6b56013512012430, color 0x092731a44387638986a9a8670b7a8079497b265123416021430, exclude, exclude, exclude, color 0x56876aba936289417ba908546b7a48273a48b40121025125360, exclude, exclude, exclude, color 0x954809aba8346163b40654818a231687a5b6986321025125340, exclude, exclude, exclude, color 0x8435a6b7536481b584086455b924183717b3a90721026127350, exclude, exclude, exclude, exclude, color 0x5380a82591378a465908546a64964ba76417579271021412380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a83594691670426b78427a438b2976b4054b89b921561018520, (packedPaletteRows 16 0xad001d401e810f402398054a00a440714038901c440e208710288480c10a60491014)) [(0x039765214b26309845a18374b467178936053748a912562087510, (packedPaletteRows 10 0x2f01074203a0424a0224417108286024212e0905042))] [reject 0, reject 0, exclude, exclude, color 0x0237859a46640a649174873829a8697094a3759112551078620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0184572b5736546a6308223a6486b47a3468179a21571018520, exclude, exclude, exclude, exclude, color 0x8094693355a684671a071135b794768372a59a0215042823610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43866758b91340276540754695487209738ab138b721521019360, (packedPaletteRows 11 0x4e021300898023a404d022a805122068845440aa0845024)) [(0x51b340876aab7953b57075462658469a24874a619021021412350, (packedPaletteRows 11 0x46202b08114803a105cc0225007120886054142a0907024)), (0x24b38478311073a5a6708645a97166a0537376949651228028310, (packedPaletteRows 11 0x5e800b01094204a045cc02e50172405910544222204d084))] [reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x047538369286976914750865715408769726aa9112332025410, exclude, exclude, color 0x9530983954270672430674524b51a7b8657b9b6181326128340, exclude, exclude, exclude, color 0x4b5907b5876a987a0674528754a5924816a4b60821021412370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x9276085431837a4924a8656047a482673169865702310251a5340,
    color 0x3148096a7a531a43872a456047971425798679850821026526310,
    color 0x24553170a961846836a43654a98673045877839a8a01221725360,
    color 0x07249965353634a81895a56047184253168a78466a21027172350,
    color 0x9120437823787894569755065a3624596a7864a1a021031613420,
    color 0x792453819a870a6873a0654869a47240567a34795611321024380,
    color 0x0a147439896572a63526795a103a759280a976956513421021430,
    color 0x29087819697543601753606547a68455a98143795a31221428360,
    color 0x02169830a5933689787569576446547513a538427a12012421360,
    color 0x4179382a39856074aa3656792a49872369a859735601521012340,
    color 0x861a09584583267494553071349757a3264937280712061263850,
    color 0x61a958208297385a569065475987627a648347697041021412350,
    color 0x27873a4694538045aa902789a698359078a416276513152012430,
    color 0x972a68342317018a58756047879a6052638468951431421052370,
    color 0x27a56398634091a98a406547a8475340758895a35711226026310,
    color 0x014792a35878504963a8956a627892a6950358715641321012340,
    color 0x7998a2403a275347848390754626a896435a856a8011021512370,
    color 0x0346685382691a7933957570469459527a8741a8a721021812360,
    color 0x2a609647378a84301a6435464578953a687783151901221527340,
    color 0x986475a0569aa786154078354359232186a1a6398021027123650,
    color 0x263445a935a07147963630799a563087645594868711221025430,
    color 0x633580725a149739a84085465769a4a6837a91388021021412350,
    color 0x43087961869727985914a570466583434516824aa012032523170,
    color 0x251a63a77293379469465460588472a8a37a83955601125012340,
    color 0x95307a355718297468a966704549a461378a42830812012621350,
    color 0x1a0329586587639879a560487624592634738971a741021412350,
    color 0x4a0420687a6937535647813a579a8a65279981328512051291640,
    color 0x3598a0a92716378795407645478595a96386318a8021021612370,
    color 0x4738191938a430629760654782a79704a38938a15a61221028360,
    color 0x853760738a14395a37807546485a75a2648961486021021412370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2096 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2096] treecertify1092_2096 (by decide +kernel)

private def treecertify1092_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x013852783ba9a695985b63a907b1692a354767654b21021712530, (packedPaletteRows 14 0x3400d808ba4044a022480709038184c090d8408c104604228819240e908)) [(0x0254698a376aa5b3341851730849b382754766478a21021712530, (packedPaletteRows 18 0x34013900bc044d402e811330049404c50262113104688154142a0916c20b6084b0219600ca20)), (0x06ba51783438395b285b97320984891b75476946b412012721530, (packedPaletteRows 21 0xdc000d0035201a840d4089a0154c0125015240a91024301e1207048a6805308298212c0865105248292214908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4153093b8ba68532b658724baa3714547698a7a012012421530, color 0x0328747646b650795425a984b7843b95a7ab856131832023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98652730864436a3698508374a3b98547675a0a121021712530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x647b4153a9a7a64b72938056742b6793a06585198913221021340, (packedPaletteRows 15 0x3608129009408b9804ca02e4407084082854121e0490c0855804248152100904)) [(0x5b720642934ba4b99ba6106584498a71632878577a12035185240, (packedPaletteRows 19 0x1d20268417410ba045d00aa480522068a004441a210d1023860541426061302436101b02016006904)), (0x5374a1097843295ab82530568479a84a24b9791a6413021821350, (packedPaletteRows 16 0xbc102e022e8417220b89044210a0917030a81254052da00cc20660402c0194416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x54a2043ab8734ba672980658483b766237759a8112035165240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x632790528347a758a20758418a6b841b36ab8b0412035631270, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723643878ab25a67a17320ba43861649394b7465b802118014230, (packedPaletteRows 16 0x7c0434a016481512058604c21020a0b04898124c0515900ac2056082b0215500aa20)) [(0x61489731578b9583ab93203659b438b94b18a4562501226046130, (packedPaletteRows 16 0x6c4056081ea003420798054881e280f12078883c421e204b08408283b2029810ea80)), (0x8245938775349a5ba17320a9423b13b97ba574566702112014530, (packedPaletteRows 15 0x46802310118208c0846022a84151209860041419900cc206608230219500ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0419a6a7768850b78349478a2a92462a6038556132961021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0266793553848369a4598354760279448b739b741912112027850, (packedPaletteRows 16 0xac1006012a8417402892034882a24131025860540c2a0494c8066105304295016a20)) [(0x315270a47945689b482b3b49580aab480b1529875612319021340, (packedPaletteRows 14 0xf4007880bc083d201a480d140888234301e120f0846828341229500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b52673a318849b94a587250364518042678a3941231a021850, exclude, exclude, exclude, exclude, color 0x0a5856a41430693254864359ab9a1729606b979212814081250, color 0x0268494a36a0713768453a682a833798a089359712114024760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2149aa23896b08974376878ab1679bab872963565601321012340, (packedPaletteRows 15 0x16022f0095500491024482a20951026824240c2e0488c80b610230215500aa20)) [(0xb5496a37379408412915848596827657596301656a13221027340, (packedPaletteRows 18 0x2f8017a00bc405e08230117804aa8054c00e5001140a89054422a209510248183c05118408c08)), (0x43853279a5279a531948a8914372a38b7165a6580601024142530, (packedPaletteRows 16 0xac405e011a804510468814c3022121708478245c09220290c80b61053022d5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x18297754a83b8b7b54a9b983972a40827a29a56034115012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037a8479428a561a4348705a856475038a21556123662012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5246783938710a45a94905746249867730968165b612132023140, (packedPaletteRows 15 0x2e8017010b804aa1044c01a501114088814c142a060f024a6405304298110a80)) [(0x4a36537478b10765b6820856b49a4b88b03a71595612132023140, (packedPaletteRows 16 0x4c404e022aa0154802a084d022a80572203884444126090503096404b040d8112a80)), (0x32486934695b05a8492587049aa587b70b352165b712139023140, (packedPaletteRows 13 0x78082a0444c0224413102686034241a108f024a6405b04118114a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0239557147874068968695267438398570a8656412132023140, exclude, exclude, color 0x02484373651a989b9570486b7864738b521656b512139023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06393a827824480924919743a8a4967875a60ba75612163013240, (packedPaletteRows 9 0xd480ba013ca00e2045024b6802b2015820ac08)) [(0x097a253939a248058271854796b486763a8907685612135013240, (packedPaletteRows 13 0x178089a044d00924817108288224301a1097048b68053202d8208c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x3a478092452ab369377853a187b929a784b5456012195014230, exclude, color 0x0ab9719463a273967575084592b634a526b164a135021621370, exclude, exclude, exclude, exclude, color 0x01457563ba46705894a894779b3843975097aa8221231013560, color 0xb68a57b36b705a95273058459a6b7081698939a121263023150, color 0x376542627947a64b40a95b295b741956a7b5aa8012332035640, exclude, exclude, color 0x079862b8a69a41a9341b9089a4388306baa3556421261013240, exclude, exclude, color 0x073943528464a09b565736469ab773a59ba6256121291013240, color 0x655302841ba26a5407618959a35b83b264a8779124031463250, exclude, color 0x04458279a960865b83694a1a916518a590b8256321253013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x649854a035256792167058341a7a298a81639b681013024324650, (packedPaletteRows 12 0x7c043d0212805122058902c422e2055084b6805b081d8216c08)) [(0x96a58346b3075616542a510897489ba3097862b77b21231013250, (packedPaletteRows 18 0x2704098088a8035021a805130088a054442220570c0a8485c21120915030a80a234029840ec08)), (0x41b76093348a56a38b7092453625a81512748b6a9827016512730, (packedPaletteRows 14 0x1b20158204c041d20068411240b88144302a060b024b6801b082d8214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x590a43563498727a5b4ba5676895180637b6269021234714250, exclude, exclude, exclude, exclude, color 0x86359a67447051674504176b2279460b8aa829a321231013860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x866739538078415742045685b3a24a0769b4694221531013720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x627a8473695b38928310437195359b218956b456b901024124630, (packedPaletteRows 13 0xf28059205488162811110888444409e180f084a6403b0829820ec08)) [(0x0b2a836543479a9178a285790417a5839085a7825643112012340, (packedPaletteRows 16 0xbe005d401a9013420ba085d022e804d280991034300a120d08448241c09099014c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x3157432768694a8b464a85169458807356b8a56021231013240, exclude, exclude, exclude, exclude, color 0x3ab52126b4835ba465207986384317579175a06671042142530, exclude, exclude, color 0x0356ba849450629b93865b4296a8879150ba856141223023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217469239a4b06a743817a07485bb84870251365565132a012340, (packedPaletteRows 13 0x118049a40550426500d120688834421a20930c098484c212e0915030)) [(0x7948234a85a9ab7664139198045ab580a82563565621321012340, (packedPaletteRows 11 0x3e801f100f8207c0806011a8413402492034882e2115048))] [reject 0, reject 0, reject 0, exclude, color 0x3862405a78b3794156b371264976296578a2b56041351012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0193a432685b3409479858b4612946ab5923a7a85621851012340, (packedPaletteRows 11 0x564003008d4807a0154c01a501512078811c301a1097024)) [(0x02a3486b37a47695b5793159086297a89021795a5641325012340, (packedPaletteRows 12 0xad005e080aa01742079205488122809120488444212e0617024)), (0x0a83487937249ab5b597315908621a42908177b65641325012340, (packedPaletteRows 12 0xbc1055202a840d408aa0144902e4409120288234122e0617024))] [reject 0, reject 0, reject 0, exclude, color 0xb31927a46a45693758ab691a193540576895856024172012430, exclude, color 0x02a83159374478a7593a70b89b45b7058a91b56142351021340, exclude, exclude, exclude, exclude, color 0x9276039b4a30481374a17566ab27a279b057a1b413621062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79853076a9374986245034285658a9116457965ab412013213780, (packedPaletteRows 10 0x2b100d402a94044880e20490c0a8485421120905024)) [(0x4b978a40567a687424503829563869a193274796a012015213780, (packedPaletteRows 10 0x171009808ba802d202e8207408ba013490264411120)), (0x56367a40b75aab94245043295643ab11932788969012015213740, (packedPaletteRows 12 0xbc403d401a900d4088a013cc00e500f14078815c242e1095050))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4976940b3696a57246107824557b29b579a5705312031213640, color 0x8390a8565132647587467098a465713865a5607123012421390, color 0x4970843675a56782455834636a21136472a698a012018213750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75081b973643852935a9a2047885b49a437b5ba56012012421380, (packedPaletteRows 8 0x7c103e0222810310818824c242a1093014)) [(0x4a0863473584567926827804959571316974359ab012012321680, (packedPaletteRows 9 0x98086a8055082a82154085a013440a21811048)), (0x06589546ab4a038324126934ba34ab11786907bab912512026530, (packedPaletteRows 11 0x45080e810d40299802ca016441314098843c40aa1091030))] [reject 0, reject 0, reject 0, exclude, color 0x54701365364872859a2b95789375670438a9494016231821650, exclude, exclude, exclude, exclude, exclude, exclude, color 0x02185673579b683a626520764938570918ab1b9912332085160, color 0x28960a5477a98a683894a07a956407815657365131223023140, exclude, exclude, color 0x84b670a379672964298b4a3a3718163580968ba014214321670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb5733aa7499085613590a843721872a2578a94658902114214530, (packedPaletteRows 16 0xbd005e201b0417810bc045e012a900d22038a034480e21050849824340c1a0481014)) [(0xa73896643b80b72359817a453bb29755618704650501224124630, (packedPaletteRows 17 0x15a00ac4056082b0115804ba0425008e601314098884c4126204d0c018484414220903030))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74a89a274a9158640416879389749b032562b56231631013240, color 0x0457686870a6214936a5947275a69417a0594a9131223023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x18a982634375a50654937024987692a7089a5a656543116012340,
    color 0x2457390743892a65148627184a693a78a5673a635601251013240,
    color 0x062874195839a36729a639380427361a957465787a14012421530,
    color 0x0a24731484792a689836a987055a69776032a8156513921021340,
    color 0x7a401863498575259819a20764385a46394755174012032623180,
    color 0x34809a36856aa451742592097468617485683a159712032123540,
    shareMany (0x867349b1ab95584312493963a1052315754ab456ba01226026430, (packedPaletteRows 8 0x7e0046202304118108c0435201e500f220)) [(0x6833b59a726557349a41710749a3a71299a564562401224016530, (packedPaletteRows 10 0x23800da006c0445202284114108a0445008e5013220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0514874a89739764a36257420a8968a2a81763a96512315021340,
    color 0x3275064314a67893853719876aa89729a25614656201024184530,
    color 0x28376049945aa468a68589a30449a750781563756511223023140,
    color 0x1342969458a76947652837a4597a584a072869836502113013240,
    share 0x572703461658897aa899038451649a2281976465a931025124730 (packedPaletteRows 11 0x5f002f2017880bc085e022f00975007a405d042e810f402),
    color 0x064725a98a920512567931467839786786390a835641251013240,
    color 0x56870614347356923a7207359831a984a875182aa914062521430,
    color 0x239364a52687344a18510873697862964897557a0791021512430,
    color 0x0589249768a29567421a817403a57a634a35968a5631261013240,
    color 0x084983272743a546567199a658044a77205813566511326012340,
    color 0x43861985954a30a72859776183a29366a08195647001224124530,
    color 0x79689270532a8346473018649546a8525a763365a01a021512740,
    color 0x064768a9369a372a7857581409a24788405363945911221026370,
    color 0x543a86a73480a623879165789a627137941604659001225125430,
    color 0x179229533a47460563a477426981a5947869a86a5601351012340,
    color 0x36479016a49209485378265837a4a8728719084a7912513051260,
    color 0x68743729839a450695a144a58629187125789a565601326012340,
    color 0x2305789454614617a968a1095267538395a8798aa012032723410,
    color 0x46a730847308965329625379487451a9854a069a8912112027630,
    color 0x28a13869a746583574614975089a4277293a685a5603125012340,
    color 0x73304865240967845729867341479a8295860a895612153013240,
    color 0x687a4923979408a72560583a694968a8026173755612513013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2114 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2114] treecertify1092_2114 (by decide +kernel)

private def treecertify1092_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0638297a427b490a34162564397875b1670ab956b951213015240, (packedPaletteRows 16 0x8d0056009a900d408898044a022481312098844c41121810d0036013ac029440e902)) [(0x3425620747890b938193b9865b741566370a9385b754112016340, (packedPaletteRows 20 0xac0125202a804f280591014500a240511028815410a20493014a6801308098204c02a5805288292414910)), (0x628431097a760842894b374a289591a56703b586ba15312051340, (packedPaletteRows 14 0xb800d8206c0815080a8049280a8603c14220496c0275804a88092216902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a43927158a5496659736507497b462871ba3ba132021641350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a3970184370539624a55486719a5980a7b62b6214712021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36446851bb8559479a23705684a79290657179367b12321021340, (packedPaletteRows 20 0x8c805d201a840d408898024a022241110888824440ae181708408282c10a60614c206510524801208a902)) [(0x724ba13a089768935689706574a74956428391854012021521370, (packedPaletteRows 17 0x17a003a015cc02e500d240b91034301a085301436804308118046b0065101a480d2090902)), (0x93478108485a43b6a27b6065742ba6a7b58b71385615221021340, (packedPaletteRows 16 0x3e004e802720138209c024e008e900742079402430020a15030080a4288012086902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6938a019a675332b67056845282438571785a75419021421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2796730b8619059ba538710863a9b6a9a876b4565b13221a21730, (packedPaletteRows 13 0x118802c105d0212804730009204430120848c8046102304115008a20)) [(0x28419b736514074836a85a0b835796a780a414565713225021430, (packedPaletteRows 18 0xb04158103a10450222805730069405c502e2413108b88234241a1095050a6105b0425500ca20)), (0x096a7635741983b6532471540896b592845933844912721021760, (packedPaletteRows 15 0x56800300974089a0134c02a5011240a91044501a2114c80a61053042d5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0652875543a47069314668752a9817485084379321213018460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024a64656932940b81b7a38a746515b5760b37957527113013240, (packedPaletteRows 17 0x15a00bc0115080a80552809920448812240711048842c21260a1102496402308218212a80)) [(0x092b77852574a30b813a44652a791ba567038ab26934112015340, (packedPaletteRows 15 0x5e8026a0134804a084d0226805122078843c40a2061102426103304298054a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x7b6380343a55698258a705674815a6386b7839a114227021350, color 0x2435602778929b81468a746537a592a06b583a5114613037240, exclude, exclude, exclude, exclude, color 0x72a647b138754425a88546279a14567036b2a9b018312051340, exclude, exclude, exclude, color 0x0878b39244a081453ab264578a4667b023a8556751312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x923a78627a8403764519335986b95129587687455601416012430, (packedPaletteRows 16 0x4c104e008a90054102a041500a26015240a91044420e1206c80b6105b0091500aa20)) [(0x142677a39834b946851b6352a92980a9576a96215603881012430, (packedPaletteRows 15 0x27001ea0094204a013c501e210f102b8605c142e0847030b6405b0091500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07183437794698a9862a2a603381a078a426756192416021430, exclude, exclude, exclude, color 0x08267644138b309349a85b6a2a15576029ab898136412021430, exclude, color 0x34278348915a974a9b2ba855790b83499485265101532023410, exclude, exclude, exclude, color 0xa375786b4470a51b42097b88592048a5b4a1598132123053a70, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4752703938146159a281067589b8693876289b475612435023410, (packedPaletteRows 15 0x3d081e810d240a91004502e210110468603410aa0615024a6405304158054a80)) [(0x4159787368340159728a09b175b8923079839b485612425023410, (packedPaletteRows 15 0x56041a90154101a0434a02a220d0c0684834212a0a15030a80a2b20158054a80)), (0x425a7039381481596b21087569798936782b96475612435023410, (packedPaletteRows 16 0xad005e009e8105402a98054a022480d22008a004412e2051042a6405304158050a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08934174628038a542768595696a8530752a6a9314112027340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x467a35b878a9970228980375a6b94026479195285613145014230, (packedPaletteRows 11 0x27001a90054206a0435008e6007120880a5b4029900ec02)) [(0x837a0984ba2778b64162b5a90869710587694b255651412012430, (packedPaletteRows 16 0x3e0016042300475003a401d080e8207408b94054902e108f050782113201d820ec02)), (0x4a78b5427823370a638208a56b9b70364a7195385612145014320, (packedPaletteRows 12 0xae005e401a8413408aa015cc02e2813108b8825c408a060ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa210968493779a467575084b97843a263841640132021621370, color 0x8233a07b54a757840491865b165a872367a3446112024523710, exclude, exclude, exclude, color 0x61857b683744705758039649a40b961534958a5221213013870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31a59086740758b8942843b96546aa9461026b396b21213013280, (packedPaletteRows 12 0x7a404cc02e441310878483c212a049501476803b081d820ac02)) [(0x7968a51b345a862b5490974536b27423718138696014026327150, (packedPaletteRows 16 0xac803e00aaa0134809a042c90224415120088854422a209510218215308298210c02)), (0x5718486034a9571b34906935182a794b652b92a46a23071512430, (packedPaletteRows 14 0x1f80018105c013d082e805124028845430261095050b82143402d8402c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3675846827a2654770a3b81a81492685153a6b4012123053670, exclude, exclude, exclude, exclude, exclude, color 0x4a51036a907583584a7834b8b498b620b649373612123026150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a2426b73a3b988517478952a39ba1985a0648b55631412012430, (packedPaletteRows 16 0xae005e201e8215402494044881e2205102b8485c211e0a0d042780a3b20158404c02)) [(0x072a24b598370a41895185749a6a989a7b0973855634125012340, (packedPaletteRows 13 0x17880ba403d081a8117280491014420a20870c0b84813202d8216c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b18398a5490b52aa39748b748279180398b156142523023140, color 0x49a3473857b51267897a4531b9275980ab589b5028114014230, exclude, color 0x031a4b4936528ba5958ba038a94708916958b56123245014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3967845890aa413802a495747910a6989a83756271312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x392704ba487ba87919638b589204746802ab763b5621319012340, (packedPaletteRows 8 0x3c405e04068409280486054141a0843024)) [(0x48a270933769085a6317b287ab959a2196280b865651315012340, (packedPaletteRows 15 0x26801320098804c1026042290054108a0434881e280f10878823c40ae084d030)), (0x9284439a7a630754381966240597a78107258b265651316012340, (packedPaletteRows 9 0xf8809c021502225011240489024422e2057042))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a48657998385372437a7360598351789a94656112426021430, color 0x2b3743a68750b8359387650747899056a88b5a5114221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04b428756293174b85a933950796a79046ba7b695613521012430, (packedPaletteRows 16 0xbd0056008aa0094204a015cc01a5011220288414411a180d09078420c10a20611024)) [(0x08947823423667aba59b635908169290a17b7a495613425012430, (packedPaletteRows 13 0x15820bc013d402290114088a0154881e240f108b88134141a0847030))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2168a837429374a9b3a66b44aba0931783b2956091612012340, exclude, color 0x3984527483256176a826795a597035986974856012431013420, exclude, color 0x977203a34826b1568468902ab5089673b347956412551013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b0763a9463a168724578902a694b3a2574a98458412031213560, (packedPaletteRows 10 0x3400d500ba403d042e804f11068842430060a03042)) [(0x56799630a7b6ba71245037a94614b48157234a258012013243560, (packedPaletteRows 13 0xba00ac404d401a811724098a04c48262113104988154212e0a17042)), (0xb583402936a50489273a98746b79a1567806875a9741312015340, (packedPaletteRows 14 0x2f4017900bc4056042f00978025a082d021a80512804884140c060495014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x249a0714b9786ba3b905674b78a93678718a968164221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a382479974a06691437546a98b68165870839a75721312012340, (packedPaletteRows 11 0x55082a8111402394034880a221710828812430261091042)) [(0x0238653ab77b49538191698504841970823a46784912526026710, (packedPaletteRows 9 0x15802aa011ca00e480b220b8485c21060a15042))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x06482438a750223a78a69748557657603759a9a114312051340, exclude, exclude, color 0x07976344a510b4b2a327549b4a2897a039a5765112663023140, color 0x0ab859359ab1326486b1a9598a278690346b549612325028310, exclude, exclude, exclude, color 0x038684673496347995a3802871170354a4978b92126190a1620, exclude, exclude, color 0x02615875a6549437828027aa6387a4567459a39912019461520, exclude, color 0x06753349802a6594429685717a7a193053a97b9214612071340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x986a03263b478531759b2a5796156a579b0579267b43112012430, (packedPaletteRows 16 0x9d0015202284114108a044500924801140b8885441121815084b82824108e0615024)) [(0x24390465b88a97a187258a79241567a5390b79839b34112015340, (packedPaletteRows 12 0x2c40160092900d280391004502a2417102686034241a1097042))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0235a61b44708b27635736a285a685407865b89143112025430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b73596740b421939a364575791657806b579a9241213016240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x15476306297859a4287a43a9268954a8697a93756502113013420,
    color 0x374170289a56a459691a3986470542a0671859765621325012340,
    color 0x4390381a9847947a57286560846742635a77a153a012021521340,
    color 0x347540689a9675692a4a03756896a281479715348512023123460,
    color 0x3a68073a928649536597208495737285967a14562a11024148630,
    color 0x827a90433187058243569526749a61a56707a9269614312051340,
    color 0x3248506a9874a95156974073958a5497a21618377a12023123450,
    color 0x014328546729869a456a39a408a969a0517738a55621318012340,
    color 0x034878a6437a2406a2992175a8789563840a96486511932023410,
    shareMany (0x72153a971946973658442768596a5a83570b53829b04612021340, (packedPaletteRows 6 0x23008f8022a1045022e8051220)) [(0x5b389847472a3921a5972958a41569635b03a728ab04112017340, (packedPaletteRows 9 0xd8045c0135201a840d410ba04350092500d220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x05941a79824a3526536738059a465a689419824a6721063138250,
    color 0x07a743295634a892586189720a368890716a41596521435013420,
    color 0x4935378687670451a42a06138775a064a858a4952912123053470,
    color 0x0847827254a8969516a4975a082a61a0972639755631315012340,
    color 0x746a306592838497a318409a246545815a6988755621312012340,
    color 0x5aa97086463504a8249733862a755614780874929213512016430,
    color 0x092785a33854a847148a729a067266a0298937255641315012340,
    color 0x0248a58929a3670146337618959568a2570719485613421072430,
    color 0x58a086373638a79275429604537956415874a5920711012426830,
    color 0x3756076253049a2418378a5426a98156870896279a41312015340,
    color 0x26790a35458aa38153961304679867998762a5468712024124530,
    color 0xa79a0934789287a5614824387a691565670356825624113013240,
    color 0x85296247a43641a8376487395a9151802567a296560398a012430,
    color 0x3463706947810756284a89354687a29837095a185612125023140,
    color 0x9528a027850654734a146a9732834678350546393912119068520,
    color 0x869423a2763a8943185289a37673915687059a466701412012430,
    color 0x1230578563784a9376a68a2405a49098217278655641315012340,
    color 0x4790788359063a6413538a265773a156780a98475621412012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2120 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2120] treecertify1092_2120 (by decide +kernel)

private def treecertify1092_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8139409566474a3927b3432ba9a5976b8a6726a55610712021430, (packedPaletteRows 13 0x11c008d0046082301118021a800d0202208709048215b080d8112902)) [(0x7a3951093b562a793867502839461a35647627458914012421530, (packedPaletteRows 19 0x57001f0115480aa1055042a8057280b8605c241a0856d0086105b022d8040b0085105a48292116902)), (0x753854016a9407933829a265871648567509b732b914812021340, (packedPaletteRows 14 0x1f010b4805a0154a00e4409120a86054240e0484c20a6045300a92416902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x42397683561389a8196565a34a872507a854679120124042130, exclude, color 0x8744396a637965437258214ab5980765a253756110a82021340, color 0xab630318927457675a623ab1459356476b74a29012012451630, exclude, exclude, exclude, color 0x327904389a37b18459a128375ba38ba9b195a56420571012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x387796b418950b9724385a13b9b26739b84704565615221021430, (packedPaletteRows 19 0x1e800f10114108a0425009a6001140689034441a20950904821540c2a0294c8046105302295014a20)) [(0x2b6a83876719039873a5617a39893579a45804565415221021630, (packedPaletteRows 18 0x2f80058202c045d402e9017420ba085d0212804d280a92004501a108904278124b022d5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x21479b7668454ab639693a8583a79a0b4745687310221021430, exclude, color 0x941080654a97458378542587957ba6712083ab0123913231450, exclude, exclude, exclude, color 0x328504697545736437a682561b5846938787b79120132012450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13b45627749b9683a783424586b86940657827ab5630112012340, (packedPaletteRows 18 0x70403808aa101d00a64815220b88434409e18050909821540c2a0492c80b6105302155012a20)) [(0xa27580433b17b475843b94869719586785093b586512912021340, (packedPaletteRows 19 0x57002b4015880ac1056022b00454202a0104500e180909038425c1219900cc207604330099500ca20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xa13858b2b930457684935679427838505679b79421621012340, color 0x325699441850879847a38768275676259763556104123023140, exclude, exclude, exclude, color 0x9485356a707462614873a8552618a5768b97567101223023410, color 0x063911b74b70a4a98b3568771486596086a9398a74813031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b48736b137a04ab6a837794824569b8650a82575615312021340, (packedPaletteRows 19 0x4e01069017420ba085d022a8051240691004502620871021842340c26048f01446402308255012a20)) [(0x012b9536a7959743637ab2604945638a147748928b15012421350, (packedPaletteRows 16 0xd0056201b0415480b9405c9016240f102a860542426090503068121308298046a20)), (0x512a67306a9829573875906852456834169b986a9014012421350, (packedPaletteRows 13 0x17802ba013cc00e440f11078823c408a0854c8076101300ad5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2396704a8a7b14894687261b98136b39678a48725610a32023410, (packedPaletteRows 9 0x178043a400c9002208902456402b0215804aa80)) [(0x01589364a3b591764722a57b678a57a0168b239a5614263023140, (packedPaletteRows 17 0x11a00bc01250806805130089404490224407110b8814c30260917042b6404302158052a80)), (0x23867b457391149b4798b365a91670b8469946755610223023410, (packedPaletteRows 16 0x2c0455020e80573006920544202209710278483c212a091103056402b02218054a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7ab265ab9351467950764352b94031281496b9a012637423150, exclude, exclude, exclude, exclude, exclude, exclude, color 0x47690457381189525476892687a864758593656310223023410, exclude, exclude, color 0x023588a671a752547a038a793663a1759875256414862023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38469b2a4a63795225313496a5983026587b9a765610154014230, (packedPaletteRows 14 0x2380114808a0845009e481312008823c301e0917042b6803b201d8108c02)) [(0xa69832bab486498373424596185960365879b2755650112012340, (packedPaletteRows 18 0x2b80158801c0456012b004f4206a011cc02e500924008821c40ae1805090b84224121d900ec08)), (0x361a053927489786b764973a89a4374b5981852a56202b6014230, (packedPaletteRows 12 0xba10350422810d402a98054a00220930c018215b20058110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x157875a9349b374821b6825929b64038674b6948a420135015720, (packedPaletteRows 15 0xe020700474806a082d009e600922008823c40a61805048681853402d810cc02)) [(0x7a8523b0346a751b56802467943a24567a8ba1548621031713520, (packedPaletteRows 15 0x3e021f0055480aa084d020a2413108384234121a084902496804b08218110c02)), (0x47958a6034b4962658101354178b563479898253a012072327610, (packedPaletteRows 12 0x4c0426009ea01724088a05c30060917042a6802b08258116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa26068354897534581709759a441967897841b9132062126350, exclude, exclude, exclude, exclude, color 0xb3a55867b17462814b485437186034aba4629890125320a3610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x690285436a69747378a565a7688704529147543120331a12960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398bab7569619a475388123a1923502581721a685640456012430, (packedPaletteRows 14 0xf800f4809a104d0426804f280b9205c882a210110478603b08218114c02)) [(0x17838992376a7b436baab365291b3052817b72655640416012430, (packedPaletteRows 19 0x5e009e84154107a044ca02228111208888444202209110298604c24261095014a6404308218110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8797598ab7443b15152382916361027bb2a8956340875012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16a72394b835436a895679752b748b50587363ab5620112012340, (packedPaletteRows 15 0x56802f10038201c0435201a811728089100441121813090b8423c12220613014)) [(0x1a47b4732835986a358b9752648965403897b6a75620192012340, (packedPaletteRows 14 0x740179001c100e022ea015420aa085502125017140b88404412e204f090))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27a732435a88b9718435b2a498a1908b71b7a56014552012340, color 0x035834b478a219b2b787a659b27a7a018ba6765114523023140, exclude, exclude, color 0x79a028763244ab46934b6978b49729a71535656110326012340, exclude, color 0x59a2a348b194a86b5960751a923b2b69a845670013521612430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a732abb364967a783942759a68b049758492655650112012430, (packedPaletteRows 14 0x2b40178801c10452012804730038a01c440e210110428485c21260909042)) [(0x29a1842965b3b47948573376211a5075498794ba5630152012430, (packedPaletteRows 16 0xad001600a2a00d4809a0844c01a5017240a9104450222101104888134301a1097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03747564319289587589376a86690825958a756121423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13402b7678225945b6765b898ba845738b53656430116013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb78512a0942aa95b37426315475960385675ab676810442372a10, (packedPaletteRows 14 0x2f40179009c405e022f0093480198044a022481122018a00c42261213084)) [(0x724b32a76a59869b1a6ab529918ba058476b96475640112012430, (packedPaletteRows 16 0x3c803e201f01075009a0415008e600924038a01c480e220710808824430220855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x27b16a045ba97365976943a38194a9b74146507130226421530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x42b09b767281a357562ba8375ba284b79584756310661012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x285745b63418379a43776158689a5048653a6594b910221026470, (packedPaletteRows 9 0x58202c043d0422805322008820c10a60613024)) [(0x24677a583483951b954b716aa963405b7695486198102210275a0, (packedPaletteRows 13 0xda002c10160212821540869203c4202208f10288601c240e1091048)), (0x2585479a3417b6b9436681757635904857398735a310221028460, (packedPaletteRows 13 0x58202c045d081a8211280b910245002208910238600c10ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a60ab8348346942573781863b4915ab234675b012012721480, color 0x73243964b5a86648874abab87408a3769a65165110235023140, exclude, exclude, exclude, exclude, color 0x5b4683783a6239679735479a1b189456a725960012012521830, exclude, exclude, exclude, exclude, color 0x6434b36a734b26871b8532b3585867497581687010221521630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8259063a149856a497346a781684a718960b3a976572312021340, (packedPaletteRows 13 0x118808c01150812820540239402c88022803108b8814c122e0855024)) [(0x0683793647a60241a5317586598a728657097581b524321018340, (packedPaletteRows 10 0x6820d4086a015490124409120a8602c12260845024)), (0x043598743964085b96328567b756916458089675a813712021430, (packedPaletteRows 11 0x25080a82174084a013ca026221710898820c212e0905030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x48390537876a99267856ba72952876595a93865110321021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2876a387a3b94b383a917a367208a7261b76856410421021430, exclude, exclude, exclude, exclude, color 0x89a30367845a28b7691742ba8601543847b93b9160227421360, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x47239016839785969a54323758561a38579a78426510412021430,
    color 0x836430451749978572a897a52a864a178365913a6510225021340,
    color 0x248740198a3696876153a792561a8a937489324a6510552023410,
    color 0x2413838a8794a94396375769185a76809764a4566510221021430,
    color 0x854979352a7673a8169a4a2795418653576326896500112012340,
    color 0x0213a730689597434678586a794567981355389aa512012421360,
    color 0x5687a03631480975247385768295647965096148a913221021430,
    color 0x03a5495a4718290a6878275a93785786350a29476511432023410,
    shareSome 0x1a2476b5385a9684137b78267932120a7b55a6976503816012430 (packedPaletteRows 8 0x9c040e012690134209a085502125011220) [exclude, exclude, color 0x89563b8328b75947364657b2759b7a2950b7965101321012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x453507469824278a6a3a65796a725829674718a63910123014850,
    color 0x428a0367824997613457a46995724a98372175a65630186012340,
    color 0x2894710634583746a79a345898154078651357a96a10223521740,
    color 0x31a483426879639183487a56a75910957a26527a5620416012430,
    color 0x1624032689a748a5574387956a92847a87362a966530115012340,
    color 0x1a47083574528673698a437a61395a268799512a5620481012430,
    color 0x14370298453a75a898a43697a38598947656a5745620112012430,
    color 0x7801925a26a8a981374361954a936840362592636510745372810,
    color 0x2568340a37756441a9798156a9653078653867915a10221328740,
    color 0x0954736237a6043518616587267a97a294081a979843521012430,
    color 0x39840817934645372a739786a562a5857a849546a510221021430,
    color 0x1492357a7a534506a89462894769248895a83a275601361012340,
    color 0xa44605283275573a683a72698554683a647978647a10112012350,
    color 0x6296408a395884964730314524a5175216858763a317023172640,
    color 0xa54a30483763952985607143736a8547618872549612062127530,
    share 0x235b174a76836b94b83358971685779b150a79456502412021430 (packedPaletteRows 0 0x0),
    color 0x67025838479435843a9a94214586a73a95829a785610152012340,
    color 0x8740733984658a953a67a961a1457032785185a35624126012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2128 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2128] treecertify1092_2128 (by decide +kernel)

private def treecertify1092_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3249a685a164807bb6942075a8918964a50767a21012331735240, (packedPaletteRows 17 0x78203c045d0802821330099405c881a2817120486024142e061702446085b02214814a20)) [(0xb240537959a893416384516308a97a52b98a5465a012026162430, (packedPaletteRows 16 0xbe005e80230817820bc083e0222480710878244410860603014861053021d480ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x405187864923496a637276b048b947308997860512135235140, exclude, color 0x75183709873a946694a8053a2872893729465a0124015251430, exclude, color 0x69ab886a790ba788325970b9a79ba3307656120121532136540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02189132356957047645a4375968691a69058692b742813083240, (packedPaletteRows 10 0xa840312018823c092a0282c20a6085300a94816a20)) [(0x9b834047a6580627413897b5894619a5670627392653112015340, (packedPaletteRows 17 0x13a007c085d402a9017420ba045d00aa500724088605424220911042a6105304098054a20)), (0x028baa985471352987b2535a61794567418693789612043134250, (packedPaletteRows 15 0x680030205402b9805ca02e4815140a89054412a204304238183b08294814a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa173b8675402851643ab826a55a4871025ba396413612027340, exclude, exclude, color 0x06754972b47863945a3915a07ba1a0b69631553121423062470, exclude, exclude, exclude, exclude, exclude, color 0x6910028715b745635a9639a1b27a5746ab54994412023632510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x897490a37b63078461489268571a8b6b6a0ab3795643112012340, (packedPaletteRows 12 0x8c014d200a821340828485410ae049701456102b0209804aa20)) [(0x234839614960743ab82a51b386758a6684aa91425601552021430, (packedPaletteRows 15 0x5e082b00474203a045500a66011280b9104c5026240f10898825c091d4806a20)), (0x6470b1848a39263773ba523ba83a1985647a867bb901012521630, (packedPaletteRows 16 0x4e0036081290054104a042500a2501324079105440a618130509821140c16028ec08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0197324819407347597598648b655710a325665826312012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x023a4b65147489767b6397450a879259a5665a935612123032140, (packedPaletteRows 15 0x5680228117300194054902e281711088845c412e204904838183c09158050a40)) [(0x094a325b415b918a68478b094a372451ab585a975612329032140, (packedPaletteRows 16 0xad0006101a840f41069103c442e180f090b8245c109a060d024780a5b041d8114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa014840459057a637863a2784b78547650b7358212153632140, exclude, exclude, exclude, color 0x099365b657184b6aa62950328ba6809b35a294a112385032160, color 0x83a051949480534b5ab48794758b7650b58730b212123732140, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    color 0xa73401824b86996539578b41b8975670b892365241213031240,
    color 0x2b4b0178527963a682a785b3416a9b567098a65341213031240,
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x05a4683489677639a76054874241835798481213025152360,
    color 0x3a562b738b71845827456b1659860b56a767440b112012340,
    color 0x29746b3b68346789406189a3b7949b7546a81301228021430,
    color 0x9a675427835484b97438b675b86607836b561105213031240,
    color 0x0637857364b2a598224569876893098475561231714041320,
    color 0x274645a989371a3729b6a856b87906ba84b73804112016430,
    color 0x7534922a6419a4508645a39a6a59283165651201398032140,
    color 0x29631583457a84703a9745a8cb49847ca8741501223023150,
    color 0x298c17bc58513a23674958a9c1590735b9854407b13037240,
    color 0x4872a5b364563490368a51b1a648b9846ba11502123032450,
    color 0x7946179462823b4b947836a8961903825756210b813031240,
    color 0xb0875a3ac578a1c53ca72b3898489b05464c2307112b12530,
    color 0xa490b567c9b52653426b7957c19c0754c2873134612021430,
    color 0x406968851297a576830954356528775938a91213024743160,
    color 0x3a51427968423987485a3689a675028a35ba5601213061240,
    color 0x08a2965a984236a3847a69695567026953791741213031240,
    color 0x64937158a8b77b4380816349295a567546971304228021b30,
    color 0x45871c924a986c5a889a478a7b59035726172601312062340,
    color 0x94a2a6829084537728459a65a3980a9b85561437112012340,
    color 0x2032749a51168754867b395b881b0679429b3192714084230],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x58a9416780792863756462a8430577139a971034221421360,
    color 0x1876328759a563425867b9568978067395584403112012340,
    color 0xb6a48047309a324797695c253a794ab654591031226126430,
    color 0x1842a5b67362782a456873a6584606a938932405113015240,
    color 0x07a563b562c937a494ca658459a6b639ba561241312021340,
    color 0x176c38bc38b438b4575694576ab702386c564205112012340,
    color 0x75344827647a86a0a4839a875a65783a26651201352032140,
    color 0x697725b642635a304517591ab46983a419ab1301523094670,
    color 0x68402c378c15a679ba53273a85647a8c514c7132021512630,
    color 0xc57275c36b71349b17568526764509a68ca61802123032c70,
    color 0x1594a8b4a292b8667954cb18681a03865bba2306913031240,
    color 0x8963786a47ab52936019472a493458a546a91307221021c30,
    color 0x8a93764835496c578b168954605bc236977b1201352021380,
    color 0x5ba68285773a463073453b715257846a98a71201614042630,
    color 0x983427b3a451a48258671a768ba60a6837786407112012340,
    color 0xb7962949c716c8445867c1698a7906782a8c3203112012340,
    color 0x7ab31546954c2a93806197624939748546b41305221021530,
    color 0x7b52878a348939264695a89375670a845b9b1304112015430,
    color 0xa832863ca4b764379835cb37a0574647a8ba1206112012630,
    color 0x1389275764685370465997451a61789623564203912012340],
    color 0x0a982347968ba12b397a846416895670b38926b472113013240,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7ba953178a4836273860574a854b02588139a59104621461370,
    color 0x73ba412389b91468289467b697b85670b269586403112072340,
    color 0x273868346aa5357a120496783385a7978554669101224054130,
    color 0x396483582672312498548976361a4960a9568ba205113015240,
    color 0x23495a4b9a468837267a8543985a6750a962556101213031240,
    color 0x01936202b775665387a5392a87945647976a88b431012451630,
    color 0x7592476369418847023849a96845a5978319765101253023140,
    color 0x5246385b54673b6949378a5a7b2404768371b78102123062150,
    color 0x26b8517856113a543476958714a6a260b528396407813037240,
    color 0x5476165ab746234834925a78b1750498a3b9898201213031670,
    color 0x3694854995842183b8a7345a57b115707a5938b206213016240,
    color 0x2563a39b7887a3ba1858049367a6b9064745696101225b25130,
    color 0x6773368b5a2b9a8b170a91742546856b52a919b101362025370,
    color 0x879613079ba863267908435431795647698420b251012421630,
    color 0xb823639a588b346542089a33ab150275562a495101614a42630,
    color 0x8b2a148697ba48527593a4b471955670b257363301213051240,
    color 0x2984ba82064634a235a46b84b658567096b83781a1213031240,
    color 0x3985583a194782a74907a135898b237b59546b2104221071430,
    color 0x86573727382b56824945a6b834560457ab583ba102113017260,
    color 0x1468483597a929324169a78795a1b5a0357268a201312065340,
    color 0x257457234683768407a9543493a6a396938626a102115015240,
    color 0x97147ba4457395a8a5639b484196567068b297a201213051240,
    color 0x8218997407546b527845b63ab1785670276b365341213031240],
    shareMany (0xa7552896364607358a71630789b72a9045a9385a4912123012570, (packedPaletteRows 10 0x2f0117408b88434121a0851024b6802304118108c02)) [(0x0a724567b3638a258b9734b80619536905a642a75612154014230, (packedPaletteRows 13 0x15c00aa4045082a8117280392044482e180f090781844091e028ec08)), (0x0a881502b1736a895b72739a08742659ba5439a16912763532180, (packedPaletteRows 11 0x57002a810940289400c411220570c0b8482410a60488c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0179698785856a93a586a3964572b185a32b159212073b37160, exclude, color 0x9435756274b763a17068534a61956459b592a14021213039270, exclude, exclude, color 0x038594aba731517b234870ab9638905b841a956721254024130, exclude, exclude, color 0x487109b658075392a4267a995186a7658965256331412021430, exclude, exclude, color 0x089717a8356abb7816309858415759aba35b249221073b31280, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0136289a3b8a09478358923a7195ab37490b14785642551012430, (packedPaletteRows 10 0x2f0045300694034880a2105102a82144051d8414c08)) [(0x047a645b7952a8b1283358049619385895a98a265632114014230, (packedPaletteRows 18 0x2f040d500ba1025009a600f280a91034421a208f0c038485c0c2e048ed0076103b041d810ec02)), (0x3b7209151476a9583629564a3b41987a790728658b46213031240, (packedPaletteRows 15 0x6400f0057500ba402d082e8117402294004501a090b02476102b04298114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x06244399a68042748598723359a67860a816956131552021430, color 0x0453b6a97678528b68a4b072a376a06387b3156141228023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07a849b3a8104b984583971953a646a06142856232551012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013978a4739a08b268328963578751665a045a9b5641712021430, (packedPaletteRows 18 0x2f04174202a084ca00e4813220b8903c40aa120505038242410ae061702426105b040d8114c02)) [(0x0269833451ba075a1b94375968a9814ba60659287148513063240, (packedPaletteRows 12 0x2e0015200a841540899205c41061809030b80a53081d820cc08)), (0x0712a51479650843862389764585697687057a63ba49213031240, (packedPaletteRows 13 0x741029404c902a2815120a88854422a209304236105b04058116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29a58963b36184a3193457a0868a39846956406101225425130, exclude, exclude, exclude, exclude, color 0x03575915a0b2ba4136b7a959418765708a736a7421213063240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27b4359a8a560347a847b19504864a685065797a5613221021340, (packedPaletteRows 16 0xbd0016080b01075008a403d0222500d24038900c440e204d0c018483410aa0615024)) [(0x398b27804b518a59a456909438716a2b454767abb012021712530, (packedPaletteRows 12 0x3d001e100f0407808aa103502125011220688434122a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23898a3a9460a9853b641a85349945b38b46575016221021630, exclude, exclude, exclude, color 0x75851b9b6a37529867604a82b16a48a6574569a024112024530, exclude, exclude, exclude, color 0x52308b6118ba4395814793856a4b636b4a74906912025452130, exclude, color 0x0812463a76957a4385477920119a5670a868356423152012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0692184aa984a70589342348769ab98567023a567671213031240, (packedPaletteRows 8 0x1a8035080621090c03828241216048b014)) [(0xb4890174687a0b299325b34a9b787a856702ab831762113036240, (packedPaletteRows 11 0x46801290094203a0834a02a480b104a860342426048b014)), (0x279610973a407a42b4853894275a4a85670a32896a51312051340, (packedPaletteRows 13 0x58208c080d402e840f40239404c882e240310888485c0c2e0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0a865892b563478475363840a19539928546579121027142630, exclude, exclude, color 0x49281b4b4960b3539a6871842a988659126a956053251021340, exclude, color 0x8a6a2b948b376917342967a4816538a0b69a87b047112012340, exclude, exclude, exclude, color 0x08b754795478a3a95495a0b387a92674a8391b9121023432150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a762984238a50b916432586715a47b780785a35b46112012340, (packedPaletteRows 13 0x138207a0134c02a501322068845c411a20490c088244c0c260497014)) [(0x19452b48a8630ba4786a360584b4a950657893565623112012340, (packedPaletteRows 10 0x704038089a403d082e810724079103c480a2055090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x03a58a6914493088269356b27845b9586195a56143221021340, exclude, color 0x013456a7487952896368905a2893904a8951656431225021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b4873794960b23b549357675963697ba765256121512021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b875a2a965790435b86593a4943611890638424912617018250, (packedPaletteRows 12 0xbd003d402a501724039101c481e220f10258604424160907024)) [(0x0b8a918545635b071346792845746ba5670a637828231120a6340, (packedPaletteRows 13 0x139004a405d041e8115402998024a022440714098904c42262093102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x182405a9890ba4486923654b8a69a855670b72967532113013240, (packedPaletteRows 11 0xe080701178024a104500aa5005240b8811c24260a0b024)) [(0x378904b6310794a6b516b87954451865670275389a21312052340, (packedPaletteRows 12 0x8d001e0813010f480aa102502225011220a8905c302a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x08965a4269a0312784546a783419876078a623a235113015240, color 0x38076795529786823924786b556495b049536a6101312421380, color 0x213ba6797a593862759ab63a798b564795b7240031012621530, exclude, color 0x319738659a428a414257a89659815670a68527a041312025340, exclude, exclude, exclude, color 0x0129a448a75735b9a935b0267913b0a7257a956341215021430, exclude, exclude, color 0x0a2143a948705945b7954a2271a9b9a0659b356731215021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x029a3746847479a8518635706498a2131786a3958612025152340,
    color 0x06529483a977401346234a75988179656707a25896a2113015240,
    color 0x8235a760796413589587309483763672969a1456a012024142530,
    color 0x04174876289a980637952635a7489a6456082a935615213031240,
    color 0x372868955490743a4967a90a4628459a0572a3756511812021340,
    color 0x4133985798a6a537256892a493a67145647879427001012421530,
    color 0x493579568747810a268a0483972a8460756361a56511223023140,
    color 0x04375973a59a63621a838a4609279a58657946575611224024130,
    color 0x32750196754407866459a6713884a295a90a93456812123032570,
    color 0x8435308aa69a7572961097486327a53695a945685611224024130,
    color 0x0797126a54a50864837834576a981433950a53875621216031240,
    color 0x378a4a89307935492872038a659516a60a9a25985611472021430,
    color 0x488310a795a0793839754a2953687539a68a0a655621412021430,
    color 0x470a218779693258a928636a05475466a585869a8012013531240,
    color 0x48931094857078a6297a327a9665183a6807a6525631412021430,
    color 0x5aa742793249630a4632038975836150576695a87811412062430,
    color 0x3658107a3027958a29427869459418a6570a59387941312021340,
    color 0x948704265029784123868927451a795567076853a533112016340,
    color 0x946320a54680843737194a9783158537a79808695612521012430,
    color 0x684a3029735542792697a0948a15546a5178371a9512063163240,
    color 0x9285173434a2a9857386a56832a8197405769a545601612021430,
    color 0x85645a72347203466830796584483979073a62897312115015240,
    color 0x973a08148497a6498537425a96165945670a36756521312021340,
    color 0x486a177383954aa659285a3974146985670239869701213051240,
    color 0x84356a47560948a23870a5867927195705198a135613226021340,
    color 0x92109728407645846a27643a89481a965705a783a931213061240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2180 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2180] treecertify1092_2180 (by decide +kernel)

private def treecertify1092_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x43895627b9680b471368507854a75935604792467912132032180, (packedPaletteRows 15 0x2680130117480aa044c9006440d11068844430161091048a6104302294814a20)) [(0x53749b176928056b23685a5894768430b94761479421231031250, (packedPaletteRows 20 0x8c202e022ea015410b98034a0124817120a8885c420220910c0a8284410aa0601014a6104302294810a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x49360047a25a42769505874b64191a7936a1659321235761240, exclude, exclude, exclude, exclude, color 0x48a50492b497ba883a25b98043957470ba95556121331031240, exclude, exclude, color 0x955023b7634865a3746807584b71371b64a7301162012482350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38b98130497a73587a25805764b97622a98651945041021421370, (packedPaletteRows 13 0x78203c0145021a8053240a8a05c422a0a15048a82113082d804ca20)) [(0x61578a4387643b89293560675452b96357894817b701221021360, (packedPaletteRows 18 0x2aa013402a98024902a2815120a8882c422a20490c038420414120912c20a6042b00a94810a20)), (0x5b697180a382963762937076544825a3958731948041021421360, (packedPaletteRows 16 0x5e002e80170057500aa405d082e8217408ba0154a02a1094c2066045300ad4814a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53278659840461a87b79a3626198a29863b79b9101523032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5370a78941b234baab9849b0738a9142876b94a86012013231450, (packedPaletteRows 16 0x5e002e8017080b8203a013cc01e20450482821540c2a04930146610330099480ca20)) [(0x7a806645b2443895896b1390b515625b948943815021023132460, (packedPaletteRows 17 0xfc007d003e101f040f8047c0155402a9015420aa0855022a804d11038185b00a94812a20)), (0x72805a964b753841943b21506887936891769472b012032137450, (packedPaletteRows 18 0x2aa00d402a98024a026440b140a89054442a209510258602421160913030a6104300a94808a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093342764a11895665a71a098569ab90576a72b35612452032410, (packedPaletteRows 14 0x2f00958029a40450226804722088845c211e0a03048b8125c050d8110a40)) [(0x02483a749511895bb9778903351ba49078b67b245612352032410, (packedPaletteRows 13 0x155006a0144c0225017220a88854411a204908418283410920494c02)), (0x023a46489875a194b6917085851a3375a46489277912032532410, (packedPaletteRows 15 0x6802e840d300a91034501a210d10258604c2116085703038125b022d804ca40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75062498913859b4480a56937238647914657b5012135736120, exclude, exclude, exclude, exclude, color 0x03a4298769351484a6075587699a54368927667112032532410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5723b180a389a5ba5760657428a76463728631988041021421350, (packedPaletteRows 17 0xfc005d002e022e840f40239201c882e24130c048424c140a0917030b8124b0825810ea20)) [(0x28765b1a4a3a4759387056849a685340867184967631221021350, (packedPaletteRows 18 0xb0405808ba804d022e600d28058905c442e2117104b881041426091504296103b021d8052a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x72644688753a425a395675a837987640a6418b9103521021430, exclude, color 0x8527678531471a45b84735649804168aab3254a102263036170, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x073617b5958489032898465bb2a46398b50a56375641221021340, (packedPaletteRows 15 0x5e022b00435007a403d081e820f40869400c40921817048a8211c092da014c08)) [(0x057a6528496264083b778954831b9184b9094617b921337031620, (packedPaletteRows 15 0x252016840b4085a0154c02a5015240689034410a180505028245340298108c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23004a6865587036b848b6a659a53b107b451ba131224124360, color 0x05645468292780539884663b2918965094716a9721337031520, exclude, color 0x045b67aa6578b38462507831b928075974a8559121336036a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8435148996aa083298505674257ab603578ba1757b61221021340, (packedPaletteRows 14 0x2301118024a4025022e8047220b8814c3026109505068124b081d8106c02)) [(0x264910a4b38874389ab758044986507596ba5b365631221021340, (packedPaletteRows 15 0x16080b01158021a8035201a8213300b9400c40ae181104278181c0929a016c02)), (0x3a981b84946408726930567428ba6609b58ba7595651221021340, (packedPaletteRows 16 0x3e003e080f00878021a8055202a841541079103c48062049048b8213c0925810ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63a9124b7a9b465391b0567482791273968b54737401025652310, (packedPaletteRows 17 0xd8086c010d400e9011408494054902a2811108a86014212a0a11048a8214308298110c02)) [(0x21446783a90784a759409a5878296390527b58135631a21021340, (packedPaletteRows 16 0x2c2056082f004d500ba0144a01a240d11068823440a6181108498211c092d8408c08)), (0x093b186794863aa2b377a0942549739ab688716b5641221021340, (packedPaletteRows 13 0x1840ac1006011a90134209a015488121807084780a5b08158106c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26460419a833087987b53b75495b98698a5601657531221021340, (packedPaletteRows 13 0x58202c044e011a900d4105a0424a0124417110a8605c14220617014)) [(0x8346107a2489324bab6780856474b65b52a3759a6a21031531240, (packedPaletteRows 14 0x23080f8088c020d402a840740899205c410620530c098283c122a0617014)), (0x85b004197a4293784678368a45a29563a86271659531021621340, (packedPaletteRows 11 0x5e8023010b4804a105cc01e5017240b91004440e1095048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56189046b3987a3526537085647a43a189743a89a921025721360, (packedPaletteRows 10 0x1300535006a405ca0262213108b8605c21220905024)) [(0x086819743592470bb795374b98458ab6820931855621321021340, (packedPaletteRows 9 0x15804ba101ca01a480d220a88254212a048f014)), (0x915a8760386257397659a07564498a34728b491a6021021421350, (packedPaletteRows 13 0x119009c025e008e901740289801ca0222411102a84224122e0855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x751494046b86526b780857497ba319568516960321028921340, exclude, exclude, exclude, exclude, exclude, color 0x04813699a787304a98545b77b924a8b0b518a56321521021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09382537b411640a7a9a748384a1347b380638a75912552082610, (packedPaletteRows 11 0x15402690134109a043500ae5005102b8600c14120495014)) [(0x0a58452736a163087689367b63894873b9024ba9b912512012560, (packedPaletteRows 11 0x254026821540849802ca016440912048882441060911014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x75082b6a24213ab37547082564b395a169a3790146052176340, exclude, exclude, color 0x08a752694385648a593463459a764a9023a8969112312072850, exclude, color 0x068854bb89607a7949728537199764b024ba879121552024610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x285a1475b30974b793807654694589b03a84819aa431221021370, (packedPaletteRows 14 0x1740058202c0445202e840d40879402c882e241308468241c10ae0613014)) [(0x2913a0648579837836107564b96214639583589a80b1027572310, (packedPaletteRows 10 0xb00934209a0854c02a2415110a884244116180b048)), (0x738410b956b94398b350765446591253468a34875021027672310, (packedPaletteRows 13 0xf820ac01550086601128089200c482a204d0c028423410a60613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa7586408a4594613672927a454398371685689570221032135640,
    color 0x8a9647357699680452738056742a89530456834a4511221021370,
    color 0x9856a0145982396a762390657448a752758173a8a431021721360,
    color 0x7821a4075796503439a810657489a409268a35699621125482370,
    color 0x78456927239483151398556495a67a238673a7896001024142350,
    color 0x034898a448727659695560a49a274726589a15386513123023140,
    color 0x94a65378a978947213a06574875622046583689a5411321026370,
    color 0x2638a7194a684709984098a77a4569037a6157635631221021340,
    color 0x739a14a987303592875056742847a56093863189a541221021340,
    color 0x05371295839607952476748a746858a6930461a2a821431031970,
    color 0x8a3a025836943a3617806574927a1274958459787411026562310,
    color 0x8334704196a4963527a95a96046258a0a93655a75611227021340,
    color 0x367942906a48531718367085644a99a62575743aa021028582310,
    color 0x973403616978a674258a450718a95a08569725a95641382021340,
    color 0x894352483290a5184636a047763a9207a59a58979711621062540,
    color 0x034a65a9636514945878607318429a28519579487921023132560,
    color 0x203534458840799a3780856478465a9035767a935611221921380,
    color 0x3a792368581086a48725167054a547990436895746121320931a0,
    color 0x43096a94326158348653757064948271798a76897021025152340,
    color 0x5a084396a85367a4793a267054659271358954828412014271360,
    color 0x295485733469680557a764a34a39708674563a24a712112012890,
    color 0x4734189776580382395056742584a503a78931a5a961221021340,
    color 0x96a510837398755a893075646758a23647818a947041021421350,
    color 0x19038537680a792a496a546862a9595a830786135641221021340,
    color 0x091684647243788796a570647a659429a38a81359031021521370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2192 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2192] treecertify1092_2192 (by decide +kernel)

private def treecertify1092_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0244581b986794379856857204b3798a605191655921332032140, (packedPaletteRows 18 0x2f0115804ba0424a01e480d110888254211a0a170487821340c2a0495014a610530411810ea20)) [(0x51446a29b87087379258056194937466905872657812331031240, (packedPaletteRows 19 0x2e80170115500ba4054c0125009240a8a05448222215108a8825c241a108d024a610530429810ca20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0256935ba467446881b620a3b4a8a805344857a123132012560, exclude, exclude, exclude, color 0x59764796240863b45124b0579936848059765a7121332032140, exclude, color 0xa4855244790a86382970594385a490685a26579112331031240, color 0x604373552a30857427a08638a417089364b64a4121512862570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2691b3a7759064971a54579a86b8367a6b38ab155601225023140, (packedPaletteRows 18 0xb04098102c0425041a8047300b8841c4092120f08408285c1212061302446101b02258048a20)) [(0x13b4804726596ba72987356984b68975760859326924113013240, (packedPaletteRows 15 0xe08070107480aa103d040a501522008a054482a060b02476105304298114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x86427b9985047135685768a3b256a27b7296556401338032140, exclude, exclude, exclude, color 0x163b087325b957a447a368ba8467576076b5a8a224113013240, exclude, exclude, exclude, color 0x7b18987254064b34a54576a89927ab12821b556601335032140, exclude, exclude, exclude, color 0x38157948046749616274a8549587a6898769556201332032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41385052a679a728946702a8636a8b781a9398455612413031420, (packedPaletteRows 15 0x5e011e821324008a004412e109304838213c0c2e0497014b6105b042d804aa20)) [(0x08314a45429670987613719685b65258740795645621923032410, (packedPaletteRows 17 0x155008a404502228055300a8a054482a221510478811c142e0907030361053040d8050a20)), (0x032b5896a739706154778625391a64756a02984a5634112012430, (packedPaletteRows 14 0x2f4007420898054a026481722088a0444822209509098245b082d8216c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423671a434bb97721868b729a873609b6459b6845601832023410, (packedPaletteRows 13 0x158082a010cc006211310288481c212a090f02456102b0215804aa20)) [(0x32768154439b797485689521a913605a896926855601432023410, (packedPaletteRows 18 0x2b01078042a10550206600d280b9205c501e2411050a8245c109e060f024a6103b021d8054a20)), (0x395b948a7a6047a47816b9852a4b6126897876955601335032140, (packedPaletteRows 12 0xbd001e080f01118022a043ca02e48172202884340c2a0490a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4b5797a29604863184a647537296ab799ba6556101335032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32508684561160895970245679458469b78a41b7b012332734150, (packedPaletteRows 11 0x1e022b00454202a0134421a205309098285410a98214c08)) [(0x3891a4a5b565802b905369a87b48697b4a2a462360121b3234150, (packedPaletteRows 14 0x2380114800a083d02228049300194024441e21131045824040525810cc02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x976158ab48939648569ab57a9b237680a432660012174234150, color 0x3647475752260bb801a5789167058ba6562a8a0121334834210, color 0x9048762a1603592784956832a66a987046987b0112334734120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x347688759a0ba9a709b151a95b057128495a750212334134260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0438a91796ab4015b24a57693894a673ba075b695621235023140, (packedPaletteRows 16 0xac80252012840f402898044a022481510298425c142e090f04218125304218116c02)) [(0x0638497a3597601982485a96b743a981670a51685621235023140, (packedPaletteRows 17 0x17808ac0135022a804930089403c90122809120b8841c211e0a1704878215b402d8216c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x31988b9546045684465098794367031a25716b7721235023140, exclude, color 0xa48903b376045194459878ba96b9a8602561756621235023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a1347675804854950a912361790a48648956a9821235023410, exclude, exclude, color 0x544013b709679427594b668734137680a91589b821235023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a39154b3680257a87893a4bb289a397810871a55641225023140, (packedPaletteRows 14 0x2b80178084a404ca01a481322068a05c421e120d050682434108d8106c02)) [(0x013ba49ba6407491b487659227538391750826755651236023140, (packedPaletteRows 17 0x155001a014ca02e480f220a8a054482a2215108a8824440921207084a6104304298114c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0239a6574a6759812867a03725890245a345756141396032410, color 0x023799b8460658b1857b323768892640a768556141325032410, color 0x35b246b5469475916a483892637239655897106107021312740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0648b5763ab230534a1863a47274b3a174680984a921552026130, (packedPaletteRows 11 0x5e4022820d408b8a05c482e221710498814424220a13042)) [(0x09573579a38430831a4264a78964819186970b8a7921512026530, (packedPaletteRows 12 0xaa40350216500924059101c440e2117102a8421414120845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09861a49730437a965a37483457917a52084a59221816086230, exclude, exclude, color 0x297a5743458609a604a367548695601a7878956131223023140, exclude, color 0x38741a4609618b472570849496b770896a6a856921332032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0978257336ab40531ba46a175819aa76240845b96921325042310, (packedPaletteRows 11 0x56012690134204a0845009e480f22088815c142e0911042)) [(0x05b8348a6458904963225a6b4879b165870a32b69712312015340, (packedPaletteRows 9 0x17a00ac012d009a500922078843c12220843024)), (0x2538406a125078a1b49b6a2947715975630897366543112072340, (packedPaletteRows 11 0x56082f02058025a102d04168057110b8485c142a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b418b74382a585a647a56193167390a28a75985621435023410, (packedPaletteRows 16 0xbd0056009a90114209a04350086601728029205c880e208f090282414109e060f014)) [(0x491730857580b628a6bb1a8765172a24650896a55631723023410, (packedPaletteRows 12 0x4d0026082b00898029a804d200a841340819101c40ae1217014)), (0x084734a9b459b728b151b709a2918750948697845631223023410, (packedPaletteRows 8 0xac0445201a8047102b84254121a084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x147402a3826954a952956ba8b569868b9303a98b56b3112012340, (packedPaletteRows 13 0xfa000c800e021290094104a041d009e600f28079203c8802280d024)) [(0x06a3392754849074685b46729478b165780275a8b812312015340, (packedPaletteRows 9 0x15a008a0835021a804b280a92054880e2407102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x05946b0ba52644177a6345967458576b3b1a7a9121023723140, color 0x09a58a97482458345980b7a456317a9447b38ba123012721350, color 0x6975a304ab58624507846a369738b572875210b112031273560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6903a5382647b9397065847568857914a485708121023423160, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x068317974290751a6482367937a54a9b380b23a65641552023140, (packedPaletteRows 15 0x56012f00534806a045d0086601128089200c41062055084b821240c1e0495014)) [(0x0a837a395570b189327b4a85495811658706879a9524312012340, (packedPaletteRows 11 0x5e082a84094086a015c882e240f10868811424160857024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x01b2898a340a571b837944725879a28083b1756241553032140, exclude, color 0x1478485a99736a29856a4a49866a398035a6856023112012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0932aa28460859179568362817b869a03768556141325032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x642870793957439a83403687952935858241a456a511026162430,
    color 0x318a47319a846a6549880546922a9689317726955601235023140,
    color 0x06845a48a5997634719231780529587046979a24561136a032410,
    color 0x0a2473493582507491a87a958915a9574206a3845611823023410,
    color 0x83724a859574805697046a92a3947093875621755611236023140,
    color 0x563148968475421873a7594626a47701658a98369701223023140,
    color 0x8934a0766580a4548296547a47a383a1960721955611235023140,
    color 0x06451a3939868972523a8704a7849780619921785641263023140,
    color 0x5497146059626235a0a2847936a78735681a87958021034134520,
    color 0x07348a65a490a598429854a7374989a3810821655611235023140,
    color 0x3824175a6979804576880495a27a34609381726556a1235023140,
    color 0x3547906a739a6524a178291a05a89083697697485611432023410,
    color 0x3875a03486908924a17783a66a217926780497565611423023410,
    color 0x78648319a5807a527209548a3a74919038792a655641235023140,
    color 0x0a83427971409415368459a2a6587516870378a97925312018340,
    color 0x382479a674808576460459a29a38709381772a655611235023140,
    color 0xa557301894a8346324546371082489a08257a9a57912621061530,
    color 0x386a80a9a520574518253946879746a5760297367614213013240,
    color 0x75486043987018531a2a69147829427a640346758912325056310,
    color 0xa5136a957680474972840a8598346803569378155621267023140,
    color 0x2443a0828960a5697385974a97348693a2075a695612115013240,
    color 0x7158263676942983a85479a64a591165870a39879702312015340,
    color 0x8390a7365764124a5a8934062756a091a85651895641223023140,
    color 0x9330a4a757a81286908369542597469135a871595641228023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2240 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2240] treecertify1092_2240 (by decide +kernel)

private def treecertify1092_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x31450576594976217b629847018a294408b9ab78a821331035620, (packedPaletteRows 9 0xd8803c04352026480509068424c10920494c08)) [(0x274969a89370847aa843065197ba1831704984565631226021430, (packedPaletteRows 14 0xb01154207a043d00a2500d12038885c422e0915030a8125b202d8214c08)), (0x21497b56a9b8b793a5435a6107b873609a56b4655631221021430, (packedPaletteRows 12 0x2c0406010e820d280892044500220910c08828241091900ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x032a84616759b9b57813a02ab8731a097b27a56431462021430, exclude, exclude, exclude, exclude, exclude, color 0x095725849b653679162b708a3b687809b5b5787312132012960, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2109390a8355476584776481a3b47688756904560a31221621530, (packedPaletteRows 11 0x16080b0115480ba044ca00e2115084b8245b202d8416c10)) [(0x7196068b389395824b3a03b1869b2562846594575641b21021430, (packedPaletteRows 18 0x1f800f8807c103e041f010f804aa0804502a2201104a84854140e0915030a80a5320258414c08)), (0x287963775b30baa39b43b69175ba15919047a4565641226021430, (packedPaletteRows 14 0x2380058202c0445402290114208a084502128053280a9103448020a0ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3265057811b627a9746689450175b98408927b899721331035260, (packedPaletteRows 13 0x78203c0426012a8405402a91054481a1209084a8185409298208c08)) [(0x32747ba16847059a4526015728b856a058469a8b5621331031420, (packedPaletteRows 15 0x1e080f01134202a04550092601124099103c481e210f104886034141d840ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x34558772a06b42614546827b73186935818b518012732063540, exclude, color 0x3965871546867243801542948729294657745a5021331091680, exclude, exclude, exclude, exclude, exclude, color 0x05b49a167498537452657089387a580469a7b89221331031420, exclude, color 0x975287a5604689450654a9773498406728867b4121331031250, color 0x045732456098a54328a457673658b68410681a7112332062150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a6b064b3173089a843ab1a738b697628a6704b75621421021430, (packedPaletteRows 7 0x45082a804724088905c210e0905024)) [(0x0168a69549346a7b73b4835401869352748a9b798921321021760, (packedPaletteRows 12 0xc2006012aa00b48059403c882a221510858422412120845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x25b44617ba6897379a3b361a904a54a56b4659b031221021730, exclude, exclude, exclude, color 0x0a4786249889563254957b6288a616739076ab9312412017380, exclude, exclude, exclude, color 0x058813a565b48b471376b52088b32704a336a49a21146062180, exclude, color 0x76a094396820534834955a786a8698652045956121a21021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a537b74a6684a3b243916905276594905688575631221021430, (packedPaletteRows 13 0x15a00bc105d0822804f280a9101c4212208309078423410ae0617024)) [(0x06a478b3518485a7b2a6315a08275638904569b65631221021430, (packedPaletteRows 14 0x2b40178207a80352026804f300394024501e240f11078822410ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01496aa5b98b4b2a64851092793549085a65956331221021430, exclude, exclude, exclude, color 0x097a74146572653394a6b9a0753a4807256a456231921021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b776aa3742630846335b81475432a9842b06478921521051630, (packedPaletteRows 12 0xbd0056202a9017300b9405c901e210f104a8484c21260493014)) [(0x0627389b354158069a676a4893a495348a95087a5912251017230, (packedPaletteRows 17 0x17880ac041d402e900d4086a011cc00a500522078885c301e121708418280c1092048f014)), (0x0a9819b63455610ab63258694a346a887419045b7912332082160, (packedPaletteRows 8 0x2a085500a6480b14028482c122e0611024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x7a0586b867914528867043a29b48647ab234a4a132013237580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb9840497620784a3b2617a2965368b965ab404655a21331031420, (packedPaletteRows 11 0x46802f08178109a100d0426805128089100c241e1085048)) [(0x391986b7464508485a120b5916a589b074598b495612332032410, (packedPaletteRows 12 0x3c101e020a821540889803ca01a4815108686014241a090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x726b49a70418b43986082a7397b69a04b686956112332032410, color 0x954067a52ba59a36674081976a43358742b7404112031237560, color 0x6095a08a7463a8162459b0773458a075b846558112332732610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x19062774a36657313824a09a658b57a9464658a032112452730, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa62977013455439a398a4063891785937871a4567021026162430,
    color 0x7860458a8155236469a741370982a379572343494021061231580,
    color 0x4123567a374709a8985647a653698522a95788965601421021430,
    color 0x584a7582674015683694810597392476079829a47a12331032650,
    color 0x3a68795721a83559862107839a6a43795a8764562401221061530,
    color 0x719a075a563329a8453903816783a9728679a4855661421021430,
    color 0x2a9874a951303a34579173065a837690a57694675661221021430,
    color 0x7198069353a549824a3a037165958a2245a684a85661721021430,
    color 0x014869a3739678257a8738a106a72358206496545641a21021430,
    color 0x089763553a412648a94878490172467a935891657a21032123540,
    color 0x985a05962388463917a363098174371a527964657621024142530,
    color 0x298773995a4a0348634a8a0375385a90457984655611221021430,
    color 0x9386059147562348a7350183793587978a964465a721021421630,
    color 0x24590738793a84158648056a137a296a621794656731028152430,
    color 0x25695168a3a84954739731840a983a7a075894658701221421530,
    color 0x136827476933a96895a78594a103825379a48465a701221051630,
    color 0x40083697425a6408635a8259a634a498753909875912112312860,
    color 0x19953488a6324a656354a35198a82937204964a75601821021430,
    color 0x56470967325958148372034a7684736385691643a912092182570,
    color 0xa4953681876794629477310a582985a8749564565601221021430,
    color 0x874579a29a41073857420a1569931850954a76495612332032410,
    color 0x723851397a8605956848019673275630978256a95641421021430,
    color 0x9535686177930a243891387946a27485a84704656701221421530]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2306 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2306] treecertify1092_2306 (by decide +kernel)

private def treecertify1092_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x69358a6327405746b52486319a794181547a48712a10223093560, (packedPaletteRows 13 0xd8089a104d0096601112008285410ae061702476405b042d8106c02)) [(0x36a9273895705146ab97836491479b8137ab21875640256013240, (packedPaletteRows 16 0x3c041e00a2900d4204a0435008a601128028904421020a17042a6404304298102c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x321693473808b49986ab486279b57b398257356140612021340, color 0x385597982420647a65a438b14785b57647a397b012123013980, exclude, color 0x3795368724b7995b16b538aa86724680658932a012123016970, color 0x14b6987a298a4a82036789b8934b3b7a92ab656240116013240, exclude, exclude, exclude, exclude, color 0x93384b487a0187b7637694a12896a2b86ba2356240917012340, exclude, exclude, color 0x155773a40965286a3a86974a698b469b6b398982201130132a0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa652785432606818a738749536b19475790967a23942113015240, (packedPaletteRows 15 0x56202b02158086a041488022817108b8244c10a20286c80b6105b0415810ac02)) [(0x19442a682ba0467a3b96527984a95b7376ab76355630112012340, (packedPaletteRows 18 0x2310038201c045e00a2900f4209a0124a01e4405102384204142a09170424640430811810ec02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0417543426608a8397789451968785109276356253912012340, color 0x3295494158a7b7ba02a57848a3b57a5b9b7a265140132023140, exclude, exclude, exclude, color 0x9b411b54068658b4482569aa1984892b2367556320316021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24958573a056387a8469861743b6149645a14397a310223021580, (packedPaletteRows 17 0x58202c043d082e811130088844c241a1081050b8244c0c1e049301496105b041d8116c02)) [(0xb3a54162604758827491348796a7926945a695a378102230315b0, (packedPaletteRows 17 0x17c00bc205e082f02178086c011d0822440910848814c21020a1504888120c0529840ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x839587722064815749b637847b659465a341964012123053170, color 0x2487b887a3974795092658b9635b3b875b69165110532032140, color 0x3675a7a3a628924110b8756965b745797593b2b012123093a60, exclude, color 0x68327634456a56b471a35095a9b84716b81a797120243013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa8b49a323461b845389a605627944158a6a587565620312012340, (packedPaletteRows 9 0x158108a404cc02e501722098843c40820a0f042)) [(0x19a83516ba3052474367b871649274ba8285ab865620356021340, (packedPaletteRows 15 0x56800710038089a804d201284114107a04549012440f108388104142e0851030)), (0x3a2887b49539164b17643054927b6412ab75a7a85620319012340, (packedPaletteRows 9 0x11500aa40550822241111068840414260843024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x516874b4393a296538206389a378a6862b465a9021415051430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a266781284495038347234ba6857b65760b86379751213051240, (packedPaletteRows 9 0x178021a4055080e821540248a024122e0851024)) [(0x7264b8aa537023483148248a527617956708956a9a63112015340, (packedPaletteRows 13 0x18407c015d400a8057300692004502e2417110b8845c40921215084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x8372b67a6404538674618739b5a64b8ab3487ab120123012460, exclude, color 0x9b6867a4035472b743748139a528496b38a96a21102230b1670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0184495a3476290895a6326948b96875670382757671312021340, (packedPaletteRows 15 0x56202f01034801a0454a0122409108a86054241610970486821140c26048b014)) [(0x26a378238740514694a7546a98b75a885121a2375610356012340, (packedPaletteRows 14 0xb10138202c0435082e810d402a9204c8826240f110b88404142e0913024)), (0xa267b7a8594043623148245a7619a485670723899683112015340, (packedPaletteRows 11 0x6102b0415802ba805cc0022817120b8885c422e2051084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02379781384a45624636a42798796485670869a7b851312051340, (packedPaletteRows 9 0x18401a401500a66015240989054302a090b014)) [(0x0b27794124864503362496378a86ab956709b367a851213051240, (packedPaletteRows 7 0x3d400690174108a043c4212060b014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x54809523b9164a536496ab5ab239647394a63ba012021312450, exclude, color 0x3674361248a53a29469a7839814b567029a868b051213051240, color 0x945397627417683403568a976854a58458329842a0213015260, exclude, color 0x86738659065472499357a164275958b479a18b4110223023860, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17890b74a90643a48392a46987b698757603862b6723112012340, (packedPaletteRows 10 0x70403808aa101d0092501512058424c1096048b014)) [(0x59a8b8436130652a6b306a1498624a8475384b9a7b10221324560, (packedPaletteRows 10 0x17400b8029a100504268115280b8a05c442e2103042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x64578337a709483502915369354656481976884210241621730, color 0x2857ba374355a7841708496b8467463563a18ab010221621370, exclude, color 0x78333669a7546789259843a12a64a7269865250014019421730, exclude, exclude, exclude, exclude, color 0xa475260836b3148264b8a271b84a5760823b796753112015340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x3215873478904a937294aa9485266a891378a3676510612021340,
    color 0x75248961347209a594a38a7682891743875a68376501612021340,
    color 0x2385a2641a807495457a3479868974a9285769a36510123032140,
    color 0x0752634124887384952438975a9a174567037a8969a1213051240,
    color 0x346551687340174625a64835972a978714aa97859810223023160,
    color 0x038aa6546924032148393548671978a576065a728772113015240,
    color 0x24757569603745a63483481a976a928875651a969810223031540,
    color 0x17486491502a7827865a6287945a91486a5935a66530317021340,
    color 0x2369973a857058a936a5881463797a943567a4564710221021530,
    color 0x9635097138460a827429327546988a75760a27658a41312051340,
    color 0x0a69a544875963023148257a461468756707236a8723112015340,
    color 0x7aa268996283107536505917842834a4a72845a95910635732610,
    color 0x243a697368605478394017859695a37475357813a910221521460,
    color 0x074652839a93043148294587261a9475670752968263112015340,
    color 0x2635037837668a95578949a18473749534965564a912021412630,
    color 0x24800654689372915a7687531a89546951663975a912043134280,
    color 0xa483439179a627032985a265849817438677568a5601512021340,
    color 0x658939792717a385465042189358a464a76268a4a310152062790,
    color 0x7347a863625274214836954a371465a576085a969a02113015240,
    color 0x7457430568a97392a45086941365984271539815a016023126740,
    color 0x27498341a0845779563a5879648246a962163a195610325021340,
    color 0x479531a78069a4836546487529a8467567039a857521312021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2308 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2308] treecertify1092_2308 (by decide +kernel)

private def treecertify1092_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x01352576594496817b6386470a98a860a1bab793ba21213035240, (packedPaletteRows 8 0x4c2055008a205108448241c0c1e048ec02)) [(0x2b4936879150a4586a41597a28456a89650872a95631362021340, (packedPaletteRows 17 0x17c000c205d401e9017420ba085d0222804f28008a01c409e180f084180a232011820ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb9a557156437682a86378a98b96097257931b46012123035180, color 0x7a5468942a0675193810647b8a2078595a74881132321032560, exclude, color 0x07438aa51890792b87b59214a82894a0b297556131347024310, exclude, color 0x6b487b26135288a6306a17b4769ab41828379a7021043134260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31898a7ab732067a46302b4875465b0618a672b85641312021340, (packedPaletteRows 10 0xf005130099404c882a180f02456404b0825820ac02)) [(0x082674993172853a9b6ab65407456170a59b5a375641312021340, (packedPaletteRows 18 0x2380138807a8045202284114108a0445009a5007220a8885c40a6180505028211308098204c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x64b208952756136971954b2374847650a714909102331537620, color 0x47a895123646742328645a9952356780568a9a9031114085320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a7b451640965243b9675043859705876996728a821213031240, (packedPaletteRows 16 0x3c015d40069011408798024901e4417140b8885c412e204308448245308298214c02)) [(0x0847298914790bb3a54387ba59a3819587065b73562121b031240, (packedPaletteRows 14 0x2f04114206a0124900a24051024860241412090d042380a530811820ac02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5a7b4a1643605847b2064856b70857692657aa7321213031240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7169384a89324506835a90a465924a8b0a16895a5621312021340 (packedPaletteRows 12 0x7d003e201f080f8207c083e0122441710438815c212e0497014) [exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x09b7a0732515ab45471864a7bab928563184349312024312570, color 0x940478768267905327286541939485694054ab0112331538720, color 0x036753734864514658258760959848097384ba9921112023460, exclude, color 0x09b6741a3790424a93874a926457a39b707ba56321612021340, color 0x0186904a357265376ba6579b496447a193b3a79221015451260, color 0x048653b415648647b83680791b9a27a954a5b89912021312560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036286a4517a84067358427a569871938a0b7a535641215021340, (packedPaletteRows 12 0xac205e008e900f4209a045d00a2221110298245c108a060f024)) [(0x07b26a7a51338406835642875a4871938709735a5641215021340, (packedPaletteRows 14 0x2f40158806a804d00ae6015280b92044881a220d10468815421260845030)), (0x7168035a5b334a98829b42b605485b0a1389356256a1612021340, (packedPaletteRows 9 0xfa007c403e101f040f8047c0125021a4411120))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x039726bb316a520445976a32988b66859a0549a3192171307b520, (packedPaletteRows 13 0x17880ac204502168055240491024482a1817090b8424412120609024)) [(0x18a509b723490365b97386297a6ba47ab5029a5b5643112012430, (packedPaletteRows 9 0x15a008a803d2022810540279402441260907030)), (0x07674a1834a36801538158374a93ba87640b456a2912225057610, (packedPaletteRows 9 0x15804bc013d021e804930069105c40a60907042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x05188a6347631b478571a0373a370864a4b3529412225058610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x52700488a436b938741a436b7596a175268698a1b612023532140, (packedPaletteRows 12 0x5c2056041700554109a043cc01e5001110486024122a0615014)) [(0x4a79570643816ab3864809a745967251876173890612023532140, (packedPaletteRows 12 0xbc1055082a8115402b9102c502e240b10228421c142e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa2404658386487a16039745b6a1752683587186712023532140, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa4ba370284b78239278b5a489716785093a8565541312021340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2179a587835347a965a3798a24498803197a32955601612021340,
    color 0x3a8700864522596197a4715902594967a488164a0a12331438620,
    color 0x6203a495486289a97539865172456157a80739818701342124360,
    color 0x01476389a5625a0482a72a4896498839170a98535631612021340,
    color 0x07a4698a51990428354124785a45783a7909725a5631662021340,
    color 0x382964a870475a9768320a75944567a0651a51825611362021340,
    color 0x0785394173a906624381965a472a7837590a79685641226021340,
    color 0x256308a34a7a04989a48387941624657859609725611352021340,
    color 0x077338995682a407682541456a89582a170a91765641326021340,
    color 0x07896371a4334597729455460a48aa80537935a25621612021340,
    color 0x566a430972884365375018739435728946579a81a012021412630,
    color 0x8934640375793472a6801895634622a765496718a015021521730,
    color 0x3294818758035a2a376051a479654790358a78325641662021340,
    color 0x4557314249186203932a870a9645a3508a5418596912739071820,
    color 0x128a4579873372646435a75406a82a53172a36895601816021340,
    color 0x6294738a516287438943a754624891307683796a5601512021340,
    color 0x6098514a391350745730649718478870543748692912226386510,
    color 0x16830753896a35a58966029a844569481355a3497921012421360,
    color 0x34758712a0845947a69906453868a29075aa39675612123032140,
    color 0x8239a136920654a543808a459667a790821975685641325021340,
    color 0x378765319084a6925a329a4756a971658707a6926541312021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2312 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2312] treecertify1092_2312 (by decide +kernel)

private def treecertify1092_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x2ab0879935b4a8b734551436b42a9192a78758316810025312740 (packedPaletteRows 16 0x2c403e00a69015420aa0855009248091408890444226120b0503812332019810cc02) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3619466b075194755824b75328893567285b6a4120234083610, color 0xa85b162a5b8a334623467b3a946419589278108410052652130, exclude, color 0x37792652a941358a932b6975466a7315b93a706140012512340, exclude, exclude, exclude, color 0x4b5728640a65b64b15a4793a4776a35ba576287310132013640, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7189a7434580564ab738321625ab7628957b16285630451012430, (packedPaletteRows 14 0x1f100f8021a101502266013220a8a034412a205704288184308218112c02)) [(0x172a8b7235803798a656495749826b79632359685640115012340, (packedPaletteRows 17 0x38201c045e011a820f4083a0154c00a5013220488444412e1097024b80a1b20298404c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x42853b3b1a0757547a91291b8aa397b58274b65190432023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69a5247b60963485741ab37974295428a651856b3b10123052170, (packedPaletteRows 12 0x6c044d2022841340289105c212a0a11030480a1b08298106c02)) [(0x49a058434736a5672a321648a65b818675389672b510052321740, (packedPaletteRows 11 0x26081301135009a404d0826821340879200c41098414c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x258a764209456463735898394a3027a696a836511a125032140, color 0x8395172636876845145a995a414069386a284a4012532032610, exclude, exclude, color 0x3871a329a566457a1b738729b8017825ba68756450426021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa9490481465603972516378954b25643678908515731221028340, (packedPaletteRows 14 0x2b4015880ac2056082b01158047a084d022e210708468285c121a084f030)) [(0x89b6018315a6073442a97176582745a5a6830798a934221021340, (packedPaletteRows 13 0x17a008c042e012690134109a045cc00e5017240491034121a084b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x23674b9b7843679a42891765a698a674b0465b80132210a1430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa62487a42530315631b7493876139752a81b72685680456012430, (packedPaletteRows 11 0x56102b04158029a0844c02e205309078425c10a60613014)) [(0x79a46874852051363a18412376829215a78b26a85630456012430, (packedPaletteRows 11 0x3e201f00535009a404d08268213402a9201c882e2057042)), (0x925b837a3540a3b8471893ab751657159a0b47a96582412012430, (packedPaletteRows 12 0x9d0006100a9005402a940045012241110488813c21060907030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9a077266258154b735448396b6453283475537988410021312760, (packedPaletteRows 12 0x9d004e20270113804aa8035202a8215408aa013430060a03042)) [(0x5a0b72582b343ab937413486ba837248a57985a16710021412530, (packedPaletteRows 10 0x17100b8409c013d402a821340289403c40920909042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x790bb5a35858a7b627164ba631319658658a286120032123570, color 0x7863492598b5134550476145b940137896278a9012612762350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a0463835921744b56129758174987356945a84bb910032723610, (packedPaletteRows 13 0x118045c0135402a8405410aa044c901a280d10298604c108a060f024)) [(0x69081b43529654a2678ba7838349a4536b95a2637410012321680, (packedPaletteRows 11 0x4d0822810b402a9105448062103104b8481414120489014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x85547136854a3b7673691b4a8197b5426b8a70a210043632510, color 0x694a3752674b9456425971759aa5163b28b5370013012321690, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2487126879a04971653372695a198a98475936456510382032410,
    shareMany (0x8295b7993a4a7b471833b759163587185b0a48b96502412012430, (packedPaletteRows 6 0x2f40118802a405d040a804b220)) [(0x8a134254a572632738419876658b976a2505b69ab903421061430, (packedPaletteRows 7 0x46012300554209a085502265013220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x36852567a94467922745268a873a50435879147aa910132013460,
    color 0x36292477a534a641a5389476a7859059271981655610326012340,
    color 0x79a968a34426753624521687a85135147838473a0510052321460,
    color 0x3a82947182693574235563899a3870176828954a6510475021430,
    color 0x28567a3a56931a9443586893579a7486928a44560710021412630,
    color 0x933568781967a94552a832548745648139aa72930610012421350,
    color 0x1897a9339a443586745a65738a3790547866245a5620112012430,
    color 0x4a01236796836475374972855789185a3616298aa810032512640,
    color 0x2a047583585634962744769838417619753a78625910012321a40,
    color 0x193598374048757a8262196462589a73698986535640271021340,
    color 0x265978385366471a4358a3a18798723a257164650710024142530,
    color 0x2584389784a1370961a34496a89a154a395a93685602612012340,
    color 0x5968a23263773a84378498691a465954a17427190410052152360,
    color 0x528578a3a49a93513644986526a98683271936170410024162350,
    color 0x4a7527a83263649814316a57a25873705696135a5604821012340,
    color 0x890375846284136425336759a2396964518457695a10027127430,
    color 0x94134815a0395737689a164245768687359798a65620251021340,
    color 0x8a71531960239498346168572658765a72059746a743821021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2320 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2320] treecertify1092_2320 (by decide +kernel)

private def treecertify1092_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x043676b351789aa292890475b7846193876927815641532023140, (packedPaletteRows 14 0x2f01018044a105d021a500d22028285c122a0615024b64053040d8114c02)) [(0x0a21346659b2b898278504ab43b79895362b7385564119a023140, (packedPaletteRows 20 0xae0006012f00555006a4055081e821540239800ca00e220d0c068483c140a090504278183c05098104c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9a55361749626443798a58a2496085723695878021113023640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x483769b1407456ba92850a94a9b83302b86952a85621135032140, (packedPaletteRows 11 0x26021aa01148069803c881a210d102a8245c0c0e0496c08)) [(0x4839a48150745636728704a569273702a86b5a685621135032140, (packedPaletteRows 16 0x4c045e00a29011408ba014cc0264813220a8845c409e109704238125b04258114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x385624a64a5ba5201598459b8347683a964711a021931032650, exclude, exclude, exclude, exclude, exclude, color 0x07965a1934608a84847a349675752a6083a9756221153032140, color 0xa703976b914576738096429468864a52b46824b152013213590, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0528493831775a2ba3b3640a17648b3b7a9589841921051658230, (packedPaletteRows 13 0x1a00bc025508168109300294014881e280d108488234121e0857014)) [(0x06a839484791520a457924a37879a64275190b795631853023140, (packedPaletteRows 9 0x15a006a4035081a8203240a9105c40860845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0745896b12a042593b9a5649a2b56591a0a7956431b23023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0792387a7311ba6446825b480a6588a0657b81a75641263023140, (packedPaletteRows 10 0x2740154807a104cc026501324049101c440e2045030)) [(0x048795b136a26308682a57329454a7865a0b49a73921119075620, (packedPaletteRows 10 0x2b02178024a4055042e8051300691014502e084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0384234156907957a59781619a4725806475879821326062310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3874068a9b110a76492243986879497a860b213856a1263023140, (packedPaletteRows 6 0x2f004942079403c882e2057042)) [(0x0782364a7851879645a2a30969a849a0187b317a5641263023140, (packedPaletteRows 10 0x2f00475007a103d022e8043240b8814c212e0845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x41659837842969a774a862847a806129a963156031723023140, exclude, exclude, exclude, color 0x72a51b3502b696b830a85a89b480a62b9368556441123023140, exclude, exclude, exclude, color 0x0a449751185098a33ba759318ab95470275a456721392032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0714a599a4870584337a8b9563b2a29b7a0b58735621125032140, (packedPaletteRows 15 0x5e009e84074106a040ca02244091406884544092180905048245c10a20487014)) [(0x07b4958a1476086b7386475923479892630158b35621125032140, (packedPaletteRows 12 0xbd004d400e820f402998054a02e4813102486054242a1091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x483954717582492966029478a97363a86757865a5601132023140,
    color 0xa3549a886915094744970a257386a027368182566721135023140,
    color 0x093837a14a720582575483a6a98472758a06a5985641123023140,
    color 0x36297945a04758475208a469984638a0635a75295611132032140,
    color 0x02879157a839046a89a468573452aa28930793565641126032140,
    color 0x089574a1493826076a443568a239684a75680a355621172023140,
    color 0x079835a6431a25497844397805a9885072a19a875621123023140,
    color 0x05a73a4946172908276863596a9748397a0198565641125023140,
    color 0x37a46a09a478694255089314429871528677953a0821023153640,
    color 0x2998764570415848a37a0465a348780a3796a7395611226023140,
    color 0x0269a87511a874394248960795a6373098aa87295641632032140,
    color 0x701869753a4450a6856a624783946833758404390921152327160,
    color 0x387449683511a90427565a3984924a58a97a71565601223023140,
    color 0x56476352398901a671605a8149847a80547347988912229075610,
    color 0x85a43479a18685042763571912a674795a67368a5601223023410,
    color 0x64724351394968a78895067425874389752972855601136023140,
    color 0x24a50796480247937389a564471596912807386a5612513031240,
    color 0x3287693810854674260a34752765aa90562159a25641183023140,
    color 0xa203413576085a786286a47587264397820957825641135023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2336 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2336] treecertify1092_2336 (by decide +kernel)

private def treecertify1092_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x84753962964173752063a5899218ab47a6163a49a510223014780, (packedPaletteRows 17 0x11c008c405e0112820940859802c900e2417104b8420c10ae048101476405b042d810ec02)) [(0x87a925aa9643651390348b1a649384568b9b18475620251014230, (packedPaletteRows 16 0x7e005e009ea00f4801a103d041e8117402392014408e1815084b8210405298102c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3259154b86ab8446a28b7a1762078651596a468120334031520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4675296943761384a06a389579258b84a928a574a520113012460, (packedPaletteRows 16 0x1c105e011a840d40859205c410a20470c0b8421c10ae048101436103b042d8116c02)) [(0x4695136783792374a0ab936886a2bb78a919817aa2102230b1760, (packedPaletteRows 19 0x27001302098084c0226009a900d42059802c9016440310888241c10ae048101456102b0415810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80b3247a439347917a667a8253159387a98b04565b20112812430, (packedPaletteRows 10 0x23040d8106a085cc02e5017240a860342426060d014)) [(0x361774a2983845485930298417b4259952716a975610358012340, (packedPaletteRows 10 0x2f010d5006a4035081a810528078845c12220841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x645876216437578b0852a6453b48a4583b7149b120132032160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b840374356937312546b7295876b16587057a92a598412016430 (packedPaletteRows 8 0x2c405d402e90174206a085d00a64807030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5762b5a3946787a8918653b495b476208963b38120123019750, exclude, color 0x2857569b57636942a3685b76a804978197a13b8110223031960, color 0x6247174537875a28805a643465581267a38569a012013631240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4718283324964b896bab6891a19730b9a4597a485630126012430, (packedPaletteRows 12 0xac0415401e900f420b88814420a208d0c0a8243410a20481014)) [(0x172869a82a7493346b8b26a79a23b0975a8a58465630116012430, (packedPaletteRows 10 0x704038087a043d00924807220b88824302e1201014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x26532675b7281b450164746ab8547928a874579130123083560, color 0x29a13189b8479a63157688576aa386b06837957440221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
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
    color 0x8a6465129437610549a289a5286985a7548a971230113035620,
    color 0x4ab8269263737478914655679827386065879b9110524052310,
    color 0x459728791a53758209164a681303486525a6898610732432710,
    color 0x40b629846913755298b74754388745609872ba3110332572610,
    color 0x3782b465928679b50168b474936ba7938527556140231013240,
    color 0xa3802424ba978467723865b7966157808976b56153412012430,
    color 0x1349186249478754537685b763867b90b7629a9230512052430,
    color 0x6957484354237503917844789628396581523a9120761061240,
    color 0x185972930b69ab29b78a5a48576735803b52956438112012340,
    color 0x69b318897673aba708a53912789b4a6b97546a4130221028630,
    color 0x5273847b35964682436a875a5761567082a75b6140213013240,
    color 0x9842435316654375a5682745684718607b892b8120312071350,
    color 0x2755909a7b8a5364a2637a9681187459b283747016012312560,
    color 0x593a609287636520875947819a4618736938507124015431620,
    color 0x312b62438915632574869b86947389b09a863ab410512052340],
    shareMany (0x27a38b536145ba487068143959a48649735459a79b10221026780, (packedPaletteRows 11 0x16080b010b408a94054902e440d10418215c0c2e0481014)) [(0x498b73a3714562b94280146aa64b80386795a867b910231623740, (packedPaletteRows 9 0xb8027a804d0216805128089102c40aa0903042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x85533743624a676375498b286707b53a7ab41ab110224025180, exclude, exclude, color 0x258769369b4a683b317594ab37698574179588b010221721630, color 0x4a7358b69b5132864792b79b41156780537b628620312017340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x76459a68a94276382463759aa9285024758317585810123034160,
    color 0x0215a39634a7129653476958768419728a059a728a48613013240,
    color 0x97855362a675a694243679a88a419048751315942710223041560,
    shareSome 0x39192b2a31847a4b324759688b56757a810658b2a840312019340 (packedPaletteRows 4 0x3c015d2026810d402) [exclude, exclude, color 0x6b58124978359ab14586791675b89760a372987240112062340, color 0x75438a6965137652013949128406425848973a9120763852710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x56439a7813675a285a33a81746a97280785494566210221041530,
    color 0x297a86337a9548634894602597456017658958a7a810312512340,
    color 0x16844a798327345a76335a9839528028547a7465652011a012430,
    color 0x629178a289748a364340917557a190524788a563a910623432610,
    color 0x6739a34358a792a877501496285960456385a8634110221625370,
    color 0x046534869185931477285a46a654751678037a86892a312012340,
    color 0x3a748195983487284530396157a27536574985469710221021430,
    color 0x2486067758a54341953625497a1a7865670a73289839112012340,
    color 0x92763188573a59536976805a725460761892a4984910312a21350,
    color 0x4a79326856318a981a798475a285627096a637a55604321012340,
    color 0x25a937692a885337557926a4486a7034768768946410112012350,
    color 0x8556a39476352a648049137592a744356783716878102210216a0,
    color 0x1235623a57a869487017845a958a6a89716876215640392012340,
    color 0x8707972539a81a94529a4657a186465a930386275643112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2368 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2368] treecertify1092_2368 (by decide +kernel)

private def treecertify1092_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x83927b5a974108464a80469571735a9650398b655612231013240, (packedPaletteRows 11 0x46202301075004a1054a00a20550c0a84854212e084d024)) [(0x94b786a27381094665b0489571a3b583509868255612231013240, (packedPaletteRows 13 0x138087a80252012840940879805ca02e480f12078841c411e2055048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x180a3b238938a479167960b62789702a38a7156494621012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8643059978201764a18729a6541b92a7598b97285643316012340, (packedPaletteRows 8 0xbc0135081a8049300388104142e084f030)) [(0x136249ab84207853458896054a76aa0b69295a365623115012340, (packedPaletteRows 12 0xbc4056012e9011410b9403c420a20570c0b8485421260851014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8234627a540a9687071965a987a503184175656139436013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x063a38a995764854479051a178a296787965a56241325012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7928ab39b5803964960725815637670859b285a5631162012430, (packedPaletteRows 13 0x15880ac0456012f00455007a4025081e8051240489044122e0849024)) [(0x47b806a372868495945174b629a41012678a2b375653395012340, (packedPaletteRows 15 0x5600a2a0134207a045cc02e500d2408890444222204d04868210c0c260481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7ab5380379536467a10395284a278294657869170b12041521630 (packedPaletteRows 13 0x98088c0135082a8209408aa015cc02e501324058842c40a61813048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09561a67b09859a69b4575462a28a64073a14b9421127072150, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a57695343970a15a40986532485107419a6a498b312213024750, (packedPaletteRows 10 0x2310118046c0155021a805328038a03c481e2047042)) [(0x08b3a74a91740595b48192a7a5b89295b80619785623357012340, (packedPaletteRows 10 0x2b010f4804a08350086480911038810c121a0849030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x579b341a6b264739ba645a4197214587b3a2940062013513260, exclude, exclude, exclude, color 0x842893ba54ba1471a92053b918073468a54b9b9102235753410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x498a02572633893566139a088a43507482515a765629146014230,
    color 0x48770a9369275432608145395698a213786a94166a15024321750,
    color 0x971643259107548a9a830765479380376195a6896524215013240,
    color 0x9815368473a02978a5271a05498a94630a9786956524135013240,
    color 0x2a640353654047187988379165865957a40578a9a911223023410,
    color 0x18302a7467573649963098a5a7485895a765a9686524112012340,
    color 0x45a309891358675a4076189558a7423a7646a7217912031463250,
    color 0x06535803767345876913748a749a24a96522851aa912061421530,
    color 0x695862784a0753467137058a7a52902a68985a969431123012670,
    color 0x27639157364457095a80a84169964a280756256aa412331021590,
    color 0xa14397a2a6814605856658249772948891a982575603315012340,
    color 0x34607a575849078359643529a8295a842708a7322912113014750,
    color 0x458372972a514609a68754a96894529a6589a1675603321012340,
    color 0x31a674882637a92959573a464a89113057879a265604216013240,
    color 0x268a0799a583273540a18546758394312796435a9712076461280,
    color 0x94557238445627168867350a61a98786a49372a9a902113013250,
    color 0x84065387a71389a396a1740597a2403a678159365624521012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2592 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2592] treecertify1092_2592 (by decide +kernel)

private def treecertify1092_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x98b42b7a423058371a6607a5487ba862806b11375651325012340 (packedPaletteRows 14 0x2720138803c104e042701138044a803504126017280489024422a1815084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34b2586785a07b8971317b06a56a390b248a16455624125012430, (packedPaletteRows 11 0x1e200f02158024a4055009e501122098823c211a0913014)) [(0x3a69547b98308748513173059676320b698817a55624125012430, (packedPaletteRows 14 0x2f1013500aa4055082a8213300b9404c420a2093102b8605c240a1089024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07382b49756a04638b51a2b748675b56a1029a375641352012340, (packedPaletteRows 14 0x2f00934802a0144c00e5011140888844412220530c098484c212a090d030)) [(0x07628a334b7a964519b95a0682973b902a1176455631425012430, (packedPaletteRows 10 0x2f00855007a1045021a6009220984844122a0857014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27b479238a6a098760318469956a860571a198375641253013240, (packedPaletteRows 12 0x2c4016008e900f4107a0424c02e501122048a024422a0851024)) [(0x8a020654396637374174a89572b9a9b8a63b98715a14021312640, (packedPaletteRows 8 0x8c0415401e811540228825c409a0853024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8549035376451a4b703a8492b47a1251687a72b87b12013823540 (packedPaletteRows 15 0x4e402301135005a105d0216805330068a04c48262113104988134141a090d042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, color 0x459048a7582a65076249318362351678768a46a213014731520, exclude, exclude, exclude, color 0x84796337a261a36bb8439917a8640587b6a4727020112814630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a23843569021789571968a4896a565b920b83975624153013240, (packedPaletteRows 12 0xbc0125202a840f410aa010c880e220f09088245c109a048f014)) [(0x35b071894836413626978345a781925678076b959a42113057240, (packedPaletteRows 11 0x1e009a820b408b9805ca02e4401140a88414212a0911042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6377920348a6a268590845314816515879a549320a21073517260,
    color 0x034357a64a49658a98910564479a898731a127655621236013240,
    color 0x2639185534843769a47a7901537a36884a9565460810221721430,
    color 0x638920554a2a87789a1378a9545464971602a7390110263463250,
    color 0x4190a672845759897435270a67581104658a28945633a12012430,
    color 0x47582017936a743749163a852a96108a26465a933610523452710,
    color 0x2993645375868756a61704a9a86940475384a8137510221a21360,
    color 0x0557a8a43109a3179429675896a48318560798536824712012340,
    color 0x4a807396485257759a1a0689133276858a1275469613024124530,
    color 0x39a97866428405715432574a8918426a38682a575603115012340,
    color 0x48650272695a9135796036a751546748a29973188912043134260,
    color 0x7a86937256a45791468849a5a4926320876175a95603125012340,
    color 0x58040262934a9847384a16753a784927163759a16713025152940,
    color 0x5308673479a534a857920346a81962516786a9484012014621530,
    color 0xa7628249345771496395480a1a836839a27953a85602115013240,
    color 0x14978925305687496706a481a1927280735658395634126012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2624 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2624] treecertify1092_2624 (by decide +kernel)

private def treecertify1092_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x6a024593678635957361730498439ba598742b748012051412630 (packedPaletteRows 12 0x6c0215402a9015420aa083c900a210510218283c122e0843030) [reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0779483a4b662ba414a6b89981a7891730a8956231276031240, color 0x8431679720846795b864905727b90b5168a9556123312021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7258a3b3614765657840352489b9298571646879a912013413720, (packedPaletteRows 7 0x6040a840d22008884442261097048)) [(0x78b04693769a744a9631048537ab52316b9961ab5b21024321670, (packedPaletteRows 5 0x114808a104500826005024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6417ba375089492ab4386b585a290574a59677b041126526130, exclude, exclude, color 0x0139a672a098a97668a1754274975120b578656414826021340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa29093b89b345a4756a1670275b4960159832a765641752021340, (packedPaletteRows 8 0xbc2056022b0091480886034212e0a17042)) [(0x9b87a403613a544256b217685816b04853ba67386501257327410, (packedPaletteRows 10 0x1f20138409c104e02270093802ba405500924407090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x187b412073ab3784308597958b081957a495856925412021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0ab9537382690185a67429a374218184790537844912516067520 (packedPaletteRows 13 0x13500aa4035042a8115402b9805c9022441310898811c300e108d030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a5074638647125467a8150326781805a7667495b531223029410 (packedPaletteRows 10 0x2702138089c020d082a8115402386024210e0851024) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a8474b05279651387694395b69567b06879256412351031240, exclude, exclude, color 0x65069480752185425489739714a783607489642231132073650, exclude, color 0x0978b5708a452381ab93738ba9275ab04981256123451041230, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2a9547684905478a9081a4759a7121078266358a5631325021340,
    color 0x6401574367283489276a8905134a1862397a67a99051025325780,
    color 0x83a701837159645796409635816a74256876489a9a21023523410,
    color 0x76514a9359083428165367a9a2985450638894766a01227327410,
    color 0x84056926a4168937437204a5927a57a386929673a015014312650,
    color 0x596a05743165316a8073148928a478496527682a9a12053432610,
    color 0x0459637a8706163486a549377561442785087a3993211230a2860,
    color 0x84760a5a19862429743469180a3768a0a49672975312331071280,
    color 0x83a671834463052a6491873695729a8478a94a575901226021430,
    color 0x796801538467355364225349075a90491869a478a712213061850,
    color 0x7a931866183749a24355a368273954508671897a5604221021430,
    color 0x46703a935208567646938475a78695427808597a9a12113013260,
    color 0x485247689734673413960a851659a75a6929a285a102113052740,
    color 0x187a49484527635a8a1795644965a2568703a2195602381031240,
    color 0x6395a267096895184087254a1a985810736a28735643a12012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2688 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2688] treecertify1092_2688 (by decide +kernel)

private def treecertify1092_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x16807759494758381944786205a94b120967aba65623315012340, (packedPaletteRows 8 0xac040e011a840d40828824c142a0913042)) [(0x49706857bb735638a1b21b7a0519284a032696a95632185012340, (packedPaletteRows 13 0x9880bc2026081302158049a80452026840f220886044212e0917042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb720632a5107944a862a54376b95a567b10675838914213015240, (packedPaletteRows 7 0x1e202f08178023a403d082a2215014)) [(0x8260aa27310894934a8459286775a3a761056837b714512012340, (packedPaletteRows 6 0x2704118042a0134882a1213024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x09586b1780a2a157738a956a696157804578686324413013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1389b481720965b5947783a6695a7071685a475b5623412021430 (packedPaletteRows 15 0x5e080701158023a101d022a8051240b9104c4402209310228215c0c2e0481014) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x359b4728a43a794508653b1a39491587854ab7a120012821430, color 0x08478a9370528a647a1631975aa596706417256321452021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b56a8a9446a7b3740482735937b11783697b238a810012312640 (packedPaletteRows 9 0x58809c0435402e820b28059204c421a2049048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x657a416323a653750531974a453989476a7949a120021421650, color 0x6413549a0b9863748749b15ab493a26078b6aa9210721872640, exclude, color 0x5649650a48b3758ba0964946a2207861a836979121523021540, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa941337b23547625a27865a98957653968465a890410012621370, (packedPaletteRows 13 0x178408c0456011e841724049105c50062103104b8605c14220917042)) [(0x7246337a239454a9b039158696ba58b462719456b810021521430, (packedPaletteRows 13 0xf8405c103e021f004d5002a0454902220950c0884254142a084b024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x890937743b551347607841927548432685b36a9125021812370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x783a4529a4179395a6363057818937a2a84794650610621512430,
    color 0x876523a6746891a584392a7806465798514234a70110312542360,
    color 0x0274554a92830693687a81958713a19a820a68976531426021430,
    color 0x25a926879463a13740486a95794383182675a9178710025652140,
    color 0x5684a37326542739801935769826aa496586a4197910021521430,
    color 0x0378a2428a079562a371964814756a98170628735641553031240,
    color 0x429736597278538975a0689a1338a195a8127564a410026126530,
    color 0x729244568a8709815a71489a5667a8462973a1565603321012340,
    color 0x58876659292a183a269063a178456278a19a37244910053135260,
    color 0x3784694831370a79a63572986a15821875aa82965602419012430,
    color 0x3a048924a534165737690384642a92795618976aa015023172540,
    color 0x1893223465784973672a05916598a819756a76515604382012340,
    color 0x673743794635268450958413432988216975896aa510025127630,
    color 0x9684395308768176508627491549a790835a75395624112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_2816 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 2816] treecertify1092_2816 (by decide +kernel)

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
    color 0x1953742827470365a46894950681a840853726a95623176012340,
    color 0x371257894a30946847593042a8a84978a05196a15612352012340,
    color 0x0723a65a87449a02698918435784a765726a01986523163013240,
    color 0x035a74837219657654369804728a394541683958481201262a570,
    color 0x76a939438309765287a1354a8928954a685404658501221421630,
    color 0x2a782a44589948363851771902a41946557986975603152012340,
    color 0x697708a2495a5836537640652849a694857133978912012412760,
    color 0x7894385243767a981a43752946a19653506879a35602112012340,
    share 0x438208683b706b45753b537284745a367b480a575912112012630 (packedPaletteRows 0 0x0),
    color 0x47a3452973598281a696397a45197a6250678a655602113013240,
    color 0xa3870957a25769935288641507546a30726a364a4912891031250,
    color 0x62884135745a368473a92a147679458376850a795601251021340,
    color 0x140a524589867a6574301627487a465a7861589156323a2012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3074 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 3074] treecertify1092_3074 (by decide +kernel)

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
    color 0x0843879a24671a039a6549586316846a580578246523912012430,
    color 0x37468a5826340897794219045aa760925689a8315615361012340,
    color 0x45870a3670a689314956592837165894560a26949723112012430,
    color 0x17304659a0968346753a75924887538a79092a575a24112012340,
    color 0x498601483655639a243783597106a5707395a7a47912821021860,
    color 0x2386749a392145069587a4278596758271a8a5375601316012340,
    color 0x379459392a413a868416a6759362528075aa15675607421012430,
    color 0x897301823a406a27439659481a75448a920a46795912326068310,
    share 0xa47326a6a23847b3468248756a795165870587ba8501312012340 (packedPaletteRows 0 0x0),
    color 0x627703a7905328a354956984a294738167084a694912415051320,
    color 0x4747365a90968431984978523a1658a9750582a7a623112012430,
    color 0x43476635a178049867509a875472aa09216852a65621315012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3080 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 3080] treecertify1092_3080 (by decide +kernel)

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
    color 0x60752a94a919187536421735a87368503767928a3410442562910,
    color 0x279378436063a464985415975a49885073691765a810221521340,
    color 0x03239a89591a7446a78857017a56857029a198a36524661012340,
    color 0x573023a4821a9083857916794a34a672a97486459710125452130,
    color 0xa2a37848243146056879576a94459a896a2936275601351012340,
    color 0x4a7503986733967a6a5810a589645948136238617812042124350,
    color 0x765271aa95854796643803a5468539381743a4680812012342750,
    color 0xa8427634829756394186479575894120578935a15601326012340,
    color 0x7066a144548973275a9857639368a350689a48355910221321470,
    color 0x6a879948137265452787160a215a81257988a1495609456021430,
    color 0x30a59657a87563139849280a78639a08965298715641461012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3088 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 3088] treecertify1092_3088 (by decide +kernel)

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
    color 0x476804338094a63a567a25849a871156780a25975821312012340,
    color 0x1840972650a38497a2957864a8765573980368276543112012340,
    color 0x5977015437a05328a4836891476493a2845904a98912621061530,
    color 0x8a726955371749a6463126083569a81197a952783a01542042760,
    color 0x047901a63a525068815369471a83458746074589a912329627510,
    color 0xa49827528576483916a94a57914673706587589a5603112012340,
    share 0x2498473b2a85931b597825a471ba8356780689b75603112012340 (packedPaletteRows 0 0x0),
    color 0x50a9518458643a374a8607256387547a863249677012012321450,
    color 0x85aa827596479836595671a472945a62473487131901021462850,
    color 0x68749568a1946347324309a5a59287a5268927a53801013512640]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3104 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 3104] treecertify1092_3104 (by decide +kernel)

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
    color 0x13708650893a793a4a2768454a87595a38083a575624112012340,
    color 0x70687a53723865546399a80471a8349452683534601202191a570,
    color 0x7579a843663074a248616905872465937548931a4801221a21360,
    color 0x7983082a605a6823945463952a679671980845a35912415041820,
    color 0x24716a0356389454837756a295387a847638a4327901012621450,
    color 0x493085437a089435764825798a965753680297a35712112012340,
    color 0x7548739373452a4811605479a2569430658659a19801221a26370,
    color 0x474398593876185642a86457a16846753903972a5602112012340,
    color 0x6194a374283554867950647a7a286270638a83598601a21521340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3200 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 3200] treecertify1092_3200 (by decide +kernel)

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
    color 0x46873831737986a2946957140329a45569a786540410221521630,
    color 0x84a09a495907321843259248a771a845760253a86237112015340,
    color 0x57a2343796408a3684908462716458516a9972a1a910352152340,
    color 0x64503a4971068376384892759157a87a590287695932412012430,
    color 0xa069552933784667323578044536964a7598a7257910112412a30,
    color 0x4879374659a3137682856a49a19456579a03a8565602112012340,
    color 0x4076876739542a54754913688264aa83560361989510221321740,
    color 0x6a9235a305878147608746a91587479083597a365642112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_3328 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 3328] treecertify1092_3328 (by decide +kernel)

private def treecertify1092_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x736a096548a3529813697aa48397185273271685546901024124630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6146 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6146] treecertify1092_6146 (by decide +kernel)

private def treecertify1092_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2672a479934841605389a55786a9419a2886128a537650315012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6148 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6148] treecertify1092_6148 (by decide +kernel)

private def treecertify1092_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6847032aa5395439776981204581a5463a71599278a891062162340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6152 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6152] treecertify1092_6152 (by decide +kernel)

private def treecertify1092_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x8a78492a2645346571734896a859157a530867a2739650112012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6160 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6160] treecertify1092_6160 (by decide +kernel)

private def treecertify1092_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6785208aa8937346546304392153954a96147842a585a1072172630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6176 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6176] treecertify1092_6176 (by decide +kernel)

private def treecertify1092_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x964a345872369741825a53469a781a95270568a9726650113013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6208 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6208] treecertify1092_6208 (by decide +kernel)

private def treecertify1092_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x654853803632794872310a9758679a4626a74194761a01025125380 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6272 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6272] treecertify1092_6272 (by decide +kernel)

private def treecertify1092_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x72974839a6483a51a9532456897a189763578085326560112012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6400 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6400] treecertify1092_6400 (by decide +kernel)

private def treecertify1092_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa5306a9286073451397821794867945a6873a08a329564152012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_6656 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 6656] treecertify1092_6656 (by decide +kernel)

private def treecertify1092_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6770a443650483991735a8592741a98535678089326562112012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092_7168 : Classical.choose (branch_form_goal 0 3 [524, 530, 1092, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 530, 1092, 7168] treecertify1092_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1092 : Classical.choose (branch_form_goal 0 4 [524, 530, 1092]) := by
  apply from_cover_form_goal 0 3 [524, 530, 1092] [1296, 1312, 2068, 2084, 2096, 2114, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2592, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [4, 4, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 530, 1092] [1296, 1312, 2068, 2084, 2096, 2114, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2592, 2624, 2688, 2816, 3074, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 1296])).mp certify1092_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 1312])).mp certify1092_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2068])).mp certify1092_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2084])).mp certify1092_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2096])).mp certify1092_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2114])).mp certify1092_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2120])).mp certify1092_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2128])).mp certify1092_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2180])).mp certify1092_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2192])).mp certify1092_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2240])).mp certify1092_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2306])).mp certify1092_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2308])).mp certify1092_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2312])).mp certify1092_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2320])).mp certify1092_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2336])).mp certify1092_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2368])).mp certify1092_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2592])).mp certify1092_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2624])).mp certify1092_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2688])).mp certify1092_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 2816])).mp certify1092_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 3074])).mp certify1092_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 3080])).mp certify1092_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 3088])).mp certify1092_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 3104])).mp certify1092_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 3200])).mp certify1092_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 3328])).mp certify1092_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6146])).mp certify1092_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6148])).mp certify1092_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6152])).mp certify1092_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6160])).mp certify1092_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6176])).mp certify1092_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6208])).mp certify1092_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6272])).mp certify1092_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6400])).mp certify1092_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 6656])).mp certify1092_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 530, 1092, 7168])).mp certify1092_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 530] [1092])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 530, 1092])).mp certify1092 ht
