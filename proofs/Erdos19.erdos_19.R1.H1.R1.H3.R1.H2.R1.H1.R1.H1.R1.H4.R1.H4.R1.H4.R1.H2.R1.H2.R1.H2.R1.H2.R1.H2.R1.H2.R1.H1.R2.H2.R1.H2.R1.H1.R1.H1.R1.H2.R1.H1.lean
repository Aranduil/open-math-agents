import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1060_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 17,
    reject 53,
    reject 17,
    shareMany (0x27b350a9893a6753b16755648917aa0b6174a928b812302612350, (packedPaletteRows 24 0xa80450212804322039012440a6181308468242410aa0288d0046202302116008a8044a0524811210890444602221110908844)) [(0x20874a39b85937b5669375641b589960387b38244012102612350, (packedPaletteRows 23 0x56402aa01530079403c80aa2815120a88854422a209510218242c0c26028ec40a60422c0115014a20746052211d0914844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2051b403974a7a8b538a654a89759b878b3299a312102712350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x389704ab79823bb5276892a4594065878b39a56112351014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2534a05483b696ba5a49667581694b39718952347902112012360, (packedPaletteRows 13 0xb408394004502e2091048a8183b021d804ea8075103a80952110842)) [(0x2a83507288a4b345794a36957196a4a5919574825603712012430, (packedPaletteRows 24 0x2c405e102e8803402991004502e1811084b8245c112e084d03068095b40058116c02b5805aa02d4412a02b4905a422d2046848)), (0x495870276a3b694a8b84315731a9778412a194565602632012430, (packedPaletteRows 22 0x2f0407408a940448082281712068603c211a0903030b6805b10158116c0275403a80ad2816908b4814a302d0916842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x092348694a153b48a923b088b15227506ab92651134a6021430, exclude, color 0x2877a64549308a36a36bba746538a751287b665101542021340, color 0x128843ab9727048a3a941a5923478bb96a51856023551012430, exclude, exclude, exclude, exclude, exclude, color 0x21764979b085b65b76918a3857485981b974565303221021430, exclude, exclude, exclude, color 0x07383a49b846b71a96a0b71983978a6b1249856223416012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x30558a09b6492781b4658772b651b8796b9473629613203123a50, (packedPaletteRows 21 0x15900aa803d022a600b28049105450122415104a8810c2122024ec40a60122a021404090444602221290894842)) [(0x12653709a97864582a45b438a2905647889461374a21301731620, (packedPaletteRows 26 0x22804b28059013c482e220f10868604c212e029701206805b10218116c02b5805aa0254056940b4845a412d20568c0544222122d0896842)), (0x1b592803b673a46955872a3896b065478794512b4a31201721530, (packedPaletteRows 18 0x2f8011500aa2034a0264411140888154300e0915044a8213c0481a010c08b58022502d1088848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2148a4035756b6a83946a89163725078a96982755612531012430, (packedPaletteRows 25 0x5804ba204d009e50112209901245012208910278605c12020895030080a5404ada016c08b5805aa025441692004885a422d2096884)) [(0x362a994b5b7247057a8220851857b0564878473b5613163013420, (packedPaletteRows 20 0xbc404d401a810d402a98054a02a405314098904c4426211310498815c212da004c0845804aa0254408920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b562349b5b324a943980675a1625956819356748a02117016320, (packedPaletteRows 19 0x3f001f100f820ba2055022e804922038a004440e209301486044300916010a8025104280a12408908)) [(0x1a8954256b3473b5673906755b48630782a7b3848942112012360, (packedPaletteRows 15 0x604070103802aa8055102a8113280990124482e108f048b6043a88154054902))] [exclude, exclude, color 0x9562487375a0816389614a742949836138549b3022175045670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13977ab5808178963406728956609ba273b5956431224024310, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3078192a645455974a6016a5197b6928647b545102332936710, color 0x291b73a87a448b6863908673927aa48146a9b65103b26021430, exclude, color 0x2386a348945a7935976075859687697169a8246101a42021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025b4760397a38461a69528746568a571a3751268914302125340, (packedPaletteRows 21 0x17a000c0255009e6013280b9105c809e21070c098425410aa0256d00b6013aa0114416920b4885a412d2050884)) [(0x725a41603b3738466897928a465809a75597ba260a14302125340, (packedPaletteRows 19 0x5e201f020d22059010c4806220310418815c30221087042b6804b00996008a20b5015a482d220c904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x465191747828a3a782065a43879354563a27893021236056710, exclude, exclude, exclude, exclude, exclude, color 0xb9a024796378039982a460b501657837468b97a122314b14320, color 0x658b283757a6ba361140746570a1363279ba89a012452142350, color 0x32a9488ab5937785927a1465107468b6731249b015302124350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3851240786529a17a4767a59b74980a68981a3525613243023140, (packedPaletteRows 22 0x2f01174089a0134a0064413202b884141202088101478095b4025880ac08b6015ac02d4416a0204a05a48012216902)) [(0x658a984a17630b254a5b1308b549a05672b136959212342031640, (packedPaletteRows 22 0x1b800d82089803ca02a40511408884444122204f0c038243b401d880ec0876013ac01d440ea0274a03a481d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa629480a5613947871956498760657361758970214302532140, color 0x2b3980943ba14766a07a88a76b78964967b8365141223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x683780a9763499a4752184916805671598376ab214302521340, color 0x2895484a306785a19ab088345a065769a3215b6112342032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2678905a445a82b8a936147b46310765853b786a9a12302137540, (packedPaletteRows 16 0x2c10160082a00b40289405c882e2415048a8225c0c15a008c0845801a80952416908)) [(0x854a605a345b943a96291b63892107658926b8a47b13204128530, (packedPaletteRows 15 0x468002a0174405a0154a02e280d048b8223b021d804ea2025012a481d208a902)), (0x7546b05a245a842879361b9268b10765883b9674b912304136520, (packedPaletteRows 16 0x7e003e041f01015009a042d00a24053048a8225410a9a016b0085101a8095240a902))] [exclude, exclude, exclude, color 0x3256743889b49a45117721650a74859874a635601a623023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x07a394374858097b581a3a259728b7a5b25476513b421021430, exclude, color 0x207383899584549a6b6a145650b6a4a5642396a112302142380, color 0x2671595a46806967ba57b31530759b53a9271a4012132b32960, exclude, exclude, exclude, exclude, exclude, color 0x3504744629bb275859419b8478150b6a8527196012332138740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08b943a8b36286476ab772b9a936b1709a647a985611432021430, (packedPaletteRows 12 0xc2006040a881140899801c482e108504256202b0211500aa20)) [(0x09b8436ba9627a4863a772abba796180b96427b85611432021430, (packedPaletteRows 13 0x18400c081d4026805130089101c422a108f01456202b0211500aa20)), (0x07b84347b7629804653b12a8a368b98657045b675613251021430, (packedPaletteRows 14 0x2b010f408894044808e2813104984214120a084d030980a4b10295008a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x425b384928709a4697b83a739b3a7b598b93656011421031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x164328ba43505836b96797527a542a79b28ab1765601341021340, (packedPaletteRows 15 0x5e081aa00d4082a0144c00e4051120888844422a1095044a80a4c04a54410a02)) [(0x256b1485743087a9a583639419475983b87392ba3a0122a0b1840, (packedPaletteRows 19 0x5e800b10058085a0124c01e501722048a0344406210f084681834051a024cc4066043300915002a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x963404985a386286360751a864a408719852447522115019360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60753289394924361a64b4754657501b68b5761aa012302157340, (packedPaletteRows 16 0x8c014d10224045120b88814409e109304898224410860611012b60142a0214406a02)) [(0x23569b47438107398719048b985a805677a635895611224024310, (packedPaletteRows 16 0x2c015d4026810d300694034882e2815104b88154212a0895014b6205300ad5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x205907694b6743176898b41465138697572b9a8312502152340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x273591a78a664093a63534b763a056478419ab569b01221421530, (packedPaletteRows 16 0x8c4016020b00574087a012ca01220510c0b824540c218810c0886014aa0214410a02)) [(0x2964818763a5a4b879ba36b7a4905647881b5967ab01221021530, (packedPaletteRows 15 0x26800b01058025a2034a012440920258a02c30020887030462033020d5010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x263715a38907a6545468a974a69185954631a59107223023170, exclude, exclude, exclude, exclude, color 0x17982276024ab8a56ab95687607458348a56756435113013420, exclude, exclude, exclude, color 0x35a9412b472a96b2927b4a635074687a965b396016301731520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b72409576885a744612459a48250a9b8a8573696913203123740, (packedPaletteRows 13 0x17c000a8045102e811740229012c2126090301418094300ad5016a02)) [(0x09b89376a45154a64a7309ba25927490562349ba5611623023410, (packedPaletteRows 13 0x11a00898044a0224411202b884542106090f03068092b10218110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8943a652916a5466075a7598153798538921472013224043160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x283a6b48385167713554396b5740564874ab7156970122102b830, (packedPaletteRows 16 0x2c041600a28055300a9405488124057110b8821c30020286c08960132a0194412a02)) [(0x78420934387509438a6209a9b76056487b6798241a11231627830, (packedPaletteRows 15 0x5e00a6a00b440aa045c80a6209710258602c1216084d030b80923022d5016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x854320a9a95b39787a48163595864075468674a94b12102612730, (packedPaletteRows 14 0xb200b4405a011ca00e441714028815c302a1097048b8225c1081a006c40)) [(0x298b60735a8346894379172585b4106547872b59a913102512630, (packedPaletteRows 12 0x2c404d021a6017280491034481a204704848180340118816c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a60582a39867538a1527a8531067458268a94b913102712630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9255704a62bb3618863427179840654784ab8925ab11302739610, (packedPaletteRows 14 0x2710138109c022ca012405714078815c122e088701206802b10158114c02)) [(0x83ab23879740569a7660451b7a2a40b8741b65785622115014320, (packedPaletteRows 11 0x46202301074403a015cc0265013084680a2b10258112c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5898b434ab20963a509ab72561057834ba985b6122314514320, exclude, color 0x463047a99821369293a13a8405746882476a5a7511302825610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8a96908ab354182a73527473649065478147862a4713102526130 (packedPaletteRows 17 0x118208c0455102a811330098904c44262093102b8605c2116060b01206805b102d8112c02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x4832095581736a3860ab175a8996a405ba428b9123241015230, exclude, exclude, color 0x25bb8937408584a0a4743756807a9b74ba213a6112352032150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x056637b3a478057549896a124869a483028375a4a411225021360 (packedPaletteRows 11 0x5e201a500d2203890243026109304478185b102d8116c02) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x7582754930648a1594a089645708a7592a89569132312012340, color 0x054877692864394b2b90625957980431476586a132316017320, color 0x893756755b1a3781609427395064872b1697891043221826530, color 0x1a386a5947145766483a789690a78528915a773022104542160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x459b0561685107493a8b86a572435a391802a83bb913226026150 (packedPaletteRows 11 0x26801310098204c083e0213008722099013c422a1095044) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x21980b5436016789643b768a957845b05829165342132012430, color 0x12304b948528779a290a6a587b673a088b594563a2114014320, color 0x824956a812605a7625041468390564783784693712331018720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x786b43729a404587b279390a25aa065981839a675612413013420, (packedPaletteRows 7 0x3e011a500d220b89024408a0917030)) [(0x36ba2795854a4809419b108a9a5084a1979183655623523013420, (packedPaletteRows 9 0x17a006a8055101e8057280790114481e084f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0874286397b30aa51bba4862ba519547043a57815615328014320 (packedPaletteRows 10 0x2f02055004a014ca01e4405120386034122e0297012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x17473583626385983ab496a2649056478598a1426a01201921530 (packedPaletteRows 11 0x5e041e810b402894024880e2207108a8245c0c2e0297012) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x36822504739689155938a491475a2907135753460a12406167320,
    color 0x9345346aa68097857869607582416043827a95145a11227024360,
    color 0x0754238746aa2493986a691464575016a3a596178012302157340,
    color 0x945307a47983852a257963a683160547842718658a12102614730,
    color 0x792703a58a4456896498655681264917a32487a1a013203123450,
    color 0x8a071674738036496a3405a249860547821698479851221521630,
    color 0x7a3762045968a4a465439889471508671256813a0812302132640,
    color 0x9a674528a41627a64819727389a853406542169a3205182015470,
    color 0xa4239747932605795850461a8690653879136a786582114014320,
    color 0x382094a67048a972158a76932855768134965371651542a013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 1168] treecertify1060_1168 (by decide +kernel)

private def treecertify1060_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8356440a297513a68b238047657ab97b408a8b375612621014320, (packedPaletteRows 18 0x2340178208c041d2006880d20298822440a60897030980a4b20158812a80b4821a302d0906844)) [(0x72813095856430a876273b46a5941ab4357478ab561b126014320, (packedPaletteRows 21 0xf9007c0456010a90074400888044122121108498241c10ae060ac80a6204ac029441294024904a412d1080844)), (0x0399885a2ab613a75b2394607574b673408a54b85612125014320, (packedPaletteRows 20 0xbc101d2012820740299405c882640511204888344106090d044b8184b20258810a8085101a30291096848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0874831b4369487624210785a2927806b279665136553023410, exclude, exclude, exclude, exclude, color 0x07849582a57718a21784095b4913a40793a4556312925014320, exclude, exclude, exclude, color 0x0979812b523a077a2565a9bb46457a90a479556312341041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19528405a749793a6b3a801657645392082ab31956a2641012340, (packedPaletteRows 20 0x1c103d1022804f14048901c211e090f04478215c0c22024ec80b6202b009d5006a20b5015a502d1812848)) [(0x1b4697358a6102893978427a56456a895382a6795601342021340, (packedPaletteRows 24 0xbe000e00ae9017440ba085d009e600720208a03c41221215044281823200d6016a8075105a80ad2816920b48152302d0916842)), (0x2918a743a84b03895679b1a528456ba97395281b5602341012340, (packedPaletteRows 17 0x134107980348802280d12078883c40aa181704418185b102d500ea20a50122480d1816848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x764a5903501984865398764b233675257846348101229327510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85b7a10296a8658724652463a7b039718327584ab913204143560, (packedPaletteRows 16 0x8c042d201a881328079101c808620530c098483412199016c02a5802a30150888842)) [(0x26b579023578149b24657569a6503716ab9a31748a13204143250, (packedPaletteRows 21 0x58026a403500a6601720298904c410e1203048b8095b20118810c0285404a80a1281090484814212210890842)), (0x20a576021578a4b7646538bab68738b1689431279813204143250, (packedPaletteRows 17 0x5880bc0454501a2047090a82454112a084ac80b6204b00a5404090494812a300d1092842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x04738a19437b2a389ab820b7a9670a291b84765136862021430, exclude, exclude, exclude, exclude, color 0x2503b9786a11876546597a3967890a75693a89a011225823610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a7924a9573614024168a87a387490a39458756123556013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ab37284942b89b6ba971960a862573680b486975613421013420, (packedPaletteRows 20 0xaa200d042a8047280390114481e109104878220c0c15900ac1055802aa015440a92054882a41151206884)) [(0x7a34204b8ab924a76b89369827156b8649a97a3b5012103613420, (packedPaletteRows 17 0xfa007c803e021f0091480491024808220910c038485c110d9012c109540128811240c890)), (0x897a46b332a704762a5410ba57b35450b8373b565612126013420, (packedPaletteRows 23 0x47002340119008c4046082302118089a404d10268213402a9013448121097048958022a025441292094884a41251212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1382704bb34591577a988297a1456a39b6973a855602541012340, (packedPaletteRows 22 0x2f1003802ba401d101a804528029014c5002220d102b8604424260911014680943202d8056b00a5102248252044890)) [(0x23b89b75689417639378045976415a4b8754138b5602126014320, (packedPaletteRows 21 0x58802c1035202e6017140b89004442a2095084a80a4320298214c02a58052a00d4412a02a4905244292054890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28a361b48b954764505943697b7918396481ab6103226023150, exclude, exclude, exclude, color 0x3b1a098243b7a58a2368a67561835b9186b3565402124014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x289b5048375a93a86a93106b48573960aa8b65494612124015320, (packedPaletteRows 19 0x5e800b1005820aa011ca02e440d12078824c301e088f01418093b202d804ea8044905a441d1216884)) [(0x40879a08b2563748962123691a5175968853b6976a12403135420, (packedPaletteRows 19 0x2680131009802ba403cc01e500f220a8a054412a20570c0b8485c212d820aa02b4905a4401208e884)), (0x408b7706825aa78b362b936178569512b1538a622a12403135470, (packedPaletteRows 20 0x4d002640131009802aa204d042e404f12098884c241a109504498184c04ad804ea2055015a48012092884))] [exclude, exclude, color 0x387a40b7ba14b596a7420195b919a407b927a56123236021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x390a7853926946a2812b6a95490685b6413a80b412103813420, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5382916549b6b10a846990a385b280756a3b18927a14243023140, (packedPaletteRows 20 0x5e002e021700474806a2044882a4043120a88134301a090d042980a3b101d820ec0275103a80ad280c902)) [(0x364b99074ba12a87a51b2754988a505ba7812a9b5613234024130, (packedPaletteRows 18 0x2f40078206a4035101a820d40218a04c48262081044080a3b0411804aa20850102502d2400910))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0xa455237b620898b7474815a96707561762549b8013234a61230, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x350617a46598764a78b68592ba0857453792a89121403231460, exclude, exclude, exclude, color 0x253b54046a80a231936a0b86890756ab4286596311214854230, exclude, exclude, exclude, exclude, color 0x35748a2b29407487510345bb650ba772a563865a11263031240, color 0x489805373a742a6131368497590765624951797211204a68230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x439a30789461083b7a196ba8256b863a98267b945611224024310, (packedPaletteRows 13 0x9900bc021d00a65015202088804411a0606a2035013a501d2096902)) [(0x0a99385b7ba37208ba7928a65644879b012763ab6411352021350, (packedPaletteRows 14 0x2f041130019014448122091102386024210a060901496204b00ad600a920)), (0x289a33569577820a4a9b0b72564b0a89417ab4396411352021350, (packedPaletteRows 14 0x2f00858027a20450422804922019015c211e090f04476015a80a1280a920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x075438b865a8b9216b405647a9540627a645856311328024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5ab607a5327148b724b837491056876384b5aa8216403136520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72a153b8846480b4a503b6a16259045a8a8347655611623023410, (packedPaletteRows 22 0x1f800fa007c103e041f010f8042a015c8826209510298424c11260292c1096014ac0254412a0294904a442d2092902)) [(0x3ab1870a84749bba49097831625974b05243957b5611223023410, (packedPaletteRows 12 0x3c8045202a8815410aa015c881e241108468242a8821404a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0321749b936809a865b712354978b0786b34956811526023410, exclude, color 0x26395a7b765571916039aa877065483b9a56789011223b23510, exclude, exclude, color 0x780a1265437548a386547965a39681657382a09214207136240, color 0x0678484b9a7ab181580a63254a920b739a58256211336032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x695240812757a356896443a697a7850784234798b812113032560, (packedPaletteRows 11 0x37001b010520208a00444121216c80b6205b04115012a20)) [(0x97a260785141865aab944286716395082493982ab412331037560, (packedPaletteRows 12 0x7e004e2012820f402291004502a240111048092b2015500ca20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8105676b893296779b42465139a8754847259a5013201421760, exclude, exclude, exclude, exclude, exclude, color 0x687408b698457736430564819b4275095b732a5212113032760, color 0x9127348a83a062b8a0ab71378ba08b7667b4856413421021430, exclude, exclude, color 0x4a276413652043987a01872957089a6572a9656813431021430, color 0x4a388624035b62957907583b5967058b76b4a56112421031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1298b397435b34a865470278b3a714a9598a7251560b162012430, (packedPaletteRows 16 0x1d0056020a9007300891034481e180f084b8225c10a60252c8096084300a94416a02)) [(0x34881a394a60926b7658b2971a5b818a62a6b5386501342021340, (packedPaletteRows 16 0x3c403e082e821530099403c882e221308458245c0c2e028ec8076203b009d5002a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x12a9347936478658a079823a814a968247961563061a2012430, color 0x508b83729541368937424793b36964757ab56a9105102412830, exclude, exclude, exclude, color 0x25466a7148a87133a140367588965a947584994103227025130, exclude, color 0x268405583a0743a76619478456a68079a6835b7132421015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa84130627387b9346574b263316487ba092b48175695152012430, (packedPaletteRows 13 0x15c00ad0056202b0415808ac013d1022821320208a03c122e060ec80)) [(0x13a9765b381240174b8a59a2a98058467825a794780b132425130, (packedPaletteRows 18 0x7004544069804ca026440912068815c30161217084a8244404999014c40260132a019440ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35245761480264779a68725b78481396a6253961032150b3470, exclude, exclude, color 0x8579567a0264546812749a1834769863428759a103215023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb827508169450a63ab2a458949b387540675a42b9413612028610, (packedPaletteRows 14 0x2f80178803c020d2022804f28079103480960905030380a3b00995006a02)) [(0x045675aa374826053994a7162a9b946a078956121613231024530, (packedPaletteRows 19 0x5e0122880940288a04c441620910c098485c2122091104478215c052d9016c40b6084300ad5010a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x08b4a8371754246b9a34573a3a0987527389196219205153240, exclude, color 0x0773a9941848b0ab697ba6573a8790829b45356213412023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x953147a26856a9826531947a4a5058476a869315b702123013820 (packedPaletteRows 16 0x9c104e0227008f30089103c481e2047090482404050d9016c10b6015aa0114408a02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, color 0x246906a7538269357319428781508476489a76a153102714530, exclude, color 0x082a65b5297a9b751ab32356970ab646b72a973141402695410, exclude, color 0x83650bb68a4953985a153242b350847642a8b9a126201416830, color 0x26845b718337ab864316967b0584671ab5648ab403221021530, color 0x21971a69853736938901aba6507486ab5869786053221b21530, color 0x25a15876379493a03648796a741a898a4791568103225025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab2640926a33498b89b713629a951085467756a45b13102412830, (packedPaletteRows 10 0x2b2015808ac025d041e804d22048903c109d900ec40)) [(0x452a104386b834917b52b5762a6750654789a8242a13102876130, (packedPaletteRows 15 0x260813010b480ba082d00aa600728079105c440e1211048b80a4c04a59012c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x48a2068273a7b367813245ab510754867a9486b513102412730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36aa9047293b738a2304b58641589a4071859b6a5652126014320, (packedPaletteRows 17 0x178403c021e009a900f28019014c50262413110b8605c122e088304218093b10118210c02)) [(0x17ab0593b98a03856a2964a8426873690985a6275631215024310, (packedPaletteRows 10 0x710098087a403d102e6017202a8245411119008c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x354948524b096a326607584a818a0641b6389b6112329015320, color 0x388509b956129389446174ba057468a6b38456a211302425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9ba8506372769546b812534975b0376a86894b37ab11209321650 (packedPaletteRows 12 0x4c105d202e820b300489014120a084301418092310298210c02) [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x8564a32490753528b376054a48061748b486a73112325061920, exclude, color 0x748935376a552a61038496844a069725a9786a9011823623510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x142b873b93a70867a9908b23a9b05a497289764a5643112012430, (packedPaletteRows 10 0x7010380269105c80a224111042881340c2d9014c40)) [(0x125a63b4698705835b026a87b714087657a8b5415643132012430, (packedPaletteRows 17 0x138402a404d100a805528089103c80a6280d12068814c3026091304498214b20258212c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x76802a5b43b89526b8567397a0986bb18965365142321031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa5280b46347367a574b8b0632597b127809835974512315012a60 (packedPaletteRows 13 0x15a00ac405608270115804ba0834a00a405709038244410ae0291012) [exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x4238baa948732b8757260595a81097583b7a496012314514320, color 0x3870a36b10658726bb857415b9648a704a236a92143210143b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a427853b966480a13769285b958592b62a6849b5613431012430 (packedPaletteRows 10 0x1f20018042a0124a01e280f11078823c409a0913030) [reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x18328b6a720a89b747096a920794b334b967856423116013420, color 0x749567380468795a4a1986253a0495284391781103221523460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b687ab8432409a74909825b215904b861b493675626113013420 (packedPaletteRows 7 0x1e041e600d28069103c501e2095030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, color 0x8735096a0149a67497a32a5831876027a149664123452023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x759285724a870b49ba046987b3910ba4236481256a12335035170 (packedPaletteRows 9 0xf808aa204ca026404912088825412060895042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x805609b34582731b4896724a919a663519b67345ab12704175320 (packedPaletteRows 0 0x0),
    color 0x159337aa26874803896461a94748957622a976185602351012340,
    color 0x0856804935764398a79535712652971a842683197a12403162450,
    color 0x895440a32a6a37192a73598676505846797416836812123074a20,
    color 0x46750825378a791265825a9429530918694837616a13204143750,
    color 0x70610388a6359449a5152a9654696417837896a4a821302421350,
    color 0x40a26497525983378a53614976a08561789567429a13204126830,
    color 0x84306a65869053975473a028184058476516a7844a23112712530,
    color 0x9a4057136a379815730857a66423785048963a52562121a024310,
    color 0x3880947a5647a97a25a39286152094357914a6855623116013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1288 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 1288] treecertify1060_1288 (by decide +kernel)

private def treecertify1060_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x87a952073428139a7b768065a2895693507463585614124014320, (packedPaletteRows 25 0x178208c021d201e810f40299404c8826404512068820c121a0897030a6401b102d8116b00b5405a502d2116904b4604a212d0916844)) [(0x3a44a983b95812703857a04927b68705a9b6894a5612351014320, (packedPaletteRows 22 0x2f1003440aa043500ae500d20298843c412e180f0846821440c1e0292c8046045ac02d4416940b4903a422120848c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x540a4398ab623914b73a49b74a017386839b768125205125340, exclude, color 0x480a58991647326a273a679397510a789156456123402128430, exclude, exclude, exclude, color 0x3849204a9b8a131758429b879505749879ab856215371014320, exclude, exclude, exclude, color 0x293a0745819783a732065852964859073a47556614621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248650743ab8a3987843b79ab1a959a4b19275485603112012430, (packedPaletteRows 18 0xb2005880bc0434c01a500d220690104502a084f030b640430215500aa2095013a481d2106848)) [(0x495732a8a7898047b39a505661a93b04618624a75623115012430, (packedPaletteRows 23 0x26801304134409a013c880a2117104a848542122091104476402b102d810ac02b5801aa02d4416a02b4905a422d20568c0)), (0x248a56737a9803a4b347993ab13a88b4919b48575602112012430, (packedPaletteRows 21 0x5880bc0416009e900d300a90104501a240d108688234409e180f084b6012ac015500aa2095013a501d21168c0))] [color 0x78a18634ab7904863479926b2375428726ba756105136012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36820567a81a801591a8297497574667a942849103243723a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37194a8247b8b526a6a7052a8b710468789a75465623513013420, (packedPaletteRows 21 0x7880bc201e00929013300994034882a2097044b8214404ad9002c0816015a80ad210090494812a12010892842)) [(0x2475a894968334105b627a6823905746813a8679a015321918420, (packedPaletteRows 25 0x58806a04250096440b202b8903c2426108101466405b101d8116c02a5805aa02d4056940b4844a412d20568c0b4425a122d0888842)), (0x3289a875b49840a626ba077b529190685a5b49765623413013420, (packedPaletteRows 21 0x78801c021e009e810d22048a04448222111102b8605c242e109501216040b009d6014a80b4843a412d090a842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x538096138b260529a592a4659381a54298731ba160442148360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a5793b748280ab65ab1672539a570416a7b565224114014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29a34837a9760645678a18357589a405876b456a5612192012430, (packedPaletteRows 19 0x162026805528039105c8082281110248425c04ad900ac08b58022a0114406920348402412d1212884)) [(0x2b3a460b79a8984548591a36375860574a8846a55612172012430, (packedPaletteRows 19 0x5f000b100f4809a205d022e8055220388434410e0901044080a4b201d8116b0095402a41251212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xb9a1529734805ab726508a72b848079a3b48784513123013920, color 0x705583193766529746498963748a047348167a0122102483150, exclude, exclude, exclude, color 0x689b07932b795484513565a26708b9677385b45210123613920, exclude, exclude, exclude, exclude, color 0x2784a8965430a6395903a17968057498a489656312172012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19248a3634b98a267a280751653b9b928298b5165604531014230, (packedPaletteRows 19 0xf001a8115300791024809e2415108a8825440a21811048b80a5b20215014a20b5011a482d210e890)) [(0x97ba7639b48346593a4b05268192b27681256a375604115012340, (packedPaletteRows 21 0x138209c08460227004f4807a203d022a500d108b8485c21120910c80260142c01d500ea202501424821204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x273504b68b44672b726937883ba83b1b3758656102416013420, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17895b48362baa937674b3a4984a7024ab67856023116014230, exclude, exclude, exclude, exclude, color 0x7b83295a69736a565a3413894a7b5647a9b4602100221417530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92387163528907267a696815465308759a495732b510442148360, (packedPaletteRows 21 0xb480aa01448086240310418811c212a084f030a8091b202d8056b00b54052882d4054920b4825a40ad1216884)) [(0x7b8a9163832509262569627846530715994578315b10442147360, (packedPaletteRows 21 0xfc00ad005d202e8817408ba0154c0225015220a9010c4822181108436405300a55014920a4825240a91214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x039864715b9589393b647b687a380528435766b110224724310, exclude, exclude, exclude, color 0x84b9375792b08b5627810357a40697359147856216128013420, exclude, color 0x23057b17514a393b419a74656a39708673945a4012562962310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x359851b62847840996744068b47950567a2697156712332032140, (packedPaletteRows 22 0xf01078025a405d022a804330089010c482a204f0c0b8245410a60615012a620530229600aa2084a05248292116902)) [(0x248899b6a6414a05ba58508436b480567735ba966512332032140, (packedPaletteRows 21 0x58021a203d00aa500f20218a04c482621131047881542406085703076203b0221804eb0075103a501d240e908))] [exclude, exclude, exclude, exclude, color 0x6782a0b43a1493b9548839ab759606575a78b39124103657140, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x743930a97ba219857284bba9870b5784a71b956115234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a530b6958614b8389b4479261a687b0523485760a10224725310, (packedPaletteRows 21 0x179007c045520068813408aa011cc0165007220b8845c40a6090d04488185b10158106c02b5103250192406902)) [(0x0139a371a4565798598a47825617689052487536b810224624310, (packedPaletteRows 19 0x6802a900730099011c480e208d0c078425b102d8116c02b5805a88294056940b4903a422d2088902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x793194b3a505bb5a34752b790b973528435768aa10224724310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a31438ab5947985b4793a629759a07b527485ab5611223023410, (packedPaletteRows 15 0x6042a900d408191034420e204d04848223c0c2d8106c0255103a80a12110904)) [(0x4b5396058370687a1497a512735a39470289a7435611226023410, (packedPaletteRows 22 0x138009a008a405d102e8117402894034482a208d102884844212a089303056015ac0254410a02a4905a422d2096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x37695986544b81487351296740785624873695a011223023410, color 0x013538bb7a940a4168a3772a152974a072a8b56415823023410, exclude, exclude, color 0x467a398304aa584806132a75790583283567a56115226023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04932a9741a952036ab7185283a5b27b940b74a95613571021430, (packedPaletteRows 12 0x8a045d008e440d1208884544122090d030b8095b20258116a20)) [(0x049b2a9741a952033a68185283a562769a0675895613571021430, (packedPaletteRows 14 0x2f40094408a042500ae601728039105c80a6090d012b6405b10258108a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a22a69418783b53719a863752780b928b4a756413451021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a23764a95402698a3895a27584785618943a56112379031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x106754a92b383975a7b934a6b9a6454672a7651b6b02102412530, (packedPaletteRows 24 0x1d0046100702038088a203ca0222809120b8842440a2181309098424412220891042381833200d8810c08860142a0154410a02)) [(0x2b98395187607835359aa63b4b36a546761a4b987a01221021530, (packedPaletteRows 16 0x2c041600ae90174404a043500a260112204884542412091501496402310258108a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x40a95773253b94897b821b586597645724ba8a5103102812430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2157336568a08273ab94b74846564879a9a78b468010312426310, (packedPaletteRows 18 0xb04058102c010d2026804b280791054480e204b090584204112e029301296402b00a54406a02)) [(0x4a73ab653678023a9824158678629817a6258a1b0610345125340, (packedPaletteRows 16 0x4e0026202a811730099101c80ae2813120b8820c0c0a0296c80b6203b00ad5014a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53a77b2a16468168a90474653807ab62754ba8b012512452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23514a85687b01544609358a6979861a77ba53686714223023140, (packedPaletteRows 17 0x7c002c041600ae880f402a9800c80ae280f102b8602c21220913044080a2b022d8056a02)) [(0x017b58734a6284657aa972638574ab80692634a55613512023410, (packedPaletteRows 18 0x2f40018101a40151006811340289805ca02e441320288811c21260856c80b6205b02098048a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x286519bb3591b6376574896ba37057486a9786514802132012530, (packedPaletteRows 18 0xb10058028a045480a62113104a8813c242e1083048a82104052a0246c80a6044b00a9500ea20)) [(0x2871634b3956a754964987713b9057486ab479519802132012530, (packedPaletteRows 21 0x58802c015d201a88114088a015ca02a4047120a88134302e121708468243410820295012b60132a029440ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x485a0431792956969a3974a150746872356a4a8131203624510, exclude, color 0x70341529846487632796a792508476968573aa9215103635820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a4b60a25b913948798b92a53689a075468428565a13102612430, (packedPaletteRows 8 0xaa013c881a240304878184c0526024ac80)) [(0x3726b04186926a13893a94b75ab98076458498baa513102824130, (packedPaletteRows 14 0x2f20078087a403d10168109402b98034882e240b108b8821410a60296c08))] [exclude, color 0x5782676b5930897b410284ab81085467a6b75b4213142015630, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a473689463858a453b761789a95047a5642962212103519480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x253a8066a8734921ba7b261974807546848627539611203437a10, (packedPaletteRows 9 0xbc002c042d20168111300a9014448120254c80)) [(0x7a59805628a13629b4347a284a70674585a389424911203738b10, (packedPaletteRows 13 0xf802aa2034a02e24030c068480c120e060b01256405b10158116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x86594a32a803879a541762a486706458943a5b5170321914320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56a0976352813a867bb26a43756a01b7514852b37910442345160, (packedPaletteRows 14 0x2f02054409980448826281112098844c412620450c03842440c298114c02)) [(0x5b2a2488608137369769354375610659897861527a10442592130, (packedPaletteRows 9 0x17c00ba405d102e8113402a9801c882a4046c08))] [exclude, exclude, color 0x745987370542596b658a9b3610a6896398b7a8b210332621750, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x342826a5ba0873b73991267ba6105846716ba5485843152012430, (packedPaletteRows 20 0x9c081e021a900f40869404488064055140b89004410a2053090a8225c0c02029301296404b10258104c02)) [(0x2b016576884a713a694932a634b05846778451269b35102725130, (packedPaletteRows 9 0x5c00ba4045102e805510808824412120610c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3ba22645837108a9795364a19a587057468469278710231914230 (packedPaletteRows 9 0x7808ba405d102e8115220a9012c3016120d030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x54ab1467a6930928834b625aba506547829a58439710213836410 (packedPaletteRows 9 0xb8207a401d101e500520218903c242e090d012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x45a2907716b25ab9421a263728605647863a81478684331031520 (packedPaletteRows 15 0x5e0813010b4805a014cc02a440d20298a05c48262113104988104112e0601014) [reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x780832469a59634375145626a985917089a61873b0102235a1740 (packedPaletteRows 5 0xf900694034212a0893012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x528a76934a205926986423854985a60a98465347a710113413620,
    color 0x6438427897475a03a369275891856a6891a258465603112012430,
    color 0x085387a345976231a57929846454a0795927864a6011302428310,
    color 0x7469417963a50a38a73951289540564788214a961a30221526730,
    color 0x53a96283a6220794647485468150871a9951738a8710213453260,
    color 0x3a264839248795a3757468591a88173a017896356502614014320,
    color 0x80530a8764627378196954246519564a23259487a711307425310,
    color 0x05139a8373478587459a2361a395074684925a177624102812530,
    color 0x458093a7494a58a3760758621377842012985716561293a012430,
    color 0x9240728631495aa68301757a59387690a5914a786532461012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1296 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 1296] treecertify1060_1296 (by decide +kernel)

private def treecertify1060_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0791b6293584a8b932846075b437127460884ab25615135014230, (packedPaletteRows 22 0x2b08174087a0134c022404d12068843440aa1805084a8245411260612c8096045a880d2414908a482522121090e844)) [(0x23448702a9761a293758a456b783505a48965a875619231014230, (packedPaletteRows 27 0x5e020e90174086a014c8812404f110b8843c411a2051090b82404111a0851030080a5b20118116b00854042882d2416904b4605a21290916844))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0329654a61859372a9075748394789068469256217135014230, exclude, exclude, exclude, color 0x03348ba259b9a672159ab18a4ba904156b97356412886014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1722905a9345b826a784a7833716589a7a4862955603514014230, (packedPaletteRows 24 0xbc200e0807004f4807a0114881222170c098485c122e089504268185b202d8116c02b5801aa0254416a02b4905a42112050848)) [(0x37ab7642485905781399853aab98617a82918a475603415012430, (packedPaletteRows 21 0x78082c013d020a804d30049405c882e404d120688834411a205504828091320098104b0075105a422d090a842))] [exclude, exclude, color 0x653143987954a29197568b81672785852746307100423623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x672413498a72b3ba38816b753ba856a79814205100452621430, exclude, exclude, exclude, exclude, color 0x32786974b9170592540856b456a038581362765113642021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x378904b2b87a14521739698327783946b398765106426013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x264097b836b41874659365b3816874190a5973485010225123460, (packedPaletteRows 27 0x16020b0055402394054809e240f11078845440a61207084b8240c10aa0254c80a6042b00a56012a80a48452412d20508c0a442521229088a842)) [(0x53908b34945787146574682687aa0165912658436a10223123570, (packedPaletteRows 24 0xbc801d201e821730099405c482e2217108a8825c40a61815084882254052d9012c0896015aa02d40568c0444232122d0896842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a147622387875854069a246183409497653865329615014320, exclude, exclude, exclude, color 0x597204318a527b4659583ba530b784a3b8742ba811201423750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x362a77952483069582105876b87354a05798946a5614126013420, (packedPaletteRows 24 0x3e001e042f0107804ba0454c02a501322078905c421e2057048b6405b04098112b00b5403a882d2416910948452412d1214884)) [(0x392a48a9798625b8561035a9675b80574a8478365614173013420, (packedPaletteRows 21 0x7880bc103502268055220a90104410a180504808225c0c099004c1026045aa0114414920048852422d1212884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x3b4810299854a7a4528a479a6579067592a8b57151332032140, color 0x42798034a6357b91604b27195ba67b093b79565121362024310, exclude, exclude, exclude, exclude, color 0x3981406895772b728a365627950574694695756214183013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32147988b970627b65039a8725403578983b756614126013420, color 0x092678158a7347663ab4591ba4470ab8573418b125205421760, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a72b4647b893693a01739ba839127681b4987656021a4014230, (packedPaletteRows 21 0x1730079100c80822217108b88224240a108ac8056082b0215804ab002540128809404a92044882a4215204a890)) [(0x38718b47723aa66b380a439791ba829b649a267156021b4014230, (packedPaletteRows 23 0x1e022290114109a0445009a4401110b8813c2126090ac8056082b0215804ab0055402a8815404a92054882a4215204a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5684b39a3469a1880a17572156a756273845b06140223523410, exclude, exclude, exclude, exclude, color 0x5a627a97354499a01238798756861934987a660120453123450, exclude, exclude, color 0x2a4506735876a84b18a477895a9b65576a84949101224025610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46578209b7230583a7a9784514a3a496091a45765623115014320, (packedPaletteRows 23 0x5e201a900d4089a0114c02e500512028885c302a121708498214b042d8056b0085405a88214056920b4885a412d204e884)) [(0x960362a5572846a37482593b78b056487147982ab813102415630, (packedPaletteRows 20 0x9e004e202704138046a01548806404512078840441220603012b6405b00a96016a8065103280a92096884))] [exclude, color 0x014734816b987a5899876b96390862276a59456123754024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x291a498364107873b7083b9ba4480916a765465136227024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa815609b3a894263724984653b850a54ba38189012162415360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x917b2ab984a26553743081794567805767a382956810243531240, (packedPaletteRows 17 0x13c004c040d02068057280b9105c80aa2415110a88454410a1814c0244905a442d2116902)) [(0x68710428b473585467a9b12328a9b067573125a69b10243531740, (packedPaletteRows 19 0x37001b08158106c044504228057280a88824422a1205048a8180405258214c08360152c0294414920))] [exclude, exclude, exclude, exclude, color 0xa37460975b1388b6758b24ab5286057626a5396124103832140, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x843a2a539609895137054a62789a68594a92856117234024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3178a83b56264734081797b58a0675a241b86b5210234641230, exclude, exclude, exclude, color 0x0413498468a756a327064a785486baba5723856211352032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06513a8434579892874765b485a2a0658872693a5611327024310, (packedPaletteRows 19 0x6102f010d408a9800c882a241710878605c1226060901448092b008d6016a20b5015a482d2096902)) [(0x04517384983a9582a77605b47a82ab708632857a5611325024310, (packedPaletteRows 17 0x178084a4025042e810940299400c881a404d102a8604c212e090d042b6015a882d4056904))] [exclude, exclude, color 0xa693b572b4076b3a875099a814b93a4539a1b80214225135470, exclude, exclude, exclude, exclude, exclude, color 0x8a34038b4960712767b952784b5890978543a56511326024310, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x085b78274929a136997b564378a608329865456411235034210, exclude, color 0x2637b534ba576196b47a65793067859475a36ba011224024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a470135b74489b7583ba1251670a48563259a679710223623410, (packedPaletteRows 17 0xd820ba40550206601122088902c242e108904258180405218216c0846015a88252410910)) [(0x6841073953449a8b395a81251670b4956a29586bb810223623410, (packedPaletteRows 19 0x3e401b0411408aa010cc02a404f12078883c411e2049042080a1c049d8208c0275103a80952106902))] [exclude, color 0x238509164b4867b1b5739b91570756a7b436875410223623410, exclude, exclude, exclude, exclude, exclude, color 0x14589b956a79630ba7479354067485586a49224320112715630, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3084598536b7a16261a7b456670a35a26357490112402745310, exclude, exclude, exclude, exclude, color 0x13262797a7b2a5043299a6b205648748b7596b4830113516820, exclude, exclude, exclude, color 0x648013953a4794a7891251670a47569285763b8a10223623410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b91a46846b271a38568409b3257b758a029728a5613154024130, (packedPaletteRows 14 0x2f8011480ba014c80aa240f0849821340c1a028d012860813022d5006a20)) [(0x072a468954b2a183153890a2b78a91978044598b5613a52024130, (packedPaletteRows 16 0xbc043d201e82174087a0134c02a404d120688834421a2087090b8241410ad5006a20)), (0x0687a46a413279b3153240ba89576158607972b65613254024130, (packedPaletteRows 15 0x5e082a901340279403c88264057120a86054210a090304498094320218212c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab79806439210572a3645879316788a6029a54715652134014230, (packedPaletteRows 19 0x5f002b0815810ac0425202e8207408ba014cc01e440d0908842340c1a0246c80460842a0214410a02)) [(0x1ba49a532460756324546b199b3642987759b16a8602531071230, (packedPaletteRows 15 0xf002e900f402a9802480aa241310898244320218210c08860142a0214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2066a43b19742a9b53854b547954674192ab697103201561230, exclude, exclude, exclude, color 0x5b4765359264a38217346783948739369275809101206827510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x60837588935931b59a2456a8465a0968112763497a12402146350, (packedPaletteRows 13 0x1782039105c480a1213048a822140c259016c1086013aa01d4416a02)) [(0x015329774ab2a8b3a5487b5968b89a360a7b84925613214024310, (packedPaletteRows 15 0x6102f04034804a08350226600720288823c301e1085048a8092320158056a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7abb54983719534ab182749b50847682517a92a032132018530, exclude, exclude, exclude, color 0x609a5435926245a7183498234067a2a57394638171309627510, exclude, color 0x75465232a821983a9049a71a37607485954a89a180231715230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b4a97563b807b963149871869058467a475b166725132012530, (packedPaletteRows 18 0x2308078082a40150092600922008824c40a21811042b81804052a024cc80860442a0254410a02)) [(0x849a7245263307b46962981a379056487917586b7635112012530, (packedPaletteRows 20 0x8e0046802310178208c042504128109402a98054a02a4413202b89004410a2041014b64053022d500ea20))] [exclude, exclude, exclude, color 0x564a782783149a3b439518b52708546797b58b2103221018430, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5b9a287381614b98237a467a5686047a847813290610253423150 (packedPaletteRows 15 0x5f00171007480ba085d022e8055280991054809e090304496401b04258116a02) [exclude, color 0x34b02486965677095b4a428bb96a8115869a258210335132640, color 0x7b89533426689451079562b674064758ab67495120321481320, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x70a552379484638b91513987b03917894372aab215204143250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x586740818a3a25394723496aba95407648562a989413102526130, (packedPaletteRows 13 0xb820bc0445021e501710848810c302e091504428185b202d820cc08)) [(0x5a4610a976342128b573298a39845067485b98648a13102529130, (packedPaletteRows 16 0x5c4055201e8215408aa0134c026500d220b8814c212e084f03078093b202d8216c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x179204a9567ab8b840863937156689a078a467955633514014230, (packedPaletteRows 12 0x1c020e008a600528029015c48121215048b8181320258104c02)) [(0x76b904329581a33b4385a7853a9a09b56b1a586956221b4014230, (packedPaletteRows 18 0x1f800f9007c403e101f010f8047c01352012820d408088824240a108304848094b20218216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x42a2185ab737979038a1b8b94a607485935b498150321431720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b45a7936867197893a1462a83b784530427a6986b10226324710 (packedPaletteRows 14 0x2e9013410ba012cc0164409202a8905441221813090980a2b0411810ac02) [exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x70986a376455a6913574284b02368b4b67528a5211405327610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x34ab8582920667a9a970321486905748691653787625113013520 (packedPaletteRows 16 0x3e00250412805728069105c80a22415110a84814122a0295012a6404b04298114c02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa495215b4b9754103a67974560847539ba724b812021373a210, exclude, color 0x27505473a3476864a359a84640768168a2347a9115203681250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x25691373698745a75940851b98342056487b28698a10231421630 (packedPaletteRows 11 0x160416810d220b90154482e204f0c078243c10920609012) [exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x28569b1367749473801859ab73065487b64a9a8310221921630, color 0x2954068a7121983048a67834766a8405a428156375231014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47869351567593a291302786b4a0764852a938b46810312427910, (packedPaletteRows 10 0x1308098207a0144882a241710898822c120a0855030)) [(0x3b799781873249625150ab698a6056487a69b5324a10312627310, (packedPaletteRows 8 0x3c805d2016820f20298844c41161215042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x7b630483592807217649a59a62b1974a6ab143975625315014320 (packedPaletteRows 13 0x118407c045d202a804d2806901044402209510238604412220891042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5a74409369b726b518b7496728a036582b28316a8a13401521370 (packedPaletteRows 12 0x5c202e0417010b8026a04148812210910298604c12260893042) [reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x8067082452859a249572961a96a433a964865374a311701478520,
    color 0x87264395a64948795638a074a1485726512385766502113013240,
    color 0x0235807238967a4965945217645a695485a783967811302462310,
    color 0x95027a5a3794626743425938a4950647829178a68410231615730,
    color 0x6097083a6484576432a6152937a549387837a5247a11201523860,
    color 0x46205399286738748792516a782057486741869aa910231516430,
    color 0x854768345327a481207a36531760a5648962a4857910312625410,
    color 0x168a932852166347084579753a85084769756241a940231715230,
    color 0x1943964a8379a8650a58277186a90a786854a7695622314014320,
    color 0x8a20794530377265694a81a824945968737a98155616321014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_1344 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 1344] treecertify1060_1344 (by decide +kernel)

private def treecertify1060_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0748b2984a3263b04651a4568bba1759b701935a5612372012340, (packedPaletteRows 19 0x3f002340154807a0154a022441120238a05424261089030980a4340118112b00b5402a8825240e908)) [(0x3a7b26924743a1675987b048658593a4597259a85601136014230, (packedPaletteRows 18 0x2b8017a003c105504228117280b901344802220d10218241410a60616c80760412a0094416920)), (0x0748523549b233b9468ab41a75b7a65a06b16b7a5612362012340, (packedPaletteRows 14 0x2710134807a2044c022500320298484c210e084903046042aa0254410920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4377a026595ba9851ba947693b711845649a556201236014230, exclude, color 0x31a24529729b9b6ab9a3047656b3a558a56b256401631014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4267058954916213a804765a89472a787829a56351631014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x809543089b31717a525b19572846567294ba48b37a21301249350, (packedPaletteRows 16 0x8c4036012e9015402398054809a20970c0684234111a028cb0035402288192400904)) [(0x7859aa401137623654853b698a3a8065487598746012102427530, (packedPaletteRows 20 0x7d0015102e8213280991054502e2215104a8810c24120617014b6805b202d6006a80b5105a482d2092884)), (0xb681503242936a4873479976a58a770a498498565612132012430, (packedPaletteRows 15 0x5f002f4017900bc405e081f008d4081901045002221504286402aa01d4414904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3241590325b607684ba7448a79a675187907a8626821134015230, (packedPaletteRows 18 0x2720078203c044d40169013300b9105c48262113102584854122e0612c08b58052882d2816908)) [(0xb271548b2396098749a768495b765a150a7a68526421134015230, (packedPaletteRows 17 0x17a000c205e020e9015402991054809224091028848440c220286d00360452880d2406908)), (0x0341548a286969b05268398645b39517980a56b25721134014230, (packedPaletteRows 14 0x2f0107480a9013c4112204d04868225410a6060f014a6805b10294410908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87425403156982369b097459365aa6786278557121134094230, exclude, exclude, exclude, color 0x6539740247a18279854946a79814065729586a0321103653240, exclude, color 0x0941583645998736b5a60b98379167b87284657221134014230, exclude, exclude, color 0x034567b2a492172863a80b4937ab8907b678a76121134045230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0966825a182aa5674535396ab3879470938149b83912142042150, (packedPaletteRows 14 0x2f011740869103480961215048a82254109e0614d00660442c021440a908)) [(0x04658653798a35b84ba710b92374aa79508ba9161912241027540, (packedPaletteRows 19 0x560112901740269802c8816404d120688834421a208f09028241c110e0855014660442c02d440a920)), (0x3b0a42847896136659a429b757839065478968b57921102518630, (packedPaletteRows 16 0xbe001e800f0417440ba0454a02a40451200882144086090903006803b02114414920))] [color 0x8092a1233a5465734994875a5748527a651a3b7012109862140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x036a725148547384375a8b66359880a3792a6b9921291061250, exclude, exclude, exclude, exclude, exclude, exclude, color 0x743b60918a32298b98a6464b7a05648716a8ba8312102726130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06b725a1425930349849783465789b4317436a9512182072150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93847b967529127586382047658463aa46825b495601135014230, (packedPaletteRows 17 0x138209c045d400e9005202b8a05c482e221110878420c122a0294c80b6205b0229500ea20)) [(0x73528496932a1275869b8047658463aab68b87295601135014230, (packedPaletteRows 18 0x1f100f8207c045d0092601328029102440a6121308418245c10aa028ac80b6205b02295012a20)), (0x295783a64a391725863a804765b469aa768874b95601135014230, (packedPaletteRows 17 0x13c002d0016200b04178089a085d0222804f2203884242106091501456405b10255016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x9045338aba38a6129896654629b842378a49575201501214360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x708a66939368351a41957b75264562a0589529878021301412360, (packedPaletteRows 17 0xfa007c403e012e8215280a9105480ae22130c0b8481c10ae0617014b6405b102d5016a20)) [(0x24b188657584a490b379402765b7160b978957285631132012430, (packedPaletteRows 15 0x16202b08154404a015450222413102a86054121a0895042a6404b10295010a20)), (0x7089669313683927424a5b7a96456a047815178a8a12302421360, (packedPaletteRows 16 0x7c1005402e820328099102c80ae2217090a8421c10ae0617014b6405b10155016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4231569874230a76793597a566918952a563956021147012340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01a33349a974a8a8972807467b79820a8279356421661012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03648b8a935b6510856a741b74b522736a01a7648912431027650, (packedPaletteRows 15 0x4d200e810740249402c882e280f108b8825c40a6181309098422c0c2d8116a80)) [(0x09627345a38465107568a794b43a27865a047ab91912231028630, (packedPaletteRows 12 0xac405e0226a013408888834302e090904258183320158816a80)), (0x0b5a823653693694173810799425a6792034a7b81912851082650, (packedPaletteRows 15 0x5f002b4017480ba205d042e8109402298054a02a440920238241c10918116a80))] [exclude, exclude, exclude, exclude, color 0x2357a6a983161680b45b346ab64998a49415a54018223023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x768a434783261792589590b449365065487b59849a21132016830, (packedPaletteRows 19 0x3e201f040f8080c0235041a8055300a94054882a4047120b8812c24060901044b821140c2d810aa20)) [(0x294634a8397a81217b57b36ab83950574b8a84b75601291014230, (packedPaletteRows 14 0xb40178089a0134c01a440d202488824420e1815042080a2302295006a20)), (0x218544736398957756a069a48726ab6854734756a901321018320, (packedPaletteRows 15 0x16200b04178041a2024422e209708498244c110e0841014b6405b02115016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x943a825964237b6a5b7073861784938b725297685651146013240, (packedPaletteRows 13 0x138809c0244c02a500520288900444060917030080a53202d8806c08)) [(0x04686574538b179047a9a82434296a82957b59322921331018540, (packedPaletteRows 18 0x30083440ba0134c0165011202689034441a208d102a84254112e0853030b68033202d8816c08)), (0x07493a65a23b28b94674189bb9a478b061a192ba5613263013240, (packedPaletteRows 12 0x7e0006101e900f4107a0154a00a281108448182b2015880ac08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x479583016376542b26654a75b8b0a8373867101182104247350, color 0x05a7481943b2b0a582a9b9b43a39b57029a7565113842023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x029257868ab79402baab6781b88734501574656343116013420, exclude, exclude, exclude, color 0x07b51735a16b4947523ba943ba2806393a692a9621175025670, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a648526351749a648797a835391828063478a36b921157042650, (packedPaletteRows 12 0xae0006100e901540849010c30261213030280a5b402d8806c08)) [(0x2398482aa71045b64979b083b583907b58a75b9a5631172012430, (packedPaletteRows 14 0x2f01154803a2024c01a4411202689024411220530901824340c260294c08)), (0x07652513143790684676345a4389598a740a5462b921281081730, (packedPaletteRows 12 0x7a012c882a404511028841c30261095042680a5b4029880cc08))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x0961857a457308b4733427863b9281a0785b429521264061530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03645181889a74636409aa379497a6088a967b9221231071230, exclude, exclude, exclude, exclude, exclude, color 0x07185a4ab7650463a765bb42313827a0237b859421135012760, exclude, exclude, color 0x08a60957502363545934784759379a402478a49121281371250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa38762237a15908b298047658753a409528962575641136014230, (packedPaletteRows 12 0xae0056082b008f22068a03448121083048b8185b20258816c08)) [(0x82ab05324719b766793792baa36954069a597ab45641132012430, (packedPaletteRows 18 0x2380118808c2046082301118043a4015009a44011400888544206090d030780a53202d8806c08)), (0xa2b16a925b8530ab3a8047654862170b4683895b5641125014320, (packedPaletteRows 15 0x4e202b010f8049a401c809a240710288604c241e108f044b8183b201d880ec08))] [exclude, exclude, exclude, exclude, exclude, color 0x80725331474685b65a497a1a38b27519085646a102234127530, exclude, exclude, exclude, exclude, exclude, exclude, color 0x043a675a1287963785850369417398076978556121245041230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09723257380648b582b7319b85659b40a486b56341192012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7086308793652a14818a6659a245654a798a7923b921301417360, (packedPaletteRows 7 0x2e01269015402398044808a1805044)) [(0x30a610849b67b817367895468245624a597872357921301524360, (packedPaletteRows 13 0x7a009a405d10265015220a9015c50062413090b82414112e084b030)), (0x4912a03538640986563747a8b52718ab940b489a5651136012430, (packedPaletteRows 10 0x1e8217402a9805c80aa240510878485c109a060f014))] [exclude, exclude, exclude, exclude, exclude, color 0x0a897481a932173837a9946b865960574b7a6b8132204624130, exclude, exclude, color 0x4087084356a7123b2b37a7685b5a6a975156458132402126430, color 0x39585727453801321698284974657695a6497690213610143b0, exclude, color 0x3285453a7b9903b418b7835ba579851a4719a56012472012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03938654a945732a598a496456a60825b926858121301621340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b634872a43913595ab349b687a592906a5765ab5621174014230, (packedPaletteRows 8 0xac4045021a6009102a8481421060907030)) [(0x09822873a4571a9759bb403a37b48495b0768a925631251014230, (packedPaletteRows 11 0x56202a90134109a043500a2501122069013440aa108d042)), (0x01433842249b6b395a77b0a2a7598895704b89a75621351014320, (packedPaletteRows 13 0x158087a08550212404d1403881343022108d04868223410a60611014))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x062487a324710897327839a85a679a20a285656431551014230, color 0xa085983531a9b74875274894657b09453597ab7121302421380, color 0x1345762982628aa984a5682751b0a46868a9556043193013420, color 0x0921a064387859457385665742587b1435894a7162203423160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0254a7863839a36243059397511782066497556921574014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06471508a536478b3a47ba682473b986b53586ba8912201321570, (packedPaletteRows 18 0x2f04018046a042d0092501722049010c4426208310238603c2426108504898221c109e0613014)) [(0x092735866946ba573591304684ab2584309b5419a912281021560, (packedPaletteRows 9 0x94409a041cc02e404714078901c420e204f030))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18073a63928456b9789159584a56047846b1964072231521730, exclude, color 0x05857a646137b4187b2861384a37048a273a589621502412560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x87a5294782106b9326804765b4968690b2892b475631137014230, (packedPaletteRows 9 0x11a00bc045d022a6009280a9105480921083048)) [(0x26783949b20312615689807b87569b07584a94575641251014230, (packedPaletteRows 15 0x5e011a820d40239803c882a404712038881c422e2095102b8225410a60613014))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b543854681243289675449675071896783969a102302127340, color 0x057143768270a45882a57963583879602891565193142023140, exclude, exclude, exclude, exclude, exclude, color 0x29736397a0a2178343086a86730594676842756841291014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0132667b4985a283740858469148730697a4656351125014320, color 0x072847618729a586960b73489b69580429b7656431231014230, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x0328748955372a913614a780a6764a8a6809a6276521541012340,
    color 0x071296a4397853890457835aa35278472594a8915612661012430,
    color 0x034256a0381973795a9854873178a12578a695649612204124530,
    color 0x3a76a4058243952989813047658916a2a78785265611634014230,
    color 0x078342546a328930762739a765a988794a0459a85611125014320,
    color 0x49218308976a0a758637284a95a957156907a5425621134014230,
    color 0x05476390858a93174175265482965a84627673a84a21301216350,
    color 0x09246315a4378407a988a79129167a74890578966513623023410,
    color 0x7604959784532a739a386538a1318469807144650612205124730,
    color 0x0926a53239a4175822397a7085748a987098479a5641135014230,
    color 0x092783768943371051a5848569456654790a64985621321014320,
    color 0x37448a2729851063762955a8a79480584978a3655691321014320,
    color 0x9a58a03537814617546068455279a614a07247687813223023150,
    color 0xa1238975239448685964587a9762a704856647a35601321017320,
    color 0x653a3816197502476958aa9087478597094856458421231021630,
    color 0x395a68252934176082a04765a4839409a288724a5671136014230,
    color 0x09842a657a19308627384765a52477384a047a965631126014320,
    color 0x01428337898a95263a7970a5a569179a5642a5675641238014230,
    color 0x78194096932a0a68554738a276a247126a8308576531145012340,
    share 0x3a98046a4b531085762737486579b85ba30a35765621124014320 (packedPaletteRows 2 0x274017880),
    color 0x037824a397243a9685917038a6851819507459876512452012430,
    color 0x0427483a6284a2593677a09535698895704a58675611231014230,
    color 0x84254350271092669a870a545a674076459a76989631231817230,
    color 0x3462a489a390136178548026786920584a9a97685621351014320,
    color 0x799465a2372812605a863458a78a4977486287495601135014230,
    color 0x26950973879430825a46554a68546638a404386a7812112019350,
    color 0x0667308253a8a51425989573745a948763a97a682912201317650,
    color 0xa064723a85239574756249a31874a560487957860931102812530,
    color 0x47690615532038958a3a89478592773a860367459a12214074310,
    color 0x8a9648587320931a375730a9346a5056478451966912142028130,
    color 0x43972824870863a7945a503835761804956695a45612192012430,
    color 0x830a25295a10736951879486a2178689350387695641a24014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2066 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2066] treecertify1060_2066 (by decide +kernel)

private def treecertify1060_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x985b2649aab350476389b1b2867a2354598264895610136012430, (packedPaletteRows 15 0x1e081f01154807a045c808228150c0a84824210d9014c0825403a88112406908)) [(0xb259732a4a43b048678ab1967583b7545276759b5610136012430, (packedPaletteRows 17 0x13a00ac4015040a810540299404c88022807120a86054242a1094d00564012c0214404908)), (0xab32b645889240476379a189b5789354278975b65610136012430, (packedPaletteRows 14 0x2b8005a00ac4056021aa017440ba04148082280d120568013201d4408920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x367ab24b595238406297a9b7a9654387b34a556110521013420, color 0x27435402b673865b182691857a9837928597656013b41013240, color 0x1833564a27b2a506b94794356a9b2537a679b56420116013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3176908a44a387869a57392568297b27484529a1561063a012430, (packedPaletteRows 17 0x9480690104502e2097084b8223c10a60616d00b6402300ad6016a8055101280ad2416902)) [(0x31a750254483a68ab9783a9b61279b85984b96575610436012430, (packedPaletteRows 17 0x138206a20150206804f3007940045012181503088091340298044b0055104a809d2404902)), (0x31265074a4b32786ab8739b861259a2848a715b2561063b012430, (packedPaletteRows 17 0x98809a0824a01a4041140b8903c3026120f04498184c0491a012c8096012aa0114408a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x026938348751485379263906ba1957904756265121476021430, exclude, color 0x9316a3477b93b70aa5b92684758a69478263956120214024310, color 0x2a0b379879258463954161868a1067487639206514302142350, exclude, exclude, exclude, color 0x16b3092b3846a385564952b9878ab9745936856220114014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x238586349b9b475b4314752465a183675392b70016702126340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a841b394b5248b72439075692a79580a35179b56121a3023140, (packedPaletteRows 14 0x23400d408891044809a2107090984234120a0850c0856015ac01d4416908)) [(0x073841b894a7247b9563958467549a058986b3575612163023140, (packedPaletteRows 18 0xa880330089105441062047090282454110a0857030b6802b0229600aa20a5015248292114902)), (0x0738b14864a929ab8293605a69478a56097213685612143023140, (packedPaletteRows 15 0x3d201e880f41089405c480e1205048b8184c0495810ac02b5802a88154048920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x32b748394a508a971669562175a5b689564b356110423023410, exclude, color 0x48719395a584564736179921877695283746565010223023410, exclude, exclude, exclude, exclude, color 0x340b2689a36490814356a8b95a4865478ab54ba120231516230, exclude, exclude, exclude, exclude, color 0x3275b948a9401487b189627315a4b8897456a56610526023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x417736a8983a09b473a4b89316a2673b946246a75610221021430, (packedPaletteRows 12 0x8a084ca01e4401140b842440c22024ac8056202b0215500aa20)) [(0x41368b4579830768535798a316a25639764274955610221021430, (packedPaletteRows 20 0x4c4026082b0117500b9803480822817120b88854422e208f090a824440c220252c80b6205b02255010a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x45b8703b93865a62a61521478316a8685b45678120234014530, color 0x2437509394717863389b8a4676928b7bab89556110624024130, exclude, exclude, exclude, color 0x3642b0a9a5792847a67936b95b4a859ba756256110146023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09739016738386758465a482b268395b92546b5121704241730, color 0x2564a797a650345b9734893169b716494a7655631022a021430, exclude, color 0x077334a8a34b57a2172b893658b390184a82756114662024130, color 0x4865a74910298597837296583567158626b4856310432021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43267b847a4109a63983a19754254a382831597a5610789021340, (packedPaletteRows 16 0xba805cc01a500d220690104502e2417110b8825c40ad9016c40260152a02d440aa02)) [(0x23567b4a83150468aab35187b64ab936578b16355610228021340, (packedPaletteRows 16 0xac1016009e805730008a04c412610930447821540c259012c4096013aa01d4412a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x7238158734966405489a673855a678956a471ba120123013420, exclude, color 0x4829706853b29a347349948b4737866b1358756110552021340, color 0x739b4a783896408a145137b2659b48425a97865110223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0895502675414398a967378b55861b4368b7176212403132450, color 0x4273a6438510b45785b7b4228a986267b238556110365021340, color 0x3a4809a14637396578845a2a56965872864a956210312024310, color 0x68a93084525a638a79471659540578512347870172301421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2751493667180b68a453ba46b6a4787b4a347b185a10223023160, (packedPaletteRows 18 0xb01058029a803d0426601520208a04c4426211310498811c2415900ac4056042b00a15012a02)) [(0xa76145b66348079854535796b2846897129173489810223023160, (packedPaletteRows 18 0x2b8015a00ac4056102b01158023a083d0206500114058842c4116205704848181b202d5012a02)), (0x286b93479a1610764450395664a5ba0b97391a545817223023160, (packedPaletteRows 15 0x5e800b01058028a8045202288114108a044500ae6009220b9010c112d8054a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x2489309789b606376b73629371b8a84b5742b56141552012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a693354652b083786b84a931a3945647219a865b920112015630, (packedPaletteRows 15 0x2608130055480aa203c881e2411090781814049d900ec0876012aa021440ea02)) [(0x4b63795aa58604379488a37613978564721784656820112015430, (packedPaletteRows 20 0xbe0056202ea017480ba205d042e810540299801c88262213104988154302a108501236042aa0254416a02)), (0x427933451a6708362a779a53a53b45647b6519248910162025130, (packedPaletteRows 18 0x134009820bc0115042a811740299404c882e4055048b8213c04a9900ec08760142a0214410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x342796a3947b8317280b763a8391ba8a16294562016a4014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1978432b6a3405497b43875a2629678a6933a5695620115012340, (packedPaletteRows 12 0xbc100e021a5001140488824422a088f030780943202d8816c08)) [(0x479a37488a2905ba3934b2654761a94b2761367b5620115012340, (packedPaletteRows 13 0x118808a403d020e601522008a01c4122181109088424c0c158810c08)), (0x418705b83a248963597a424a7861a94a28bb56a95620315012340, (packedPaletteRows 12 0x3c400d009e600728099100450220911042b8095b40258810c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x409308a564168357a579274389317a76a954687121204621530, exclude, exclude, exclude, color 0x263870aa8170548b463ab65598677541b7368461102235231a0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a7308263740764814875a6215a9a9258163256458316012340, color 0x31902a824b7839a9b5b96541754689a562ba856450312012340, exclude, color 0x8663775b49b208325121498497811965a8647b7510432026530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1954032867ab84792b62ba39796baa79638194575620413013420, (packedPaletteRows 13 0x38088a201d009250011408860342422091104436802b20158110c02)) [(0x137b738564a3052698aa4285295b7945848b7936562011a014320, (packedPaletteRows 14 0x701038026a4034a012404114078903c441e208d084a8093b20258116c02)), (0x31ab2459a736027b96389ab549b6178459b457a1561023a014230, (packedPaletteRows 13 0x78088a0814c00228051028848340c22024ad0086404310218110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x863424a672987405b39276831856a9489528a56150137012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2476035851ba829374096724659860398176556131542021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x26a08a96534970313b5418947845767a9845389110223524610, exclude, exclude, exclude, color 0x31885493710975a30592767b4270ab957463b56224661014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26ba17083506a94893a51367738b14673ba965849810225725a10, (packedPaletteRows 14 0xb01058023a4035022e404312048823c122e0851030b80923402d8806c08)) [(0x3289025686ba493598373856a19b54a761b7548a6540112012430, (packedPaletteRows 16 0x3c0415202e8805410aa041500a6404114078885c302210970447818531021810ec02)), (0xb094208535731646a13a37651549a9a75576a4298621206719230, (packedPaletteRows 13 0x17c00bc805e102f0417808bc01550412441509098423c1221a008c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3289b3824709a7357a9752a3a198b4a981b785496540112012430, (packedPaletteRows 13 0x7808ba801500964401140b8905c442e20910906640331019810cc02)) [(0x32a909726bb7438596783a5ba1756469a1b852976540112012430, (packedPaletteRows 14 0xf10078203c045d100a820f28008a04444121097048b822440c199010c02)), (0x729a063845143ba5a6885263b18954a9692a14876530192012430, (packedPaletteRows 11 0x3f001f100f8407c103e020a901740808a02c482d9016c02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x095623a3897405381587a697a186497896a7556141a35012430, exclude, exclude, exclude, exclude, color 0x428705a787a6a26469358934a88739396a82756110142023140, exclude, exclude, color 0x03597a7414398b8935780542b7b980281735956141225021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1347056a73a8b9546983b298476a798a3978673b5620112012340, (packedPaletteRows 11 0x26802f0803808ba202488022805110b86014242e0915044)) [(0x18b942a897b30573634a92975b684b176a8a25985630145012340, (packedPaletteRows 10 0x740114802a0835022e404114028484c212a0855012)), (0x4a670578938b389ba7b532647889465b95713a655620112012340, (packedPaletteRows 13 0x9a004c402610130407440aa0855021a500d22008a014440a1207044))] [reject 0, color 0x7269034a8234a485953958a1a97636579523756410a12012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24890a7573269834ba5436b259396b847149765a5610612012430, (packedPaletteRows 10 0x1f100580289404488224041140b8824c301e1213044)) [(0x1b7925a437824096584a301869a71904768719a55632538012430, (packedPaletteRows 12 0x1c1015402e9009440ba0835009e440d20228841440a61089042)), (0x0a98674b83ba74185b9631706532b4a7021975a85652831012430, (packedPaletteRows 14 0x2f040d500aa081500a66013280290134501a210d104688124211e0903030))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43a7873296473a459a6553882616706582a9756012415012430, color 0x037bab947932958a846208ba5b84b0924837a56113a12023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36b70b5249388679843a2967127457859258973b5640b16012340, (packedPaletteRows 12 0x3d000e022a82034086a015ca0022815110484844122a0615012)) [(0xa289705648359b6b7a204891627453978148ba765615621014320, (packedPaletteRows 14 0x2b1017820ac0415201e600928089103c440e208908498241c11260857030)), (0x1637028984a5b79756b4b629297569a35a84b3175630184014320, (packedPaletteRows 16 0x1d000e022b004d4802a0435008e441520208a024442e181108428245c112a0855012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b2350a6357b934678994165a95420b75152476a8a12301721390, (packedPaletteRows 7 0x26082e8217408ba01148826120f048)) [(0x6b5970a436259849ab5173588b59a06734328176a712401321450, (packedPaletteRows 14 0x1b080d8206c042600aea017440ba0845022e804f30078903c420a0913030)), (0xb89810a635a765446795786369b7204732a943817512501321a60, (packedPaletteRows 13 0x17a00bc805e101304178028a041500a65005202a860541112060b012))] [reject 0, exclude, color 0x04296b3598458b81baa106535726b95aa864b56128631012430, exclude, exclude, color 0x602480956987347384187595726ba645b7123b9312501321480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2947b86523016943467845a979a48a6b318b927656301b2012340, (packedPaletteRows 12 0x9a4045041e810320208a05c482e211510488485411220603012)) [(0x1739b485460853994754a978671a4a62723687a55620315012340, (packedPaletteRows 15 0xe08070051480b9801ca00a4041140b8905c442e2117104b88144211a0905012)), (0x4a3729b826015897586685791974a9b3782957315630142012340, (packedPaletteRows 12 0x4c4026082a900d410aa015ca00e440114028885c302e120d012))] [reject 0, exclude, color 0x02945882757a944a1778069386a5a4909472565131532012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7890465a2168385a12596a2589294a946125a56430136012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x1647a032582a4a794589a869397824978953876a5620116013420,
    color 0x02774523883968a744a19980a739165a476649a26511532012430,
    color 0x4187a206369425978a7943a87693751938231a695601246013240,
    color 0x231430678679a4853a913829475649a8778a52915a10462012360,
    share 0x532b194077b303985a95b143a78a527564b79a157820124a14930 (packedPaletteRows 17 0xdc006d0036401b040d8086c0135401a82074086a0134c01a440d202689034441a210d102),
    color 0x24a530961439a8237978497a867a578a931875626510542021340,
    color 0x3549a06978769a4814a713a927815a54642358766510223023410,
    color 0x03273469489156a8797a3a80358a1532750978466511426021430,
    color 0x17447936385903a86963a52478a2874a98a625796520115012340,
    color 0x24a7163a981309785a3545976845689a337265a16510642021340,
    color 0x128473767492901a63a98a81a532869a7896a4575602431012430,
    color 0x23a41347768a087914589546a9584569a9718a536510223023140,
    color 0x132695a32857689a758792639374156474a689518400142012530,
    color 0x43790627724aa158393652a968586498a97a83676510142012340,
    color 0x129804357246a38655747a3967a8992878a679255630114014230,
    color 0x2714a56835398044a97549688694a637198a71630710225325140,
    color 0x13a83279650697a94a625947578a4a835827953a6540112012340,
    color 0x93a7247038a6014928a935689772968654764a524510231816a30,
    color 0x4aa5039772639834a87963829a9a5658721748655610412012430,
    color 0x345a08977239a9746418328697a652a48862451a6510531012430,
    color 0x73a602585a299a3984329485146758967317568a6540112012340,
    color 0x50a774693526984692a371689a853807a41283750812401321460,
    color 0x19746228533078aa7950a9485a87480699328a176542351012340,
    color 0x0596806a28913721479544725862859596847356a413104376120,
    color 0x809a0296532145318375a765a9546a89726a73916914102472350,
    color 0x80350a78543976598642416568a52967a4267318a913204123750,
    color 0x12752489839a7a4a9173506897a6143796a435875601628013420,
    color 0xa7280963359521434955846a4358a8a736a917837012106426150,
    color 0x27943a834215a463a7979651a95874570681529a5602631012430,
    color 0x3408677329891a56734195a845726a98391853725620541012340,
    color 0x6a209479a204576457387546a1689963a1723a895632115012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2068 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2068] treecertify1060_2068 (by decide +kernel)

private def treecertify1060_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x06483352698ab2703ba81894495aba7b560739465612951014320, (packedPaletteRows 18 0x2b008d4801a0835021e404712038823c408a1805048a82254051e0254c80b54052421d208e884)) [(0x01463958278693a62b87a7042954747a509894365612351014320, (packedPaletteRows 17 0x34102a043ca01a441314098901c302a1211012b6805b202d8116b0035405a42292090884)), (0x034239528a87668027ba1974b9647876b904b7385612551014320, (packedPaletteRows 19 0x56202f01074803a200d0426601528049014c482e2113102a86054242a1097048a6041aa0152116884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa0b7587334a152a74658b9354bb70843238b460112102423750, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0573280b873a389b98a4735ba9575b7948546a9121201415230, exclude, exclude, exclude, exclude, color 0x8b154393475a82465a57b379ab2a9873b382979012104213850, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12b750a96834293273a5b649a718b63a849a3b675602714014320, (packedPaletteRows 17 0x118801c0145200a810f3008940044422181709068424c122e0288c8086012aa015404e908)) [(0x31b650264482398372757a8ba47b6ba648a4b7165601321014320, (packedPaletteRows 19 0x1e00a6880d22089014c500222130c098244c109e0292d0096403b02258052b0055402a8089210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x04267a3584133a052177846a856798705786a56113624024130, color 0x39019237a81528144656789546977a87a24937a061208463210, color 0x9817b4395896275348a068154636b9a321785b6102542021340, exclude, color 0x9276a83475835674505a93495889a3a31962846102412023750, exclude, exclude, exclude, exclude, exclude, color 0x9b42243985aba7623670486736ab65476ab45ba101231019230, exclude, color 0x078b243765249a0831689798b2493ba8b356456112556014320, exclude, exclude, color 0x4a95063b6a1b59529a937b95840716863b1a468221403143250, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x024879376485a6987b94a1037a215a90739815465612653013420, (packedPaletteRows 20 0x2a4015100e804928089105c48262213108686024212a0246d00b6405b00ad6014a80750152412d2050884)) [(0x07423b52a48691387ab7890a6b997350639514675621854014320, (packedPaletteRows 17 0x179001a203d020a5005220b8a05c441a2117104b8812424060891012a60152c00d5016884)), (0x037a44382295882b79b71603796b5946868a954b5612153013420, (packedPaletteRows 16 0xad00060112a007402a98054a02a440d20248905c21060256c80760152410d2054884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x895342067738a739a2b64a24a90954677b64956121351014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07144382295aab979860879a85b409b8a954156312153013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08423482ba7639578b9663041793a956771a59285625114014230, (packedPaletteRows 16 0xc20350422811528029103c809220470c0a8484c051a0256c40b6042300a16010908)) [(0x13875a49396449108ba72a85675b306578a2b5715623461012430, (packedPaletteRows 16 0x3a403ca0224055140288854422a2093090482104052d880ec08b50102502d2108902)), (0x3b4a720a84631973b5949867782b6098a869b7a26521341012340, (packedPaletteRows 18 0x2f8015a003c010d102e8205300a9402c8816241309008220c10820294d0046043280812816908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x042b86305a9698a37ab271865459b63b6982a9a114302126340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87b2238a54609a42a7536ba765136057a567845114214076230, exclude, exclude, exclude, exclude, color 0x34570296b19835ba4256748b760b7a76135a865a21341012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04735160756a25484963a474938985367a329875ba12102823140, (packedPaletteRows 17 0x1804aa010cc006205308498225410a6028d012b6804b022d804cb00950132422d208c902)) [(0x670350a81ba79464658376a863223b8a9149827a5b12104243160, (packedPaletteRows 14 0x1f80174807a041ca00e405314008825c240a109304896014ac0154052908)), (0x6098b783146325459b3869974a8b3076a1a2597ba012102723180, (packedPaletteRows 17 0xda006c04360092501122058903c4412120908498245c110e0248c08a601228095210a904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x80637598739274a636875456590834432168990112102425370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0334851994b4b6b87a61953767058ba86742356712952023410, color 0x706423a89354a2585b6582673a08574589763b6121401713420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x096a8485637115209b4784a5543b63768402ab837912172023150, (packedPaletteRows 12 0xad004d4026820b4089a0134a02a440710468485b20158806a80)) [(0x0266784b1354a5b09457795854897983760b78243912112028650, (packedPaletteRows 16 0xac2055101a600d28069103480aa28150c0a82454112a085701236405b10298106a80)), (0x0843243665a918ba7917a204b795329810776a285613554024130, (packedPaletteRows 17 0x178088a400d1022810f40239403c80a62417108686034241a1095014a6405b101d8116a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21487b3385970a4b9b781b579349578aa945b56013221021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3072598418b782a7546573b66951ba9655b68312b601203123870, (packedPaletteRows 17 0x78809a804cc02628131209888344226204308488225405119008c4046042300a95014a02)) [(0x08b7449332a6631ab2569608a9758b50a1a48b955681321014320, (packedPaletteRows 18 0x1f400f30079403c881e40451204888244226120d04868223410a60284c8056203b02115014a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3629441789675878a083a25a96a796893a64756101423023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b29876765b48092b430458659475467452a697101231815230, color 0x365b97a715304238471a956749645725a9674b9102312026310, color 0x27a30984829901636432a79b5816a0856ba4956341552012430, color 0x6a57169785347b465830aa2786b1a7358a21420031224143560, color 0x97a44b83668974b7a34158629a273871893260a102601321740, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x709a558316583426b8ba97b4465b0978123164a86812302421350, (packedPaletteRows 14 0x1f400f840bc023e0082a00328058902c440e181309098094b20258812c02)) [(0x308a55936751b627a96a174b46570b486241763a8a12302421350, (packedPaletteRows 14 0xf10178400a805d1026440b120588824122e084301486404300a55012a02)), (0x608a379687653524a58a97514561a0b84241987ab012302421360, (packedPaletteRows 12 0x79801c501e240f104386044240e0853014b6205b008d5006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x0148937547938605a6878966b95680935247b56212314024310, exclude, color 0x4085191427b293baba664a5a9460573a5826180153203631240, exclude, exclude, color 0x43775086829a185756489619642075649523706123103432580, exclude, exclude, exclude, exclude, color 0x608a793a569342589b4b7614561b049a31ab980512302421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x354187146a95981465b738826970567a92637845a701223023410, (packedPaletteRows 16 0x3c402d102e820b40878905c441a180d090982104052e0248c80b6045b00a95012a02)) [(0x9a5b32618b957164650483123985637b934b97566801224043510, (packedPaletteRows 17 0x15c00aa8045201e8815410aa045500ae6011280b9101440a2108f048080a3b02295014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x28334645492867b7a0a75781257b34a5713b656101526014320, exclude, exclude, exclude, exclude, exclude, color 0x95485b323976a14650398a286965b73b6185478101224043590, color 0x2499536845131a685a879879078356736a98456101224024310, exclude, exclude, color 0x08262355973351a8649a27a6986504788a79597143102482130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b7694337a2137b64658509a467592a50bb12a65651341012340, (packedPaletteRows 14 0x2b01054102a043c8822220d10488484c1122029101286804320218810c08)) [(0x0a37348228531270b46586799a465679a85b1a935651241013240, (packedPaletteRows 16 0x9c0406012a88154109a045d009e500f22038841c412e204d08468224404ada006c08)), (0x02376ba4489214b853659507b983a829a06a12985651431012430, (packedPaletteRows 13 0xd5002a0815021e600f22068a034421a205501276801b201d880ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x8b4723759734029636a480a51a8b0a6847546a5129139017230, exclude, color 0x7138402b34929ba7678a758159087a599a38b56252413013420, exclude, exclude, color 0x062949363a5a48b8a385925716a8049b89b5a56141523023410, exclude, exclude, exclude, exclude, color 0x0277a53413698a075684535164837a60a682956142412023a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37a6508475681389a264578a920936474379890121201427350, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036a25819547108b9484a314973683a9053a49277921265065210, (packedPaletteRows 10 0x2a441712048604c2412088b012b6803b1019810cc02)) [(0xa082b6747a12594465543994b8a30a17865971828931205123740, (packedPaletteRows 16 0xbc80560082a00d402b9805c502e2417110b8825c409612030486821340499a016c08)), (0x4051678534769255b99147a1738b0a6382869b1a8923204314270, (packedPaletteRows 18 0x2b01178044c0105402a810d300191034481a220d10898485c212a0917044980a531015810ac02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa066891174b15a5647435b587237086a43a7880231204523610, exclude, exclude, exclude, exclude, color 0x8b514793669804ab35797ab123a5744a2763870016926425310, exclude, color 0x594810a27654716987638749a095136237b8506134206523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x364598a834850174650746729b61675b82b57693b701223123540, (packedPaletteRows 15 0x56202a901528098904c442620950c0a8480c21220911042080a2310118114c02)) [(0x17436983595b846465908aba63229a403a8342950502115213460, (packedPaletteRows 17 0xfc001c040e009ea00f4807a203d041e810f402894054809a221710828425410ad880cc08)), (0x3845a91a346504946506b892a6bb9158a26578137801223123540, (packedPaletteRows 13 0x178048a0454502a241510268605c211a088101476403b10118116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x012236875a5903878a98945793748647a891556341521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56370981a4759b4724651a488356a20a98678269b612304231750, (packedPaletteRows 11 0x56201708118080a80352026881528039010c24260903014)) [(0x0695478b74b3a8736b792a583156b89054718a5b5623112012430, (packedPaletteRows 14 0x308095006a081d02126013280990124480a2209102a86014242a0915044)), (0x0b254798a2471970586a6a393465a7863209a2675631541013240, (packedPaletteRows 12 0xac405d402e9003440ba085d020a4413202489034242a1083042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a540472b919582a4650b84b3594a50938ab569112332031a40, color 0x9036587835a48236a8957494656a0471256a870112302421390, exclude, exclude, color 0x3548603852909a6b914b6a9b84075468b6a3994212351a18320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b9843a529467582a6b73765a8b84039a1763b495612517013420, (packedPaletteRows 10 0x308054803a0824c00a501322048903c30221091014)) [(0x0719934a283565b84a62387bb6a84067a47ab5165621523013420, (packedPaletteRows 12 0xc204d401e900d44049014c5026241311098844c41262047012)), (0x7839902b4567285491650763b86637809a4983755612415013420, (packedPaletteRows 12 0xac0145042a8049280a9014c48262115102286014122a0855012))] [reject 0, reject 0, exclude, color 0x178a204b9823486b495693aa829a4b3b649a856032116013420, exclude, exclude, color 0x7248860a9463571851967a5990456864873250a112302524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a375abb764693962840229547346a0b48b731a5621751014320, (packedPaletteRows 10 0x2b40178808a084c881e22170c0884834121a0851014)) [(0x0263754298a7a8b8b31704b986234b508475893a5612951014320, (packedPaletteRows 16 0xbc0415202e810d280691024809e280f12078843c41261813090384254122a0883012)), (0x087395b848761036b7b92a29a47a43b803714a985621551014320, (packedPaletteRows 10 0x2b00894808a041d00a6600d120988224242a0897012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3640a5782a819764a7385796295a78783924506121403543210, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69b945083523a1481b18965a6380867537426a95ab12402326410, (packedPaletteRows 10 0x3008f8025a043d0092601728079013c409e084f012)) [(0x806259b3352637448619469b685a507987354182b017201721360, (packedPaletteRows 8 0xac022c48162215104384214122a0895014)), (0x305910686b26537465a8b585b299874b6b7934817b12301291350, (packedPaletteRows 9 0x15410491054440a181509028221410a60295012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5073a8948b834a9a387254653b0174274b519a9121502172380, exclude, exclude, color 0x36586299474b4651847749822075698572196a9012331031540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35874a0a7791465672bb961a10b46925946ba9a021332132470, color 0x357689a159ab4652876896137a918ba8b326960021302132a50, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3782145467259ba4656a39964870b9167a73561bb901203123540, (packedPaletteRows 12 0x8d001e202b004b48089404488224043108a8812c210a0905042)) [(0x298764a37516b7846536b954892081ba47b42358b501203123760, (packedPaletteRows 14 0x2b10154809a201d04168113402898054a022440d10818605424060903042)), (0x03b7a223599120764717ba89a3b756b4048135a95642951013420, (packedPaletteRows 11 0x5e800e8211408a98034882e4053140a89044422a2091048))] [reject 0, reject 0, exclude, color 0x59827339a5a84b4652ba4b3519b983a437b2908101204123750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x418733286213975a4457a654067458a574281b8603201516230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x0499a542682a57684789a3092673538a607384756511521013420,
    color 0x81973302442565a83256647a978a6a598a4689155601321014320,
    color 0x42397705432788694652086aa93a985078513a795611426013420,
    color 0x32a710798435985468a3a6195916705a74679a256512432021430,
    color 0x601743748a762981351a654596a980457832a964a012302524310,
    color 0x0924753614388a7759a8092618589a7063a764956511423023410,
    color 0x2349709481a3568747a601a5a92534a8907875a96513521021430,
    color 0x2307a34898a5158674655693a4572714a86721a46901203123850,
    color 0x60857098317693245a96865a456457981291a3747a12302421360,
    color 0x203a59783a876120596a964863950647887a15427614132428530,
    color 0x72164037368a98645505a4839575a69084579823a912412023610,
    color 0x2379538419a86574656074a4698501698789a6138a01223123540,
    color 0x0a4593748a57189a646556032936776840a281476731221023450,
    color 0x0284693882a61a973a9754a542647095873194865631621014320,
    color 0x089712036564a794659368357a878931aa3498275a21204143260,
    color 0x230a347698547614658a95a5819197a8097648a36801223123450,
    color 0xa037298483794293568a536a9845a7504686a7840411201517230,
    color 0x4391078682673951a649a7416a4705468589a2732a15223038910,
    color 0x04732834968a57a0241597892a13a7480a1986436512665013420,
    color 0x65843a604297918564789317386937140a8432752001225153460,
    color 0xa0670489357125451386173657948a635294a6839512702326410,
    color 0x3758a9843a26a15465a86962974104687956287379012031235a0,
    color 0x8578306423750625943a93866497357984049287a912112017530,
    color 0x3725a35848299246a7a98a0761947768919872535604113013240,
    color 0x7089039535a66827957641a86459a8147248a139a712302421360,
    color 0x72a834a6234789585745069a12717593865918a75601624014320,
    color 0x8079574a353276493826976a519a3061545923a10814204125370,
    color 0x935a0939617423886aa4674587907546826a84196012102725130,
    color 0xa4903223676827a78a084985769395807475981a5612154014320,
    color 0x633097954a0875389645a6148297948a0a7648195621325014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2096] treecertify1060_2096 (by decide +kernel)

private def treecertify1060_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5798710a934b283598364b32956a5890576b6548a621104274130, (packedPaletteRows 12 0x4c083d041e810f402198044a02e204504806801b040d4416910)) [(0x03415a8b25a6629829734680b59367b8609b984a7a21134014230, (packedPaletteRows 15 0x1d202a6017202a8a054482a2115104586024242da00ec1055803a8821240e908)), (0x9482a7609a7bb2863b7a153498876b905765962a6021104514230, (packedPaletteRows 16 0x4e001e081290174404a0114880e240f110788154302e0886c1035803248112206908))] [exclude, exclude, exclude, exclude, exclude, color 0x8729940834a5239a6b24a6b831560675b86a96b321104514230, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45293469a0ab41835301276a7b96ba799276a56721451012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa67487b0989b1365247a3245b548906547858a199012102528630, (packedPaletteRows 19 0x57002b01158046a405d021a804920238883c421e204304838185b401d8106b0035101a480d2116904)) [(0x01627b54a583938764877a018372b483605a5b633921241015670, (packedPaletteRows 16 0xbc805d4026880b28069101480a62817120b8885c4126180908498244c1115600a908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48083ab956413364b23591954b05648757b867b912102625830, exclude, exclude, color 0x5726806564a092894874a7359a38a560a893549121271015870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a8756b984320476b9851268979b235458b27b455601136012430, (packedPaletteRows 16 0xae003e800f0415500aa4055102a8213408aa013ca01a240510298244302115014a20)) [(0x07325849a654597b397518602497234b7894b8676421136012530, (packedPaletteRows 16 0xac4045402a9015280290144482221150c0a848542116089701436404304298114a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x38615374ba99ba6a9858426ba294580929a6764021136012530, exclude, color 0x42596711b83a6b378823b597a69854766984707301102425130, exclude, color 0x26373b9952a0476951a56b7ab9257483ba34956401126013420, exclude, color 0x0235b36949567b795186024a973445b95429764721136012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01627380839690577459657a43b54a845b0438b95912219426810, (packedPaletteRows 17 0x158041a405d020e6007140789034440e20910c0a84254111a028d012a6405b040d5014a20)) [(0xb2471469163a590b394590a852684057486ab6148a32132026b30, (packedPaletteRows 17 0xfa00bc105e0116880f28079103c80aa20430c018482c1226029301276403b04215010a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45ab203b1675a733a5963b1a773409856265490162401241530, exclude, color 0x059817673825a396459781bb4646058989b5639221147047520, exclude, exclude, color 0x0718023a795343457450a6983a764508a965359621129416720, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x135977a1897b6041b3a2a258548370654874658b2802132465130, (packedPaletteRows 16 0xbc101d2026601128099104c809e240f102a84834122a028901296405b022d500ea20)) [(0x95378324827b04a527a5163446a87b57a68a85b76401123013520, (packedPaletteRows 14 0x278013a009c404e0827011380438814430020897014a80953022d5010a20)), (0x37519b962735802692a3529748a790654786b78aa401132815630, (packedPaletteRows 14 0xf01094086a015cc02e281712048845c4122180904858092b022d5014a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x96378204572349884675849479650567a198306112203531240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b4253845a97a65846837915675a919047a9387b7812203123450, (packedPaletteRows 13 0x1c006c045d402e9015440ba044c809a210304488184405299014a80)) [(0x53b2a608795b8496461367859685b084159b953aa012203123460, (packedPaletteRows 11 0x3e200e900f28049105c409e180f08418095b041d8108a80)), (0x7602b835b4975b46461376859657105b1893489aa912203123460, (packedPaletteRows 12 0x7c02454012441110808822c302e121304818095320218108a80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a86437859197424575a67968a260489348925a121103263470, color 0x2a4b7958a611546608735965271387a9579a475018224043160, exclude, exclude, exclude, color 0x0a694973a589446347825839a6780629257366a121105253140, color 0xa73440bb56a53697991823a26a9809a27665460132501214530, exclude, color 0x53273069861879445a73676841048769a985460112203423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05b1392646376a7ba42395a8947a2ba0947765b48721103413620, (packedPaletteRows 13 0x1c005a402d1016810710228484c121a0897014868043202d8210c08)) [(0x36a74895853b0276a390b678198a527098ab79255621136014230, (packedPaletteRows 15 0x26400f01095006a0124c02250091104884244112204508498182320118208c08)), (0x086147263b576ba9792398a5a57b29a0657ba5345921103413620, (packedPaletteRows 14 0x380099003a404510228111402b9012450122409108488214242e0246c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x390809b643765615174a9275344a8b73b137878152201423650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7660971132729485a42589b5868054ba48536b8321103463120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x139a870397746a28b9532b6a6b8a9065487b58194052102625130, (packedPaletteRows 9 0x74803a201d022e805520288884c211e0916c08)) [(0x097a85695478a6b347162389345292809346a3474921156012a50, (packedPaletteRows 16 0xbc1006040e81134028980548822241110888813c301e090f044b8185b402d820ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0759a823930564956349a613495604871a4768a272112617530, exclude, exclude, color 0x05796911483064368356489642798940a8432b9221175052160, exclude, exclude, exclude, color 0xa25430a5637649b9746323ba460674857965ab9112102725130, exclude, exclude, exclude, exclude, exclude, color 0x5861057890327743b6358934aba796404b86739221195045120, exclude, exclude, color 0x0746865b823a43175a48b8365a580b412b5a319321267075260, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x398b2a79ba047267281230858529aa0b4874783a5641193013420, (packedPaletteRows 10 0xf10158049a013ca01a44172026890340c2d900ac08)) [(0x1835903956b4312ba7762ab9659b7076485a6b544842102726130, (packedPaletteRows 18 0x300915008a405d102282114088a011ca016441314098824c408e1217044780953200d8206c08)), (0x459386a63b9b052a8510239bb384a0574866459a7b12142026530, (packedPaletteRows 16 0x4c1055202a5007220690144442e21111021848542126091304418093b201d820ec08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7644206a256957431974a5a384081375b7596a0132206153240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05784572a394986bb4981630276b72798048b6393921153012850, (packedPaletteRows 15 0x56202f04095005a403ca02e440f20248a024421220550c0a8485421260917030)) [(0x057825ba6374846ab467163058a4b4738099ab843921125015720, (packedPaletteRows 10 0x2f040d4808a202d009e404512098813421220917030))] [reject 0, reject 0, reject 0, color 0x24873095b46a869952819a4577b58a2ba5b2856031134014230, exclude, exclude, exclude, exclude, exclude, color 0x0327645431689077419957ba2b7685205ba3669121639025170, exclude, color 0x01375068394567264298471734964583a398549221701513620, exclude, exclude, exclude, exclude, exclude, color 0x0686a2394980a847235791a43557463074a86a9121129056820, exclude, color 0x069238b8ab471069184b69aa594893a0193a856324621013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a83385642699703b5741a796792a2975607ba965641351012340, (packedPaletteRows 10 0x2f04154804940448822405712038812430060605014)) [(0x0132982474a987a34763608125876a9620bb68575631551012430, (packedPaletteRows 14 0x2b0093500ba013ca02e405314098904c4426211310268483c21220895014)), (0x076498a2825349b6b5a310a637658296b08a2b495631451012430, (packedPaletteRows 14 0x2f040f5007a403d101e805330089403480a6241310848601c12060605014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x064387a84a7ab4337b510b8b58379587752ba56221451012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0b548a23479697b97a375ab3652905a1a54b956121437012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b6735a459930a84a1267943a358b187640761ba4912952027150, (packedPaletteRows 9 0x158082a081cc01a440710438814c12060885030)) [(0x0a8775963a4b085341263b4a945a61847a0b41386912652027150, (packedPaletteRows 15 0x3d400a821540289801ca022441720278883c421e20470c038424c12060885030)), (0x085825766bb398143a96a028a3486371405751434912642035180, (packedPaletteRows 14 0x2b0105500ba204d0416500f202b8a01448261215048b8224c0c26028f012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5b820a436a36483157648ba47b073a81483b269121652012350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x023749639a94b7a45218705982a3579a403b347a5651821013420, (packedPaletteRows 13 0x158202a400d042e804d280b90144421a180d09068424412060617012)) [(0x27b49a3a594267a98418a0278765a057486647835631153013420, (packedPaletteRows 15 0x16800b04058080c0245022e6017280b9103480a6281311098844c41262041044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03425a497684556237814894725708967583998161203123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x87a09429337a785301a5993765152a076857456241664014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x1249570a83764865a3294a1598687399287897465602531014230,
    color 0x024a372948537769689a1963a57a8560487486529a31102512430,
    color 0x042a51938a519608739654879a367258576697a28721134042130,
    color 0x2637440939589476876aa82918a53056487a79865631152012430,
    color 0x34584207a8a965796461934a97384061378a83955a12205163240,
    color 0x680754985143473a38a52a367193675a706155640912204126830,
    color 0x072139583764830a946768a293a5836a870249675641152012430,
    color 0x539870564269048776a31a2489376987a56a85976421134012530,
    color 0x07213896875aa304348a983695a364a56906497a5621152012430,
    color 0x0a315859962a840546396745729a64a68906873a5721123013820,
    color 0x359785742a3689879210438692687a694574a5696401123013520,
    color 0x483a37492978092a986aa1506376a515064876826215142017830,
    color 0x297a638984250476951560a7a832570a983358495641126013420,
    color 0x37944268a50a79876a183072a529690564a647395621153013420,
    color 0x437925286404859a261320a8658728047657a63956a1173013420,
    color 0x5093098aa4584369367261973a276388a56726457812401215430,
    color 0x0aa2835445877406678a187625925947a802659a5631136012430,
    color 0x049728a58326a9676587a05912695794a0645a375631123013420,
    color 0x078523946a2958a4671930789256778a4063678a5641123013420,
    color 0x031528474848977265396058972a68a69076743a56a1123013420,
    color 0x38640929759a58a2761a37658752605847979a385641123013420,
    color 0x943923784a627568617aa530981784993178a156560224a013240,
    color 0x47659012239aa687543709354a83586a537357467a12214069210,
    color 0x8398a721315616072973962a6479a0654877a5484a52132085130,
    color 0xa52486055367749a64387195978a509746a498366a12203123450,
    color 0x6354271672a984469a09835798457750864357468a12213093210,
    color 0x342975736a49a2a2891a809567a25056487957435681163013420,
    color 0x140859436a6a279a54703681a597889350a386a55621241013240,
    color 0x84273a9a826907a3690976483845a70465a4a9815612231014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2114 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2114] treecertify1060_2114 (by decide +kernel)

private def treecertify1060_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x074831ba9495385b65b82b49ba26490a8a81236556123a1021340, (packedPaletteRows 17 0xfc007a803d201e880f4107a043d0092500d2203860140c1d600ea2075013a481d210e902)) [(0x293a534168731689b71a047568a977b6849875365610224024310, (packedPaletteRows 17 0x15a00bc1016020b005341089405c882a404712008881c41060917030a6045b00a54054920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x86a30779b1753b71948b695b18268932598b756410324024310, reject 0, reject 0, reject 0, reject 0, exclude, color 0xb072410a64579464a8798326329a8aa817b3686312601321740, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41963789874a9631a8150a34573276aba682a5795610224024130, (packedPaletteRows 15 0x3cc022500d220690104441e20910c0b8424c122e0292c80b6082b020d5006a20)) [(0x43a69b8a7391813a9536084957a254617462645a5610228024130, (packedPaletteRows 19 0x3e202ea00f4803a081d022e600d280b8a05c48022217108b8823c30220856c80b6083b022d500aa20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4286a0393a7a94b8b47768232756764994b7a56110531021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb0534a1a647697327839536b13ab98709a65409121504254730, exclude, exclude, color 0x2468a697b13788913037496978b6186b497b856310224024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x018957a6374bab58247b629015456b8578b7139a5613642021340, (packedPaletteRows 16 0x9d001d20266007280991044809e28150c0684854122e028d012260852a029440aa02)) [(0x0154793a74b92805a98bb2486767a87a038a2475561321b024310, (packedPaletteRows 16 0xac105e0426a0034806a041c80a6281311098824c40a21085048a8185c04ad9014c02)), (0x270150933b195278a9b89785a44568a7168b7432ba14302421350, (packedPaletteRows 17 0x78802c1036009e810d402a9100c8082208d10258604c051a024cc8066082aa0154410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x896345627b1617a3841705ba4b58637b3548ab5120227034610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92315394ab69786262b7b7514718502748a475965601536014230, (packedPaletteRows 21 0x138204c044600aa90174102a0154a0064047120388454302a1215084b80a44048d9006c08460142a0094414a02)) [(0x264483958b397864b917975813b850472a51729b5601536012430, (packedPaletteRows 23 0x17000b40058802c0456009a900d4106a012488124047120a88144211e0915042980a5404a99014c08460152a029440ea02)), (0x8a63a47929879b36738a04366138756471726548b420112012530, (packedPaletteRows 15 0x5520268815410aa04550092600912048842c2126091304256402aa0154414a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa7b1405735188a4746638b45b24655a6727358ba9810223023140, (packedPaletteRows 16 0xad0056201b02158086a083d0206404111088243404a59012c1096043300a55012a02)) [(0x23a68b87845112ab4a037462ab45693a8751368a5610652023140, (packedPaletteRows 18 0xb00575003a401d022e600922008884c412e205308478214c0525900ec1096044b00915012a02)), (0x2356bb8783a117944907246a98456a35879186235610652023140, (packedPaletteRows 14 0x2ea00740849105c50022217108a8825c40a21814c8046042b008d5014a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2634885397501937a047697a48a048348967556115226024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x281565a433a764b069857a96b194715a471837b130223025460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x325804a5478a9b82a87bba37547149a6298173565620113013240, (packedPaletteRows 15 0x1e202f0213440494004441a20890c0b84834211e0913042b80a5c04a5820ac08)) [(0x32ba07967a45862994bab9543741ab7652a173565620113013240, (packedPaletteRows 17 0x7c008a203ca0264411140088844302e120d08448244410ae029701286804320158210c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6053094a918783583152a3746947824ab846558121205624130, exclude, color 0x239a6755843789b438b07186a456b31582a5b65110642021340, exclude, color 0x2459635879bb17446037965398a6645876854581102270231b0, exclude, exclude, exclude, color 0x132a674582a8b68b70b756487b35923aa8b6356450116013240, color 0x09b350a28574723a79863874174398869b46596121205415230, color 0x9a607652148ab273479537a6854681b47583948120213035260, color 0x25904976a73786219453896873a4a3873b29a56480216013240, exclude, color 0x3a50831468695468529573175942a67467a4897121203423650, color 0x19827378b2196a49508a34165384765995a8656430251013240, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189b74266274ab352a05398637ab945a79a528645630118014230, (packedPaletteRows 15 0x47000701038026a4045101e601728099013c501e24011107881342111a012c80)) [(0x82a4746b3247b52a980539671b738a5b861b5a745630116014230, (packedPaletteRows 14 0x23800f9008c4046008a804111078821c301a0855014964053041d8112c02)), (0x129707536845968236b57439438b7a97884b92565620116014230, (packedPaletteRows 17 0x178101c040e009e4041110a8824c302e121508498245c0c2a0294d00964053040d8114c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x034887a415b5a03a92a8b97b6293a572b958465137214024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x809a5084347316473616235ab36799a742a569876b12105725830, (packedPaletteRows 11 0x2e4013041740829015c42261097048980a0c04a5820ac02)) [(0x1278635b34a8769a5406a958786a55274b49a8234520113013260, (packedPaletteRows 16 0x9c100e02070047480ba0134c026440d120088854302e085701236803b042d810ec02)), (0x703a14983725a6824346805a9ba5456476a45782b510132627130, (packedPaletteRows 9 0x118207c04151006280310298244b40218206c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x93580185449b5684a6a3ba2b985469241b6a87a130221021430, exclude, exclude, color 0x92054793415a6b52373865467953794b67192a6012104327150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65897369385579628134a4281b1570b37542970014263421560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12380838647965a794b652989273a457354a398765a0116013420, (packedPaletteRows 16 0xbc080e020700454802a205d0416404f14008885c242a0617014b8095b202d8108c02)) [(0x138ab47568429a67480a934594a5186272357a815620163013240, (packedPaletteRows 16 0x9c045d400e9015220b8a05c48022217108b8825c409e1811014b6404304218116c02)), (0x195603b24a7b238937371a864379aab7528a75145640291014230, (packedPaletteRows 13 0x178801c104d2026804d28089101480a22401110b8482b20158110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0xa47829542a578927801637598a749838a456965160125013420, color 0xb64a30ab7278648b103895756ab3567518ab48712021454a230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    branch [
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x12724a836375678856909354a89ba6289825656340114014230,
    color 0x243a64793a773158b1aa580b357b3856b68a498110224024130,
    color 0x37250469847683a9265b28a4a57b8a65a3b5656110341021340,
    color 0x387402685a674a9531a5987983a545766a78457210231016230,
    color 0x5a31608689a987173950739588963a2476654ba120125726130,
    color 0x7b3627a2358483795180469135836165675b88b110224046730,
    color 0x2a79643b7819ba543ab08256945687315698a65110642021340,
    color 0x9732498254b1823a753358158379457689b546b010271014230,
    color 0x2373054578a9a8446487965a9436063a81a5365161225023140,
    color 0x576ba873298ab169308b96a836b9467592567a9210231018230,
    color 0x78a62b7435b275a142a954078a834bb82398656310615013240,
    color 0x278036a86a44893a814379b6b92a547696b7aa7310221016830,
    color 0x73b037a549528a65b1489a78a9575476498a569210231014230,
    color 0x76967534229a8157804329b825934576a647898310251016730,
    color 0x76a3497b8322ba649b2937048b69a87589b7656120613013240,
    color 0x7320ba6246898254175387668741873aa136b56150245013240,
    color 0x82935a87356b8a1420a96489784617a3679a556420615013240,
    color 0x835ba584692352b9159863aa394b60744b9a270161302426150,
    color 0x8b2459b683982763917834a5347b467524b7969010261714230,
    color 0x47502a36452869aa7641a7639975957b29b7556310241013240,
    color 0x17b49ba68a9260794269731a7438382b812b656031746013240,
    color 0x4348b177a68a763a5065294278ab692856387b8120315042310,
    color 0x949051ab75368a4878742932b784792b36475b8120613032610,
    color 0x83a4965921a63a468095381986a445765472a76210271015230,
    color 0x4289a84ab7162ab8401b3676a35b9b381678a56320641013240],
    shareMany (0x9b8263574b233625a76b05397814b78642184a7656a0115014230, (packedPaletteRows 13 0x11a004c404e08270049480ba085d00a25015220088834420e0915030)) [(0x3825087a72484b26a79494a3b8695b5971b376955610213013240, (packedPaletteRows 11 0x1e202b04138108a204d0422804520208885c411e1809048))] [reject 0, reject 0, reject 0, reject 0, exclude, color 0x73a2418646721736a399340a783a565b71a82b6150254024130, color 0x35840713976795a2178b4a5961a4b6426a937651a0325024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x381720a69253095b79b8b78aa51b869a048ba3755641324014320, (packedPaletteRows 12 0xac041540265003220190114480a2109102984834212a090d014)) [(0x4917804a735bb796395b06a1a5138674528695475621a32012430, (packedPaletteRows 16 0x4d0026082b01115009a405d1026811130019014448222211104288154122e0841014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x836703419a47542a99a672ab76ab7574296a356110623023410, exclude, exclude, exclude, exclude, exclude, color 0x1367a238594a3982779b5a3b81467029814ba56042185014230, exclude, exclude, exclude, exclude, color 0x2810423674275694897a985398519b315682756130647013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0923ab65368a95758357214aba587407818347b96912b01721350, (packedPaletteRows 9 0x114409a0454c00a4405202488254408e1807084)) [(0x0b235984364975648b7861429b46880751725369a612301721340, (packedPaletteRows 10 0x17200b500ba205d042e804b12058841c3022108f030)), (0x7098608536b3a58a37152349234985478a6521974912601721630, (packedPaletteRows 10 0x1f0117440aa014ca02a404d140b8605c122e0855012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x63795b685a87495644528879a5406728719630a123102432650, exclude, exclude, exclude, exclude, color 0x2384897b3a7494365586779a386a43974a63156010221021480, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b3798a25b27a969a7038645789b5857945192875640214014230, (packedPaletteRows 13 0x158801c100e022a9017440ba085d008e6007280391004442a1211084)) [(0x4a2794824978ba351201b578697a1b65a182a7545630938014230, (packedPaletteRows 8 0x4c04350206805314008884c40ae108d048)), (0x3b1775428b8a956582013ba7a958b2a78982a3755640143013240, (packedPaletteRows 10 0xf10158089a01348806404d12008883c421a0613012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4358037498b2918a297859a54789a3732a59b65110742023140, exclude, color 0x4827879451a066a9701563898347a9a3915b756325146013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x24861043a8379a753972a7964552895687a659315610124014320,
    color 0x95771048963561383a67834a7928a65564268175a510224024130,
    color 0x4215603a7843795a9248984aa759486973a791856510321021340,
    color 0x4315908a375a262614a287958a497958373981566510742023140,
    color 0x0933a64847818703a27554239878a922750952a76511664024130,
    color 0x13987a8478634a6265290457a8a345993921a3865620716013240,
    color 0x03172a9847635a69a89529408767287a6945637a6513214024310,
    color 0x8236124539684875a579692814739564797548617a00132012530,
    color 0x2814a673583179844503a496a749595783968a156510226023140,
    color 0x1742836a8756a356929084a33a975a89749275866502114014230,
    color 0x835427069a275786635a01495246a317546294a8a910132814730,
    color 0x147209387564287aa2a3968598a438a94642a5975630116014230,
    color 0x2014579a3573463a68a8604949a61637195831a78610225725340,
    color 0x13678973248549548a027369a985147a59a4167865201a3013420,
    color 0x54022389986a47a23a87819074a93657546674856710231519230,
    color 0x48560249216773189a863598a19a665478354796a710223035410,
    color 0x48590698837a76a21a62739592158a75831574966520413013420,
    color 0x0392697a8594072a7371a4683748645a0a4862595618631014230,
    color 0x592674013585a63a89a7384592853037248236796011604724150,
    color 0x147359279808a669a240a738a876390a68a264795632114014230,
    color 0x739582044a985216687939a621276580a1746375a014503173420,
    color 0x70960a356983429152a62768a9546875135971a4a413402127360,
    color 0x7219248a83a4460997853651a893739786a137895601426013420,
    color 0xa072089135796852644732855967a8a1626183799a14203463150,
    color 0x052397a136896576986a85423964a40735428319a812105423160,
    color 0x248aa3a36273659852397846158494570615498a5602116014230,
    color 0x850376473aa482194564198a789469a6331a82955620271013240,
    color 0x450492625978a49a76a7683483a5937a9287a3655610216013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2116 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2116] treecertify1060_2116 (by decide +kernel)

private def treecertify1060_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x064b5382948a2ab59724a93068795568b13b6a958621143013240, (packedPaletteRows 17 0x17a00ac0835101a8117280b9100c809e2105042a8185405060256c0285802a881d2410902)) [(0x8431b2a086a79b35573b357498a890576b42a7817021104514230, (packedPaletteRows 19 0x2520268805300694014500a240d0c038484c112608570126680330099600ca206501324829220c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12a548799566827b97330a676a065787a259b56423114014230, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x748930a736881576513293847a790695452ab56112264024130, color 0x62019472a3549585a4998437675a65358762187021103613240, exclude, color 0x7391a1035492691a47258399560576b675a4260423104275130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0832273984ba5494a7194b8a356a60759ab277b113214058230, exclude, color 0x046518727583b09471996b35949b602369517a6812243038140, exclude, exclude, color 0x48757254aa50b391b2039858a40a97637851ab6112243037140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5429037827a6a045897a2605196065478617893aba38113516720, (packedPaletteRows 18 0x13800b8023a80250412810940299401c482a0885030b6805b00ad6008a2045015a482d2096902)) [(0x043ba87017a996b3163a2548519a93b7634926a76b12204724310, (packedPaletteRows 19 0x46400300915004a4044c02e441720288a02c42222091102a80a430095600aa2055012a4815208a902)), (0x53447807bab82615b26a6a3418906548778216959a13102527b30, (packedPaletteRows 13 0xb8203a4024c02a5009202889044442a181508406802300ad6012a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04734891a7973b5a32a0965a39b507973b5a456112254024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x086284796354510794b3a5b89179b376890b37621912231028650, (packedPaletteRows 19 0x560412a0154108a0445009a500914048882442122095090b821540c2a0295012a6405b04295014a20)) [(0x0641783995867501a235387b49b262947804b8655613125024130, (packedPaletteRows 16 0xac104d201a821522049013c5022241110898601c241e0855030a640530429500ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03567a4b385860ab4a826a34791687505734879112214023560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03584937a1804542986235aa6827a6907a53449612173026180, exclude, exclude, exclude, color 0x3728a64493507956804a3876898051a679a8256112297024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0632498a48a6895b39541750267b3b568a52b6495621139012430, (packedPaletteRows 12 0xac0125201a810f10848424410ae028301236403b04215016a02)) [(0x20885a4b795669829ba634718546514565634279ba01203134280, (packedPaletteRows 17 0x5a007c401e042aa00f28089105450262415110a884544086108703076081b00a5500ea20)), (0x149a36249735079ab42728a36535a84577a685495602116013420, (packedPaletteRows 16 0xbc100e00a65015220790134501a2405090884244112e0616c8086085b00955006a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x40127384579567b195341a6695a6799635742b9102203623710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x387aa48399405a5741057267290b68246158956621135012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x972643472a634025579aab931a9056487b19a5768b03112516430, (packedPaletteRows 16 0x6d004e010ea00f4807a045c80ae204509048212c0c2a028cc80260142a0114408a02)) [(0x4a07567898bab24559b2162438a0654788251ba72a31102416530, (packedPaletteRows 18 0x1f40098029a4055040e810d30079403c881a210110468814c30261213084b8224410ad9012a20)), (0x3a82657b873a60459472729ab4a05647819643854a02113513620, (packedPaletteRows 15 0xe00aa8817408aa0114a026440b120588434301e0256c80960132a0194412a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45a9605689a73378a1259a3705648782619a470231102415630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x589236087ba9a576461673853690843199ab7582b012205123460, (packedPaletteRows 14 0x1710074084910545006120f084a8224c10860248c8076082300915006a02)) [(0x370240976a5854a9468234159b5ab8719198532ab518203123740, (packedPaletteRows 16 0x7e001e201a900f4407a0104411a180d09068422c11220614c8066083300915012a02)), (0x7a3250473a5856a94618937568580914a9b74812b912203123450, (packedPaletteRows 10 0x1f0081500aa045500a6404d10888221b00a95008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x571a75829a50b64693a601b824407659493a59b123321031720, exclude, exclude, color 0x084350757a1b5894639b593a7a932829783a4a8121104243750, exclude, exclude, exclude, color 0x5604087a3a5474619436579638916a86a321797212205153840, color 0xb6098984b75a646147325394530198863571907212207153640, exclude, exclude, color 0x082730556a18697463a959586574a8a43865279112203423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x427a05367849b5933984108a256a8932a0b86ba95621145012340, (packedPaletteRows 12 0xba2015021e500722078603c241e109104218093b402d900ec10)) [(0x1a04928b8a396ba225a3342069546065487b64957983112514830, (packedPaletteRows 10 0x26a015410aa045500a6211310408225c049da00ec80)), (0x1276853aa8627409b97430527a9860473894a9565632115013420, (packedPaletteRows 15 0x56202f041340889803488222411110888154302a108f042b8185b402d9016c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2703938b18927584a85b4396470654874965294173102526130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03467a553853436742491b5b48a908b65b9687b12a201621340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x24870753392889679ba0b846b6263a50914369b55651124014320, (packedPaletteRows 15 0x560412a01541019011c302a120d08488224410aa0603012768053202d8210c02)) [(0x08216735249796aba8487059b42794301351b9765631526014320, (packedPaletteRows 13 0x114808a20450222804d120b8841c10aa0609012b6805320298214c02)), (0x137804269382a98b6b2047597b5b93a78485b9365652114014320, (packedPaletteRows 13 0x178041c015510265001140088254108a0617014a6803b2029820ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0264397b75831865a78403993589b10248b7665112756024130, exclude, exclude, color 0x438105b67b57942a9368492759846785793b106221103413520, exclude, exclude, exclude, exclude, color 0x02b7482a976aba818306995263b40a4a9168b56341128013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x849a2a3b9207687289176035b5830579863817595651126013420, (packedPaletteRows 12 0x4e002540129009440ba0425009e4415202288453402d8216c02)) [(0x8a342497b46509729810638592a09568737816495651123013420, (packedPaletteRows 12 0xae0055202a8815410aa0124882e1817090b8425b402d820ec02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2573086ab01a6987384375b7644ab870b485665113225024130, color 0x5704a65682374847b3841a6b94716b1356287a6021203135240, exclude, color 0x732a3a58669452a79857698240698a15467a356041123013420, color 0x6902b85738a41563257844ba0a6b515167329b8147203123640, color 0x36896087593596414739282b075486453b968a0221103417520, exclude, exclude, color 0x4a7a592840772ab106385b390846a7358176956631125013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x493b1056a9246189a43a752b62a057486a1579347027103635120, (packedPaletteRows 13 0x118209a204d0426810b28089105c80a2241504238184320218210c02)) [(0x763489948bb402257b102378a5709457638715695621153013420, (packedPaletteRows 16 0x6a8035202e880d4089940248812405114088844441261817044b8211b20298214c02)), (0x8647a52396480bba941023789a60b95a635718695621153013420, (packedPaletteRows 13 0x118808c021d009e4417120a88854408a180904448215c0c0d9008c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2645787399038a63183945735956704978561b8101224124630, color 0x23578187b069593157406a9660743849b837556141225024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x478532b467230a74b976206a93158980567a658b5613412012430, (packedPaletteRows 9 0x178203a803d02225011220a9014c41260885012)) [(0x391762a5483902ba29a3a0b457b79850279728915641134014230, (packedPaletteRows 12 0xac0835401a600d140689034441a210d10468814411220295012)), (0x391802a54739627a29a3a07458759b58209826515641134014230, (packedPaletteRows 10 0x2b02178046a205c411a181708468224410aa0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x089149a6a437306a348867b21b361980583a965174227021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x824407672b305a415739856a6b672a809856a56313415012430, exclude, color 0x5478052a80742681aa4617b349267480ba36573121335065210, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36b78492295808644567703997aa0579818493765621153013420, (packedPaletteRows 15 0x5e802b008d4806a045cc02e5009220190144482221050c0a84254112a0283012)) [(0x061738b27459947b25848a39b864908aba3945815621153013420, (packedPaletteRows 9 0x158023a8035201a880d402a9014c501e120f084)), (0x09473852a3792a04b584168a6898975607431a895621153013420, (packedPaletteRows 13 0x15880bc104d101a8115280b9105c480e22050c0a8423c10ae060f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0587456a629a841359263784ab1b8053974932ba39122160b6510, (packedPaletteRows 13 0x1810bc02254016880b4024980448822404910848824c301e0857014)) [(0x05471563b29803849769724374a3849502635948a312216086510, (packedPaletteRows 8 0x9a205ca022440312018845c301a1217084))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0a957437883ba391843206bb8a286b0a4b26856112774024130, exclude, exclude, color 0x032658993753a64b78769b94570463834769249112248028510, exclude, color 0xb57847b328b16a5206384641438769a73624585012215063710, exclude, exclude, exclude, exclude, exclude, color 0x02145033767859786869245ab876917b8491359123305614720, color 0x52740719a0a63643b856119aa63b7073569b2b9312295025710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7985043846a69b49a71083a52a6b4a97663715495621123013420, (packedPaletteRows 13 0xfa007c403e042f00874809a0444c022441120208a004412a0857014)) [(0x78a33728a55307b94a904863174056487416b5a26426112012530, (packedPaletteRows 15 0x56801f040f8025a204d04228111402b8904c440e211309048215c0c260293012)), (0x725a8313743846a4816947524650568719657a28b801302125340, (packedPaletteRows 7 0x3e0826805320288844c408e084d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x85274930259a68a72a983971854650726a7386940611403143250,
    color 0x842533078a96a86726719a4575907a596946a5376511324024310,
    color 0x902483589a37576724134268a965604878471a697021103613520,
    color 0x04156783a9317a563a7923748689a9867154628a6512294024130,
    color 0x4655a30827a972a58276183569a97018a39721640691403143250,
    color 0x852a49057369673a97261a3428405748646a18573021103814520,
    color 0x9527804337a546528a691394187056487647189aa623102917530,
    color 0x75042387a14897254638649569585076a2635981091a203163240,
    color 0x7403698a8169272843a2543669505648754a17689a13102725130,
    color 0x28740637782a5693398240a85695aa34907a45896511126014320,
    color 0x307a605994a3a8352726481556418a769892517a7541302129340,
    color 0x92878309a66a29742a125438a9705648746785393051103415620,
    color 0x6304541276297887a9738196456a9846058692349a01253134270,
    color 0x935448a6318905967a832041598976504876a548a712231021630,
    color 0x0327548a3825467a7a9296a0789813905a9546836512416013420,
    color 0x3a94a08347950768157289a67156973a0813a4975622418013420,
    color 0x039834a549677885391280576727a6309a7518345621164014320,
    color 0x872435083656977a91a637459840165486941a824012203523170,
    color 0x2854a8379a6235867995768a465107684a3491727901302124350,
    color 0x9538703a23814615a4655649a7876072638a48936912109248150,
    color 0x7249385a23a863798a62146079a8946a897416855601127014320,
    color 0x34a96792856345072a65a3271787349869184a655602115013420,
    color 0x06243a7598578461647389656985704914538172a012203123460,
    color 0xa9935a0435346764a726784145908361575621898712207125340,
    color 0x23720986a136429a4658927364a075486a9867144015103537120,
    color 0x7a234a87623809a93690284161508936745397165612554014320,
    color 0x94308765a80593736218754946aa9678087914a65621125014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2120 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2120] treecertify1060_2120 (by decide +kernel)

private def treecertify1060_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa07849527b623641b87645a781364b9107652a8b6012305135240, (packedPaletteRows 14 0x2b0815820ac044d4022601722098904c4426208909048184b041d8108a20)) [(0x9038556474b347b5b8722b186446b781067a86236012503231540, (packedPaletteRows 15 0x4f002740138409c104e0427011540289405480aa08550127620530429810ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x30629725878464769857493a498560719a83250112503132640, exclude, color 0x7859007b7804359a95453264889b48703b2891b212113432750, exclude, exclude, color 0x71445679a8a0563a809741238954809aa368550212531231640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82479092a5445378576830846996ab60763785921612113032540, (packedPaletteRows 16 0xaa4015021e500b220b882542412091704468211c0c2e0296c40a6085300a94414a02)) [(0x02374a7b91569408b762189574465867035819265612539031240, (packedPaletteRows 17 0x17820aa8054c01e4055140a890544422209510268605c0c060294c40a6085300a94414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7496a538a56390739a140382556a0756a742925121214064730, exclude, color 0x64b9072867402817b1976b43599a7023864a958112334036210, color 0x64a8072b690819a164719a87565a9039874a685212334034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x128a64a77698472ab986398a5b48905679a32b566702113013240, (packedPaletteRows 14 0x701038025a0424c02e440912098811c24020891042b8185b020d804aa20)) [(0xb367989ba7410479946a486b52a48065728ba1696731223023140, (packedPaletteRows 19 0x5e101701074801a202d020e805130079103c80a2240b108088254302a120101466042b0095440aa02))] [exclude, exclude, exclude, exclude, color 0x8492361a73158b5a76a43275a9086574869a256301274024130, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5704157a36869692a147886945067537258169a232103813240, exclude, exclude, color 0x3474928b019b6a8947643b5a746a79298713b561021a3032140, exclude, exclude, exclude, color 0x374889b9870425b29535ba5317b789725149856101432021430, exclude, exclude, color 0x35a76524784068914497a647a9075626a89159a121332032140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5946b2b4a281078749675b3795459607326a911612331035240, (packedPaletteRows 15 0x57002a8815410aa043d00a65011220488834422e180903086203b02158056a02)) [(0x3a48562b4762018bb407549659874907b78b25a11612331035240, (packedPaletteRows 17 0x15c003c041e009aa015480aa085502225011220790134501a210d10468814c11258116c02))] [exclude, exclude, exclude, color 0xa27b4909a615b6485687bb36275701374a59204012334132560, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3075961846b63a523857aab928809b718ab2990152601231650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8a905517438097a9602a41a7820765254967867312314245310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x184a8239596b5467483574a949b78057693a7b287602113013240, (packedPaletteRows 17 0x15a001c040e008aa01148029802ca02a4405120b8601c242e0893042080a5b02298056a20)) [(0x4932aa87576624874238549a1569a0576b1a83577602113013240, (packedPaletteRows 17 0x9c004c045e00a6881340259401480aa209710238483410820297012b6085b02254412a02)), (0x56924108b768344b76371498a6495057693817657021203531240, (packedPaletteRows 17 0xb820ac045d202a810528029010c4222181709088244411260847030a6084300a94414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3451670483a98714b65a2a8354a498205677a9565021203623140, (packedPaletteRows 14 0x27081782089400c882e240d10898605412260897030b6805b102d820ac08)) [(0x68a9b30153a1498b47ba254693ab5420567719383021203625140, (packedPaletteRows 17 0x11c006c1036022ea0114808a043d00965009220b8885c411e205504878214b10298216c08)), (0x5a09368bb952741864198934a54857905671ba567b21203623140, (packedPaletteRows 16 0xae001e402a88154081a0104410e20570c0b8481412220611014880903401d8806c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x89043a8a39a84b71925478379542057651b393b121203725140, exclude, exclude, color 0x5780923ba3429497896134b3765806758a457b4121204571230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1756942b865a0b53263780a9493870784b842a95563211a014230, (packedPaletteRows 15 0x56100701038029a803d202a880f402998044a01a404711098825c04ad880ac08)) [(0x5a42b0568350923a9446ba983198669b018672457a32114015230, (packedPaletteRows 17 0x179005c0445202a8115402b98044a02e2417108b881443012120ed0076203b041d8110c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x317a09886b94365b4219858a7606754b8935696221304541320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x139b408519841a564924a8936a2570657a5782367072103632140, (packedPaletteRows 16 0x3e000e00a290172805910548092211510268244c1126084b03086205b04258112c02)) [(0xb86a207945234a486934a18795186057613726856071203531240, (packedPaletteRows 12 0xbe005e102f04178109c045e00aa440320258604c120e0608c10)), (0x126b837b540529689739406b957a80567a392b755742113013240, (packedPaletteRows 21 0x38081c0145402a804f280691054809a2411110988444412220490c0384824122a0855012a620530419810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x938b06baa94461523489782a6b0765ab1238650141203623140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723a4306a6b864935847145289698b50576b28a79b12301712340, (packedPaletteRows 12 0x5c103e022a900540859101c8092211509088225c10860617012)) [(0xa267930436b7948a8b5a14528948765056752736b012301812340, (packedPaletteRows 13 0xda00ac08560226a00540899801ca01a441310898824c409e1803030)), (0x3729906b4b615438a68484925b582790576b386a6712301512340, (packedPaletteRows 11 0x56081e900f410494054880a405312098824c40ae0851014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6849a6b35a13409a4690941b52480567523769b212351012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74824b96ab908b536105398a39850a7b8254a56312461012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x96ab30267a5134895a17b89164295056746b9a728512304742310, (packedPaletteRows 9 0x138204c011cc02e220710218605c24160617014)) [(0x9b67309847a08523259a84679315656707182495a632114014230, (packedPaletteRows 12 0xba8025202e8817410ba011cc01a500d22069014424220611014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x47238461878057bb581372ba65a26569b53a4a6012314054810, color 0x504a085b76a83646b877352a152976376241886121403132450, exclude, color 0x74349a5a8b201845a08b4579bab75382513ba56131298023140, color 0xa56b4288ba065251647801937a05767342a85b6112334034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x483a78b195629304a7831a36b3168056765a49785621452021430, (packedPaletteRows 13 0x9900bc043d4022900d40279804ca01e2113090b8241410820283012)) [(0x267948b1b73103a99587306b8b9370567a71b6595641224024130, (packedPaletteRows 11 0x16020b004d408aa015480a62409102b86044120e0615012)), (0x3897409a6a829b37a5627638183ba086bb1627895642114014230, (packedPaletteRows 11 0x1e800f04178022a204ca0264417202488104111e0601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x491735b76820849a859815639b856b65147b956021432021430, exclude, color 0x2747968836149056514489647805675389176a8301223523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x049268b7b58109a51939a478279388570748b1625631254024130, (packedPaletteRows 15 0x56081aa0094807a0134c02a4413202689034441a210d104b8601c240a0907030)) [(0x32b740a8a5465998537982618539a0675149678b5612431012430, (packedPaletteRows 13 0x17a007a0815020a8057300a9404c8812280f090682404111e0601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04829a778aa0935682894376753295704798a56131254024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x321958b5462439a47998a462451a706578a931b57071302621340, (packedPaletteRows 12 0x6c205d200a804b300b9405488162401104b84834121a0853014)) [(0x2586743471089b9418459086b96540657a8791636731223023140, (packedPaletteRows 13 0x58082c012d200688174085a0154809e280f12078845440aa0855012)), (0x0ba33783979a5497ba1850a3629b3490725761b95641225021430, (packedPaletteRows 9 0x15a008a400d041a8111280a90134421e180d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0xab53a8271790a689b079a39a8b075672861359b251382032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x30758601456263944537a459749a898a3a1892578912601231640,
    color 0x790a40861469824a3526375963a4559343179a488512107237160,
    color 0x4933597aa5720153671882a0437863906a9a49755611264024130,
    color 0x4127537689a9a356a831608937396a78a27a98155601524024130,
    color 0x026a3748859489377a49921045475560839815276511362021340,
    color 0x237894029857348aa645a549459760657681a9235011203631240,
    color 0x03652a749584795a4669a8357586280672347981a811203123450,
    color 0x839240677a6245a618438a9765748057657183629a11203523140,
    color 0x0643185773a3a108a569497653279358a902846a5691224024130,
    color 0x874340a863909617533a978627853a98092176a45611224024130,
    color 0x9343270a648a1785796a9354562890567a1726587012104542130,
    color 0x4506537a31380597813a4896826970765281549769a1224724130,
    color 0x298643a7a739082637a6043598756135076829476a11214085230,
    color 0x3869845147a27a099a53a0295756807587298a415611432021430,
    color 0x0364385a7852947a4796a062a5798940882671595611a32021430,
    color 0x03643897473a59951689a053278437a64a2591875611225024130,
    color 0x04a34195928a76867239708a976a358067a286516512341031240,
    color 0x976029a6814085864528a04953976067535271967a41332532140,
    color 0x04265983361473199a56839257652a8705659764a812104742130,
    color 0x8447903a7960824aa592397684a766590236587a5612113013240,
    color 0x941947a38373a10968a558a3a3897065775681245621264024130,
    color 0x6438438aa57071586920769875a29906589257315612341012340,
    color 0x67822604a86385587a35a1741a4960576931a7287041203531240,
    color 0x15470869289347a3979a418574856065738759265021203631240,
    color 0x0998a44671436885a73a72542745950767328159a062103532140,
    color 0xa308a24596034a957679238a3a897879024765815612451012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2180 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2180] treecertify1060_2180 (by decide +kernel)

private def treecertify1060_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x09547275a46143a5683b789439b46830b9ab2a7356121b2032140, (packedPaletteRows 12 0xc204d2026804d12088820c3022109104468183c0515810ea20)) [(0x084a3b2816728304974a719635976694873476985612551031420, (packedPaletteRows 17 0x15a000c025d40228117300a9404c882a4057140b8905c442e210d10428245310298106a20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037492bb7848509275a59a59723985708a9b756112431031420, color 0x04b76251ba508a9343a8b485a38375a0238b556712142032140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32b6914a4a80863794b6b87a8a7b2a6b272138a65601341021340, (packedPaletteRows 10 0x1f004f20298904c0c2e024ac4056042b00954404a02)) [(0x4286a17339809ab7a2b5b54985b94958a7319a585601321021340, (packedPaletteRows 16 0x4e00268013040f8022a0415009a600d28069103480a221070c0b80a3c04ad810ea20)), (0x427691873ab03b469b46b497825a9a5267a93b8256013a1021340, (packedPaletteRows 10 0x13010350069010c409e085701476202b0215440aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x127469ab690b34a6a3b48a3b69546794ab25679302112012530, exclude, color 0x365422b89778628a60475ba1457b98ab7582656101336034210, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39271747ab023b8a483979ab84837b6b13a92564012a1021340, exclude, color 0x3bb489a598a24a57b58797a35b2673497813a07102401231450, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x034814b5ba918705654979a8a292984a0978a2415632137012430, (packedPaletteRows 11 0x1d2022500d22068903c442e18170841824340c2d4414a02)) [(0x4269b1a4b7889074a839530639107b93873b58a9602142a135420, (packedPaletteRows 19 0x56081300454808a202d041e404312058880c410620570c08824540c16028f01266203300ad440aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x403976a7a55893985820a657a872052a7483950121463132460, exclude, exclude, exclude, color 0x3a655729b4016692b29035ba07659b187693590421473135420, color 0x249546a386a03956a7557038560984766478978131221021430, color 0x479a784a258901426b93b08b0b58691896b7560521427135420, exclude, exclude, exclude, color 0x352757a894015196a8205576069427a814739604213a1937450, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34a7908297a102682bb648879baa87190641897a5612334034120, (packedPaletteRows 13 0x78083c0125202e820f220690154412e029701256202b0215804aa02)) [(0x719a4209b618b56a450486938a468b9053a285175012332b32140, (packedPaletteRows 11 0x3f001f400f8407c0436012a44110c098242b1025804ca02)), (0x3167b9708266705a450ba6ba56420b785a5921b75421331a31260, (packedPaletteRows 15 0x1e020f0051480998044a012441314098884c4226208504448184302218050a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x589260846aa31599b346568a4b047528a2349b0121301538260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x215b7a919a3635836704654a7b174369839645a75601225024310, (packedPaletteRows 19 0x5e802304058082c0154c0265011220b90144482a2209108a8823c211a090f044080a4302218050a02)) [(0xa35578a9b981264b6320489371a065487628a7457801132425630, (packedPaletteRows 15 0x26082701158043a40350096501110868815c302e10930481821140c15810ea20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4b3827463ab69508987a0786156377096aba2b495612132012430, (packedPaletteRows 11 0x5f00130409804ba205d0226440f08418243410aa0252c40)) [(0xb744982aa39695083785087a156378047a929b455612132012430, (packedPaletteRows 17 0x17c00bc201e082f0117804aa403d0092500922068a04c4826210d0c0182434111a0854c08)), (0x7a9924388474086a63451607357a10a7698b29755612132012430, (packedPaletteRows 11 0x55042a805328069105c40920889042b8095b4021880ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x834b6018a641357b9a0746278ba49380572ba5685651226024310, (packedPaletteRows 10 0x2308074803a013c80a6241508418244c0c118108c02)) [(0x2a57041b63980b359a478b19857b79860384a7955631224024310, (packedPaletteRows 14 0x2b8005808bc0216009a9015440aa0855021a501708418244c0c2d8812c08))] [exclude, exclude, exclude, color 0x02a814381793ab99708651b8387902738952456421554024310, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6954590146362a67385847a5207584318547908172103234160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082b1374a38709671a2ab995b814973a0a3975285641552024310, (packedPaletteRows 11 0x560086a011480b94034882e404d1209884140c120296c08)) [(0x0127b769b98a63376a2409a569b49380783b952a5641552024310, (packedPaletteRows 17 0x158081a800d1006811140279401c881e4057120b8885c4122204908428184404a18806c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x497570585833a78126481b940654786831495a0223103416720, exclude, exclude, exclude, exclude, exclude, color 0x012b67ba8a98791a7029547149a306639752456341552024310, exclude, exclude, exclude, exclude, exclude, color 0x0b71a3892910ba716799478a6a94708294b3a56431362024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03971546b6456803743847b963b79289743a53788921521021560, (packedPaletteRows 9 0x18041a804ca026404310258605c212a0849012)) [(0x0b57253636996704a4377a494381a68a7308a9131921182082640, (packedPaletteRows 13 0x15820ba805d202688174104a042ca016440b20228884c1226088f012)), (0x074795b163a1653b84b62607b387a58a70b3547aa921182082560, (packedPaletteRows 15 0x5e0226a01330049401c80a6281312028884c4226209310258420c12060847012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x487357616781053bb86a0945ab826057839458679521324b24310, (packedPaletteRows 7 0x5e0806880141079102c42060917030)) [(0x31b85b9a846406396458054996a2605787ab9156a921321021340, (packedPaletteRows 13 0x7a005c801e00a2900f402b9405c881e404b1087881443012090f012)), (0x4715386b8b709513a78464755a8260578b38654a9a21324026310, (packedPaletteRows 7 0x6102f004f40239800c882e0857012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4818907b75359125398b49b40754687a5b489a0221103437520, color 0x82490b3357571a9b80a75a9b7a4b03927a54b65131925023410, color 0x8696083795358257657a8456ab96703718496b9121321024350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x830755760a63425897584465b40a8663874baa6121321421350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b448673b9a1787136492957a679043b23a65975621552024310, (packedPaletteRows 13 0x17a003a400d022e600728089105c80922109102a86054111a060d014)) [(0x0a149843b69703378187626587149a76023975845621552024310, (packedPaletteRows 12 0xaa4055042a8115402b9404c5026241311098845c30121091014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2914013857769658b0857a94717389387695456431225024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06481a9810637a978a29517a89647023a758456421552024310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a8216973783b64753265ab598a390527631a7585641841021340, (packedPaletteRows 10 0x30817808aa4015042e811128098603c120a0605012)) [(0x06a2399781837ab73a480925a69798602839752a5641554024310, (packedPaletteRows 14 0x2b40178201a2035040a810d402b9100c502e240710418245c0c1e0289012)), (0x02631779a986b3a7564809b5791895607325987b5641324024310, (packedPaletteRows 10 0x2b04178082a040cc01a4043120388144212a0609012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2743668707a3589a7a2b4564908b6738b1a2656141382021340, color 0x91256853a2847534847786a306745847a816264301201721530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2708364a79a5214a959632a738956047818569470931102426530,
    color 0x03672456a845a4969853890723178478506978256511239021430,
    color 0x025a87434a9839066a7876a294157975032719a55611342021340,
    color 0x9a775308259314686a49592746580719442835710816302142360,
    color 0x26987405a76963184a98271359405647858a17247031102425630,
    color 0x93a6348549a85106270475a82697035a827589365611624024310,
    color 0x2657903aa95386381604758a19747530894738565611226024310,
    color 0x095913488a6476a37a25629424879a805272168a5631351021340,
    color 0x2958a483365703197904758a1656307a8497a5865611229024310,
    color 0x4859a7064139255a396a873675a701683983a4720221204134950,
    color 0x395a747a6081356298870524697a06894492756a5611325024310,
    color 0x38654097843925377a9526a8a47680715a99a8675611342021340,
    color 0x85a710936a4398a5921804754612a4708432957a5671325024310,
    color 0x087913a837a2a158971692a5649640578825473a5641362024310,
    color 0x893503844590766271a4657425997a8502a689375611326024310,
    color 0x54a896076137547a584826376496015878259a630921302132540,
    color 0x38a9787a6047954a5664078524a20583a9257a685611921021340,
    color 0x9a5423473567086465394608a678508579a28a358912112012340,
    color 0x432714a98563520969a37982a275873a5981567a5601841021340,
    color 0x7496802a58348379a753054669539670823985676512112012340,
    color 0x4625687a356031949353067a952a047599784261891227101a430,
    color 0x6435207a75939657468249a893406548792a68514913102812530,
    color 0x2679545838032a45a9970318476076458619584aa432112017530,
    color 0xa320986540847984a396573576179485a4789a615612132012430,
    color 0x1a09683a5801377835a7496281a9378602736a585641224024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2192 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2192] treecertify1060_2192 (by decide +kernel)

private def treecertify1060_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0759724aa18490684914867a39a8b8376a0b32895612231031240, (packedPaletteRows 11 0x3d101e810f402994034882e4049048b8092b0415810ea20)) [(0x0852774961543ab9481490a338a59936705a63575612261031240, (packedPaletteRows 18 0x2f040f5008a40451022821140229805c880a404f14078903c42261089048b8185b0429810ea20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0748a64a2b490681b2ba97493ba69670316a856121332032140, exclude, color 0x073841a64229035b89681175b8985a60a863756421253034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4236b158365b76857409b38292475ab957891b265601143023140, (packedPaletteRows 13 0xf80269104c422a1097048a82254051e0254c10a6041b009d4414a02)) [(0x32769167495b598a2408a376954b7a62b723b5695601143023140, (packedPaletteRows 13 0x174402a08150206601122088900c40aa109504486082302254416a02)), (0x4276a1983a9b67857409835b9b468a792783152a5601143023140, (packedPaletteRows 14 0xb80174402a0434a01a440d202b8a054112e084f01276083b020d8044a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x4123ab47ab076a819384b694ab98a78b9713a56201392032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x439ab5889506238692641aba9b3564755b4895b101231064830, exclude, exclude, exclude, color 0x37a6967545879156582435894a26178134a7904102403236150, color 0x34258463a5678a90a978692358859367a132556101246023140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x72859174b3745032859048566a905648784619a2a631132027130, (packedPaletteRows 15 0x3e00ae90054409a085ca0164053090b8422412260613014b6085b00a54416a02)) [(0x6a47830498b1278a392935165b4056487b29a8644013102625830, (packedPaletteRows 16 0x7d005e00aaa015480aa20550416810f28079103c80ae20530841821140c2e024ec02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01384512b949b986aa52061ba69a0b376245956621435032410, color 0x12894487626a046b990b2b940564788736b94a0323113718620, color 0x0a895577962689a4720a884a5a6809367845164121331037520, color 0xb54a984127b968330795443a05748687ab5427a213112065830, exclude, exclude, exclude, color 0x05349375a4095ba29a3641b56754904169b75b8762113013720, color 0x27508497984303846690135a560654875a7949a131221627830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x492173688362045ba76b54a3895065478b8a51627501132428130, (packedPaletteRows 17 0x13c004c042600a690134409a084d00ae4047120a8845c40aa091704268185300a5440ea02)) [(0x329784b6839b49ab5115a8621850a5489958436b5601623023410, (packedPaletteRows 13 0xfa002a013cc01e500f220790124482e090104476043b00ad4408a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x49315797420b6687b326489647789ba28613756201183032140, exclude, exclude, color 0x15346b9a6509b35723a8a96705748667a825928302112716530, exclude, exclude, exclude, exclude, exclude, color 0x734a3818a6a649875659126504958a2548a7356101223023410, exclude, exclude, exclude, color 0x286918b7a7694581527731b5075489352874b56401332032410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x367045b9a9b150b698a617461787584608945a7b2012332834510, (packedPaletteRows 10 0xf01078026a403500aa500910878424c0c260294c10)) [(0x31896745ba45602a09ba83a79688497a245382966012513234510, (packedPaletteRows 18 0x2b010f5001a40050406810f30099404c881e280f11088823c40ae108101448095b041d8116a02))] [exclude, color 0x07472585ab931a5854a1bb497a3607426ab8718132801247350, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x30654a987aa8027749815681799726109467250112334234a80, exclude, exclude, exclude, exclude, exclude, exclude, color 0x65a45a84710270792683846779485a832576490112332634510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25b8380767a126b46a95a4834a39b075486a8b927013102425130, (packedPaletteRows 16 0x2c104e041690134105a042d008e601122018a04c2412091504298184c052d820cc08)) [(0x3879b92876b6b3256a1a30894ba7106548754692a812152017630, (packedPaletteRows 14 0xf04078080c02450216804f280b8905c44122117104b8812412020892d00))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x084154a6577739656924aa4796370298938a789221135035160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39a7153a87b047b8408659ab24627068362b19575641125023140, (packedPaletteRows 16 0x9e001e020f00534809a204d021a805128069015c48121215048b8182b40218214c02)) [(0x4091937b3642547a8a36b467458a089675826179b621103823140, (packedPaletteRows 16 0x5c01054026600b20298a04c48262111090a84214120a089103058095304258116c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0386764a598902b7b438a94b53429650a276556131128024130, color 0x795130aba92755934b65aab27607828a3b14706421103423150, exclude, color 0x407789183492ab6b46969a4b2605871389b62a0321103623140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x07143a595ab908b8179a2195758b40294b7a556341223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06281745329095a8783a96b7a343956a0a3b16725641152023140, (packedPaletteRows 17 0x17808ac0125201a880d40889404c88224053120b88424242e090f030780a4304298116c02)) [(0x06371b8499a0b5674853a927954a98560321b9565641223023140, (packedPaletteRows 12 0xbc1056011aa00d4806a043ca01e40431201882240c21820ec08)), (0x27948b629940a3543a01571462505748658319b4b061123836920, (packedPaletteRows 13 0xfc002c103d201e880f4085a01548822241111088842c40a60894c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x19665b850583973489289347057486472965a24302112716530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0378a591b5a478536426403794ab38734ab146ba6921152072150, (packedPaletteRows 11 0x5640030097480b9403c80aa240511028484421260911014)) [(0x07679562a83130549786b371b3a8638b67028ab94912251018250, (packedPaletteRows 11 0x5e0226a00f408a94034881a405314098844c412a1215084)), (0x04a715b88a365993562670585493878a903b973a39211b2027150, (packedPaletteRows 13 0x15a004a8025201288094101980548806204f084682434111a0845030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39144736a656a0259808197ab1580a975798a5435621423023410, (packedPaletteRows 9 0x134407a010c881e4057108884234121a088d042)) [(0x8764301598b4a8ba9403b9a1165a9b4082548a965621623023410, (packedPaletteRows 8 0x8c101d401e900f4407a083d009a5007102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07175a4b9636064b3963b2a56b8a70a3b219749221159072160, exclude, color 0x0a9853127ab6764b260b77a557083a1387ba539821126568120, color 0x2697085a48496940813567983549078453b7956131226023410, color 0x0918653a328347945a172b74570438837a4b979221109485320, exclude, exclude, exclude, color 0x078532843476432465037a8587450953971b8b9921126068120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a774163a945019589a86b29566594a028643955631223023410, (packedPaletteRows 16 0xad005e021ea0094408a040c882a404f14078903c441e210f104788134212e0903030)) [(0x0ba41863376294958a70866759889750343875695621452023410, (packedPaletteRows 15 0x568006a007480ba205d022e8043300a9404c882a404312018880c420a084f030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a1239b7428065b8789631876194956709356b425641253023410, (packedPaletteRows 11 0x55202a8815410aa0455009e2217090b84214121e060f012)) [(0x07a21b394280b56a98637187b5649857063589425641253023410, (packedPaletteRows 11 0x56802f04074807a010cc02a5015202188434408a0913030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0a9372944807589b82a74375899870827a53956141352032140, exclude, exclude, color 0x284077b8570653709649856b0b59686a91b85b4131223623170, color 0xa184b5478981479013a42b792086453b2a974b7031723923810, exclude, color 0x062399742805aa817368751a496a7073a654256141253023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x032474a975889023a6a648975983a985a70a76526511132024130,
    color 0x074a39368a7294921568204a475a8a50335198a75611852023140,
    color 0x25a4649398aa3083160718658463074897968a546511225024310,
    color 0x7341a0939a4067a5943158827154953872857a495661226023410,
    color 0x730428a5a7854746238945965480965a1859732a6a11203123740,
    color 0x170948275839836a4a3069a965405648767489a22632112a17830,
    color 0x0328431667996074a885a946a957827a850a85735611923023140,
    color 0x84976359a35760483017692a81505498a9273a485611226023410,
    color 0x3587106a403269857a185345796847650a2954869621243037210,
    color 0x092845a432864a58753a92896373705a663a97585611142023140,
    color 0x38190465a486a842a7972a352a395803526521985671147023140,
    color 0x746a3058835469a94703a19826598a60525794a65611223023410,
    color 0x293468a5849067751409a8a37154a038597583465611226023410,
    color 0x087514393a40a286279854935a86a785089215735641162023140,
    color 0x4093094566585681326749a896787a54115742387a21302132560,
    color 0x049396498a20824728347667a543a8690756a3895611552023140,
    color 0x57496a2534786076a920a7589584a08364936894a412112015670,
    color 0x7537148543aa69928623a08789435a78668917255601142023140,
    color 0x7a579534346a506932062a5498680674924687934312112018750,
    color 0x941a3879638450257a1658a321772498389a45675601625023410,
    color 0x5987280aa744616434a7656a49803617876823519012205153240,
    color 0x92577865aa60249680a1951849306548775814924931142027630,
    color 0x9837657396a42a48430259a12955604871956a788502113713620,
    color 0x180375359a646579809671728199784032934a855641226023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2240 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2240] treecertify1060_2240 (by decide +kernel)

private def treecertify1060_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareSome 0x3a460794835701591b85247a2983b97a120b68a95621534024130 (packedPaletteRows 16 0xae0055202a8117402698034a02e405111078243c10a20611014b8095b202d8212c08) [exclude, exclude, color 0x49634ab863a017807264385b92105968258b956321a54024130, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, color 0x423b97a5411983b3a80743998a57792a758a256021154024130, color 0x6873084857794629413256741b05718456439a0221306931820, exclude, color 0xa146685982302517350418694a027a489748a48251391036250, color 0x4329ba851b79315b0439878a95298a15a58b756031724024130, exclude, exclude, exclude, exclude, exclude, color 0x2390688a7337ba4690397ab97279460b4879256141261021430, color 0x07279a34855076ba2439789a434851909642b56131287024130, exclude, color 0x72891954207a3a63890729a63504768a6a79456431162024130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37490974b20158b586876b5269827184790a5b645621335034120, (packedPaletteRows 13 0x178203c0415101e80532209901444406109504288095310298208c08)) [(0x0146428ba279059376a8b5728579639784073b895621531031420, (packedPaletteRows 16 0xac080d2006821140849804c881a4049120a8885c302e1085048a81854052a0250c10))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa185546a369212b1873268ab547875ab4387580021603735120, color 0x914658a80876956948a201b36540762939b46b5221331031480, exclude, exclude, color 0x014a6567895b56747ab929324779a4103b4a65622133b034120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x377a1bb4659a95b6019728596248760595b7a56221331031420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0548793b3a2954a734652630591866724baab7348921119062750, (packedPaletteRows 12 0xbc40061003008f50049805ca02a404f12098605c24260845012)) [(0x4735b646891a93048a790317a593710a759259685621426021430, (packedPaletteRows 14 0x2ea0154407a015cc00e5007220b8a044482e2217108b88234242a0915042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x237094758964b8349830b67859a8640996b5856131221021430, exclude, color 0x43786489a590729530375a867370a6899a84656121421021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0497b68145362a39a845806239ba82548ba786495631951021430, (packedPaletteRows 14 0x308158200c020d201e8053300a9105c482e2203090682434111e084f012)) [(0x0464789b56338ba997b41085a2935895406258495631221021430, (packedPaletteRows 13 0x17880ac043d402a810d300691034809e280f11078843c41061217084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0973ab9324b6568571869a359885019b769a556421432021430, exclude, exclude, exclude, color 0x0b593738b478529a410a87315b84b1a7a789556421539021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b47b3854110a627a28749337569a957804297a5631152024130, (packedPaletteRows 8 0xbd00560126a011480894034882e404d030)) [(0x0373689a46110395a728a4738743a495870b74895621152024130, (packedPaletteRows 13 0x15880ba0134c02e404d140689034441a210d104a8425c108a0605012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39407ba73624565a372ba18b56806b75427b9561a1432021430, color 0x063768945b1032593846b874b6495870ab48256321152024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43b8245a11059765780387698976397086a793845621124034120, (packedPaletteRows 9 0x17a00b98054a01a4417202289014422a1813084)) [(0x3b2705689946a5795410726aa5972489705648795621331031420, (packedPaletteRows 10 0xf0117500ba200d042a811740229104430061209084)), (0x37a7954611038a258604875389a27b804564956a5621123034120, (packedPaletteRows 13 0x15a00bc022500a6600d280a9104c5026241311098825c212e0897014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x4a2853663179a584782a106789398577a252946a5601431021430,
    color 0x9a4576842796035883641590a765a087693384767a21221031850,
    color 0x472a58713a990345398571866893a2a9785854695601421021430,
    color 0x014896752764690a54a78519635487a84203a2749821331031250,
    color 0x3941759a8342a1658720847a897a54a897572a895601132024130,
    color 0x60855749a1347386348a129387a35628904a54567021201621430,
    color 0x027884a64571389aa545309779a3592786aa95785631124024130,
    color 0x2348874a6752099365605982a7136096541495875611832021430,
    color 0x073a69413379086578198a63a82368297a02a8455641421021430,
    color 0x8095483546839a7173a9123678a6758670a596450a21402126430,
    color 0x089747a8413a36053968153697a98725690654785621421021430,
    color 0x08379647438439a56a9857a389237a2096827a895611421021430,
    color 0x0775649a486853291343a0573a68782a10692a685611524024130,
    color 0x08274a541a5189638992467a8a637190625729685631734024130,
    color 0x0a38614878530a794393176a275a6a2854062a785641621021430,
    color 0x87a24351a692890539787519869327667426547a5601a31021430,
    color 0x3048790931606857843615784943967453056943a921221521680,
    color 0x629434717354a709a328158689a62789462286595601531021430,
    color 0x60978747391152a8860689a534a56a8350753a924921132527160,
    color 0x7a92347148a357a9364350926798a2596878659a5601164024130,
    color 0x24a5054783089a479168972a7318589a4709a7435612312032410,
    color 0x19a89675303764328585301978239904857245865641621021430,
    color 0x827a613593069795382830466783a095827a27895641154024130]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2306] treecertify1060_2306 (by decide +kernel)

private def treecertify1060_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x12983a67b43b384668b7027b83a739149a69b2715640192012430, (packedPaletteRows 11 0x56020a901130079403c212e091704456402b1015820ac08)) [(0x2a543659b360481786797812ab13b8ab869627b45a10432042630, (packedPaletteRows 15 0x16201f02155009a403d042a805328089101c4826180f01456402b1015820ac08)), (0x89774a52b4305126a469618395b968735871379a5620241013240, (packedPaletteRows 12 0x8c4046082e810f28079103444122117048680a34049d900ac40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x87296a6b814392673b3597439a4654764978207150102425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x127b0a593b8754ba69409375a9348859b385972a5642117013240, (packedPaletteRows 11 0xe02070045480390104501a2409090681844052d9010c02)) [(0x1736a4798a304527b985964a4963832a727185935620815013240, (packedPaletteRows 17 0x38087a041500aa600d28069015c48222215108a8814c212e0614c80b6205b042d8116c02)), (0x4677392284a02185ba90ab3519b4a87b1a35b7985615243013240, (packedPaletteRows 17 0x158023a8035201a880d4106a04350082281309008224c0c260290c8076203b041d8106c02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13992467b076a36a7bb3a829ab87949b7827a9465640112012430, (packedPaletteRows 11 0xe020700455003a044480a2085701256202b04158104c02)) [(0x4798369150341ba738ba3285952782657618b5745620164042130, (packedPaletteRows 15 0x26082f020f480ba0854882a241711038844c122e061701496204b042d8110c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x45a97634316764117935ab269867402935476ab015223025410, exclude, exclude, color 0x79833603489b4a549a273825a62576a52b91856610154042130, color 0x944897735264b3a9608519723b57b89675b8265160231021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x204815a6b4337965a5b87a3b14946785746b54288610201721530, (packedPaletteRows 11 0x16800f08058102c0434a00e281310838245c109e060f012)) [(0xb47668a143885a7238540251972a73b5746a42689710231051430, (packedPaletteRows 11 0x5e802f1007820bc0835401e404d12068844412220895012)), (0x496723435890675279581859a4a3478574682a97ba10231061230, (packedPaletteRows 7 0x262026810d22069010c44061215048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x80451648739656598927134273985746a542849310201621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78b327a48a51a6933574015629987a75862315875640142012340, (packedPaletteRows 9 0x17a002a805cc02e501722069011c48060915014)) [(0x0892364a89749586b7592170567b1640914b62785635138012430, (packedPaletteRows 15 0x56202f04154804a2015042a501722019011c481e21150c0284854212e0605014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x759274684a0432916895814465b719236518789310263057240, exclude, color 0x35678979b269a8ab50b6a37465a6b8123ab8998210213013250, exclude, exclude, exclude, exclude, color 0x0a387265477850341b5576b2a3a92840a8364b4126315012870, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86329a54a76b39851476029575246a276295831a5610341012340, (packedPaletteRows 16 0x8c405e1023040f8084a405d101a805330039405c5026240f108b8605c122a0897042)) [(0x823294547b603a851476b7a57582b6279a9583165610341012340, (packedPaletteRows 18 0x231011820ac014d401e810540299801ca02a405314098905c4426211510268225c0c2e0297012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8769a4b943a056b1261583794ab983b76236581a5620541013240, (packedPaletteRows 14 0x2340118808c103d402690034107a043d00aa281512028814c30261097030)) [(0x9437a25b83a78214860563796384526a88a79b615610541013240, (packedPaletteRows 15 0x4e202701155004a405ca00e404f140a89054442a21170c0b8485c211e090f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3974732456a5759013b96891637a95684921756120884014230, exclude, color 0x4894379ba91b12305784a93a757ab2281ab7956120534024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6084593367a8654357276149b85429738123a845a510201721360, (packedPaletteRows 10 0x1b040d808ba0444a022441710898423c1226088f042)) [(0x05a51673b63894b86a46709382457950827348157914223025160, (packedPaletteRows 9 0x15a00bc100cc02a5015202189034301a0909030)), (0x70524633695384268a18975ba9257672a83a4b62b410401721350, (packedPaletteRows 15 0x3e082b010f8028a012c8826280311048844c300e109504898224c109a0283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa70698351730496313b648243b576828b479149014221628730, color 0x279690358368a67106845968a4a753473819a53014221421760, color 0x85343627a34a28bb49157793a117ba4a5178290015402725830, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x421598337a103798927aa8679565a86517a985626510342021340,
    color 0x205a12778a3473859386a6241674954676495a188930102412530,
    color 0x308526a8934659414621a8759a5784a79a7483267610203123450,
    color 0x942343661785a3289783945aa785654767a619820610102524130,
    color 0x80a3a98257a41358679394263a364795467254787910102612530,
    color 0x15a3837a2482465796089435768a936a7971a2866540215013240,
    color 0x406758635812743a5992436829745a79565921377810108326140,
    color 0x45a691827a371997a502463889376258a7162a496530154042130,
    color 0x29783895a74a43798634015a3793a6548697a5866510221021430,
    color 0xa89643a7195294636741025783598547634625a98310213025410,
    color 0x422569aa97403678189372567a589825991a75485630416012430,
    color 0x05a467283452972a9379806137946490591265845618631014230,
    color 0x8042085367956465a72671595763aa783314792a9a14201321450,
    color 0x298476a53a583936a9934618783a2546741a98720710201621530,
    color 0x374a6097382a427559682891a7926a10186573648015403143520,
    color 0x079a852649526318a867438675645519a3248a717510203134260,
    color 0x028a2859867147357936a4286137954674756a81a630102412530,
    color 0x03278a5596494517647283a5a597841a93a489216810203123450,
    color 0x388a45769a5263736924937a957a85476a2698450610102425130,
    color 0x094753946268757a36625a389861aa731357a4198410205129760,
    color 0x63827298a789a39a3502537835761a64947a89515610162012430,
    color 0x182797a65059684738a28495615a493a689265315630172012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2308] treecertify1060_2308 (by decide +kernel)

private def treecertify1060_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x475a0971843278b53984906a758a6b36a01615ab5621245021340, (packedPaletteRows 12 0xbc023d021e8043280a9101c4826121708428244c05260256c80)) [(0x5109634367a84b09a7b8234ab9b920874564ab677921213623510, (packedPaletteRows 13 0xbc005c402e0806901144099803448221811048882104052d8800c10)), (0x074a684351798a3b429a87504bb942978011b57a5631325021340, (packedPaletteRows 14 0x1aa00f408698054a01a280d120688834411a20530c09821440c220254c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x344730159826047b75805a6a6908645765a8359821213a23410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x085b3484913a39751664a07596827a608782456b5621315024310, (packedPaletteRows 16 0xac2045201e8057300b9403c808e20550c0484254120a0895042280a5b202d8814c10)) [(0x394705348196529317a08b7587ab7a50229a58745621314024310, (packedPaletteRows 17 0x15810bc021e009a88134109a0434501a1815090b84234121a088d042a8185b202d8814c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4235543a8796785795a94a946074a2174632889021113023750, color 0x7a200815478436b4395a19755079ab38b5417b9261823137820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3458457978306a909a72889260a895978a54316221113035420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14798a47b0526ab97220358aa8764038b385a9475623115013420, (packedPaletteRows 9 0x178201c012520226017220390144481a108d014)) [(0xa3895088523796765b6517494650961481496283b021203431250, (packedPaletteRows 11 0x57002b080f820ac0856012b004f22019013b102d8216c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7529372730845ba659b631a968a470a49b26545836112012730, exclude, color 0x13592474786897b6098ba26ab46397487695356023115013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08372651354753a8b49356902797648960aab8946921112072850, (packedPaletteRows 7 0x5e080e4057120488224111e084b030)) [(0x085795613b8657b474b326907a43a384901b1a94a921632021570, (packedPaletteRows 15 0x45400690114408a08250226600b28059102c809e240d0c0682434108a0617012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0486711364a58b764797a98794984561b5a942951222a081670, exclude, color 0x3a7489963a965675a107389548086475285a48a412221071630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7837989459386a24a56078467b5a109179682a5621342021340, (packedPaletteRows 15 0x5e012a810340239803c8806405710438813424221093048b822340c1a0283012)) [(0x07a3964b53748b5637b8801628719380762187355641225021340, (packedPaletteRows 15 0x56802f1013500998054a02a440d20298a04c4826221310248605c242e1089048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06376895748033719a518289493870823945756141225024310, color 0x5983063727654695aa7588590a9683769a831b0121702321650, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80a5b86397b93a5b791754824657401ba23187496021302421350, (packedPaletteRows 13 0x15a008c1046012ea015300394054882a404b120b8885c40a6090f044)) [(0xb05698ba5733a98a7517548246574018a23187496921302421350, (packedPaletteRows 13 0x178808c105e042f00978029a80552026601528038a04c4826208f044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb6230a178308521567584b629568a6b104675893a712374034120, (packedPaletteRows 10 0x2f4017840bc102600a6810910258483c210e090b014)) [(0x351949278048a596ab65a0b8b49208671a81b5298a21335031240, (packedPaletteRows 10 0xf004d410ba0424c006500912048883c242e090d012)), (0x95140486a703a8b69138952a4658a9510a3857242512263034160, (packedPaletteRows 12 0x7c205e0827004f440aa015c8806405712078603c121e0887030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0376456b4bab59793a0544655869072751836a9112223036140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x63a71424865a592973a6879a89473148a691550021605137420, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x218a47679633054a6a597a424969581768327a915601382021340,
    color 0x097a557861421a094948267a38479856053684716a12331038520,
    color 0x94a8675a76189532a4213a9575150847665891271403142026830,
    color 0x93258461478078932a35601a58456730a598932756a1642021340,
    color 0x0458a93943673a01a88216a9268375890698a4275611254024310,
    color 0x284837693039867a39a5207646590a871671a5285611542021340,
    color 0x073558a9362831a7191840762a53974a59468a725641296024310,
    color 0x20530873a59982646785867419465a4967596a327511302421380,
    color 0x463895a7a8613709a517609418502658787493655921324024310,
    color 0x97788a435160a43924a62048498105867a3897215661352021340,
    color 0xa0179855376638759682541a465680a973418a790921302421350,
    color 0x094686a327549634755a71866389805a321a9734a712201541960,
    color 0x2534a5a2613468697896857146587419aa8953727001302192360,
    color 0x8638594235760238749895704243707694346798a912115015620,
    color 0x753746a98a164307a349128547245758a89123a65601296021340,
    color 0xa29774a48533480a2945961786715879a63719285601352021340,
    color 0x655897323a1803a798461097391074853a4876957912226056810,
    color 0x867494218599063985403726a2507648553768496521113037820,
    color 0x4765914293087a23780a35868a6a406577958a145612923034120,
    color 0x82a4813563075a27a678904596809786a65a73915641325021340,
    color 0x32a8413692053897a50879a272969047585967a45641318024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2312] treecertify1060_2312 (by decide +kernel)

private def treecertify1060_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x93ab2b84b26034686875793b156378495a6a74925610152012430, (packedPaletteRows 12 0x9c404e08270109280a8813c24060901044780a540489900ac08)) [(0x327808678541463a49b79b36b53a8a0b658645ba5612172012430, (packedPaletteRows 15 0x1e082f01158042a404d040a805122008a0244826120f08418244c0526024ec08)), (0x43ba86b138559206b29320947594a065478679459a81132428630, (packedPaletteRows 14 0x1f01018045a201d022a6003280a9103c4206181703028095b202d880ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x266415378401637b69724b34970874567b2954aa10132982130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x153a826267b34018b99b547264507546845817936980123437120, (packedPaletteRows 13 0x38809a0854c02a5015202b8904442261213014a6405310298114c02)) [(0x142b358a78998ab269273a7a92606745859b7a368350113017520, (packedPaletteRows 14 0x1380038081c011d401288094104a042500aa5007120a84204110a0616c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63879b89b640ab69a27412a7057468176a834a3220113418620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb6427a7202546815834a148368349a7a3b682341302170b7610, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4567a39372a0188947629ab748605647812865949810132a25130, (packedPaletteRows 15 0x26102f010b4805a082d0222440f202a88454412a204d090b824340c2d8816c02)) [(0x32a903b85a7b5969a4b87571983407b8a1b76a495642112012430, (packedPaletteRows 10 0xf04054802a014cc002280d120a86054121a0614c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7998a52641552a46483465290564871386975a8310123036120, exclude, color 0x74b027096a5567b40636b953a074b515264789a332112512730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63948471386420155ba32971b576807546872b95a810231527430, (packedPaletteRows 10 0x27400d8203a0444c026501322088904440ae0909042)) [(0x8b2993473a842016546aa6173a8b70764586a8921610231728430, (packedPaletteRows 12 0x5c104d402e9009440ba082c8816241310898822410960615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6759989783365a5733418823690854762a785b4410221021730, color 0x48363b392501786a8741675724a59758a273856250146012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2491786a728b9746384a1a566280459a28a629175630137012430, (packedPaletteRows 13 0x178404a405d1012805528099105c500e24170c0b82404112e0851012)) [(0x96b72485b79145388359493b7ba0854673184795a520123017820, (packedPaletteRows 10 0x27008d5006a4035040e805720228900c12020889030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8945b169390482568635b5a6076458a3b591446120123837120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a53297723935b486bb46989734056478975b4a26460112012530, (packedPaletteRows 14 0x701038022a8055202a82114085940248822210f09088240411260857014)) [(0x98567b9329a428ab731579b3786056478276b59a6a10231015230, (packedPaletteRows 13 0x138089c021d2022804b280290124502a240904808222410860603012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x297718393154a35627954a96056478718a425a6803142528130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28a46913705a7943655b87987a3763a811759863b910225021640, (packedPaletteRows 11 0x56800b01058026a801ca02a441520248902c24020889030)) [(0x75431696ab47a99b1338b4264730a43868236b19a81022b026170, (packedPaletteRows 12 0x7d003e0816a00b4405a082d0216804928049010c41222041044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x7895a662a75437515b6563b40b7a64326a1b7a4210231031250, exclude, exclude, exclude, color 0xa746b657ab34375354662ba9069748294b76195110225021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2637195a67407a854634855987685a147485931a9a10223023160,
    color 0x206439681598239a74347874a395084766975a42a715102825130,
    color 0x29347a5a978416833869826567835056479a529756101a2012430,
    color 0x85a46753527039466a7389176929084564186375a922113018420,
    color 0x28393258a1a497957a6798a758604768a719a4535640123013420,
    color 0x028a457a9839044659973a713a5a4587019567a86532112012430,
    color 0x2aa8930738241026365a0951854696054789485a5714231618230,
    color 0x54920858a57396217316279a84a6074584638975a711243038610,
    color 0x381746a56a8043579a47988913aa19487724581a6520562012430,
    color 0x23940736a575a387593486a984250648746a85927811201624530,
    color 0x70258a3974397834656547a876206935852384699a11201421370,
    color 0x729a41395213a7a639346764a3950746889571424805102625130,
    color 0x26736a882750481645929513a7935587396465373910124047820,
    color 0x257934848739360564598367179586975a1867495602112012430,
    color 0x9336a2842a5057685a97759865468379a278a9368910112012350,
    color 0x584a361793896075646a452578a075189a2459138410223923160,
    color 0xa4517391a98017364a485993586056487876a5926920132725130,
    color 0x629441a3729534573678693698708756383759a2a510412028410,
    color 0xa3284952634018798565a3826a7067458584a6974a10123936120,
    color 0x4a367839509547973513286578aa4968778492155620162012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2320] treecertify1060_2320 (by decide +kernel)

private def treecertify1060_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x9ab184535175890b46073645b287a763819279686431224023150, (packedPaletteRows 16 0xae004e20030213808aa805520168815410aa0144c02e210b04878220405159016c10)) [(0x076b85a5349a78463625907a94a72689104416931921215025670, (packedPaletteRows 14 0x2b0811300b9401c88222211108888154302a089504236405b102d8214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x2571476534b674630a9159416a7a3b46ab59486031225023710, exclude, exclude, exclude, exclude, color 0x75a54719688670b460489352699037162184768331224023150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3502087b9764254687341569758a5971618653b99b41203163240, (packedPaletteRows 14 0x2b009748029010441221215084a8223c10a20611014a6205304298114c02)) [(0x365527414b81074690b8a5892a506984274986a1a721331032450, (packedPaletteRows 20 0xbc201e020f004d4806a2035041a810b30079015c500a20570c098485c122e089704298183c04a18816c10)), (0x3195b479505867466028152a75978064b846b217a721331032450, (packedPaletteRows 14 0x1b02078083c015d40124411202b8a05c42261213084b6204b0429810cc02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7560817939ba3646264185a4698895247347295812301241360, (packedPaletteRows 8 0xac0406012ea017480ba085d021e4415108)) [(0x79596082a57a87364616428584a9505a14734719b021302142360, (packedPaletteRows 9 0xf8086a804d2026881140859801c809a2115042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x58430a26594a77810963a6827907846595487a9312321615420, exclude, exclude, color 0x364a58521093a89970461267980874655367a49712321a15320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0198893a45642b677425708aba937b906692a4835631812023410, (packedPaletteRows 10 0x2b10034804a2035009e4411108a8601c21120885030)) [(0x35b94952576701288a6740a2a6904ab6998a47511621331034520, (packedPaletteRows 12 0xbd001e009a8217300294044882e404910878243c111a060d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4179455a8b5619aa0562bb972ba947387429167021331032450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x087a9b8314b8724729015a693a74086875b2356431662023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08744a6957ba8b96b91082629b729840737485295631553023410, (packedPaletteRows 12 0xac2035021e600f22048a01c40aa1803090a82454112a0857030)) [(0x0b744653589a87918a1a799218529740867983455631523023410, (packedPaletteRows 13 0x158404a805d202a8817408ba013c881a40550c0a82454111a084d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9775803a0896b4634856219a8576492435a76a6101223423710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38149a77918b044606943552486a0b69828653176571223023140, (packedPaletteRows 11 0x560116811330058844c40ae180f084582454112e0855014)) [(0x0682374a539201ba98ab47479a819587073518925641253023140, (packedPaletteRows 13 0x158806a8035201a820d4086a0144881e4047110a86054210a0913030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a9a6837156647240898435a0674852856a4141103231725630, exclude, exclude, color 0xa5b048397324920b9a83475695ab07b82719389112342075140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32741488a98a0746079645b97a4a092586a897215b12331031240, (packedPaletteRows 10 0xf0107802ba0435009e441710898605c121a0855014)) [(0x32a4149786085b4607984596574850a2659ab671b812331031240, (packedPaletteRows 12 0xad001e020f004d4402a0154c01e5015220590134301e1093048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9524a77556b461a7645a3457674890362a14880012331931250, exclude, exclude, exclude, exclude, exclude, exclude, color 0x41729594035a87a08b5b5871a8054789734b256321b92032410, exclude, color 0x543967319081509175626745a05978975836478842321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x265104889356a446370a659a865589a14731a598a401223923160,
    color 0x380757962959a527461946a5a5386760813463870821204143250,
    color 0x01a237994687954a872035a896225a706634a5895641813023410,
    color 0x5804097a3a26484619a3456348736a19878532169721205153240,
    color 0x2653898a78706146a673457a3941473a0391a4585001225423160,
    color 0x73140953a176084546967a8529a878576a028613a851223023140,
    color 0x0548975846a7280569239a75a693789a0a9273485611412023410,
    color 0x2660398143779156458756a78648509a453714899a01223423160,
    color 0x05477a38479201652315691a367389a50a92648756914a2023410,
    color 0x902489a37652144138745aa785901768252a83767a16503623140,
    color 0x85749679149a05a60a6437924a7107865237a6195631223023140,
    color 0x80679455312452a97436518aa4938280439a98640912601361250,
    color 0x1695548837a78594463a9065a287669a72937a186401223023150,
    color 0x458763993622095a7a562049a84084537348576aa912116018320,
    color 0x3a76a6997546417a45483628945150687527839a8901223023140,
    color 0xa3583908a6754146670845927a81465a9291a5637501223423180,
    color 0x8725064577349a4634186569a759052675623189a812301931240,
    color 0x8953867151569846340a95a25479604a823a17467801223423150,
    color 0x8239613a9905787aa820792764a09a51665178235641843023140]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2336] treecertify1060_2336 (by decide +kernel)

private def treecertify1060_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x34581349ba57912865640287578a6067485a6859ba10132764130, (packedPaletteRows 11 0x1e200b04078084a042500a6500f0c098423c10aa0244c80)) [(0x3b569ab183972a2b588201694a631065487596baa910132826530, (packedPaletteRows 15 0x1e081301174807a205d0412810910898823c3012090b04288092b2011820ec08)), (0x5947a3467b9261b8654201873b789067485826791910132824630, (packedPaletteRows 16 0x5e002e200f0113500a9805c882a2415110a88454412a205703048095320298208c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723a6789483395b205146782b9718376949675185610524014320, (packedPaletteRows 15 0x152012804d300994054809a240d10888241c10ae060101446405304298106c02)) [(0x8ba97364395a2862051467378a9128a69246a9185610534014230, (packedPaletteRows 16 0xbe003d40129017440ba085d022e804f30029013c411e2041014964053041d8108c02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2485b686a1977b623401899724b06748583b4a67a910123734620, (packedPaletteRows 12 0x3a082cc016440b202b8884c422e208304818211c0c158106c02)) [(0x5298165b573668b33204794b8950674859176b48a730112482630, (packedPaletteRows 16 0x5c1026021700455002a401500a64043108b8605c242e108f04898215304298114c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x09987a3b4677a6b23418959a670485b832596ab112203863710, exclude, color 0x2975193574ba7603845b7a4515069a9a45317a40162236231b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6329157b3959ba58a38204174ba95076485ab8297510231821630, (packedPaletteRows 11 0x36801b100d8204c041d022a2051090b8422412260895012)) [(0x9b3519787a9a5656a37304186278308547624a894a10221821530, (packedPaletteRows 14 0x2704138089c025d402e9017440ba0835020e500d108a82454111e060f012)), (0xba954685a96653783a140379328740754862a9788910221421530, (packedPaletteRows 16 0xbd005e202f04178103c045e012a88154103a043c8812240311048810c241a090d042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85b6194a58297b738b34a2792740754864b378256a10213035810, (packedPaletteRows 9 0x9402a9400c4826181508498244c11260841014)) [(0x37a4427894618a62b8ba96752b60795b198b1a745610a28014320, (packedPaletteRows 12 0x3d001e200f04178103c021e00a6404910848824424260841014)), (0x65a58b41a869324381340279765075486286b975b210213936810, (packedPaletteRows 9 0xb480a98054880a404f10898604c12260887012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x197a874b9a66353b5a4379a589406547827496a55420112012630, (packedPaletteRows 15 0x1e08070103802ba403510226017280391044480a20570c0b8485c21120601014)) [(0x2479b853a789a21763625a839a5056478a8527195610231018730, (packedPaletteRows 18 0xb01095003a402510128109402b9805480ae2417110b8845c412e20530c068484c1102028d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x059517a2b3a74375843b56a6b95680947b7934617912201631250, (packedPaletteRows 14 0x2b01178028a0814a0124411110688244241a108704838225c10a20611012)) [(0x2b6518a945474375047b867864a36958a875b261a910221061540, (packedPaletteRows 12 0x2c045d102e811328089013c420e20930c098481c210e0881014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x35676b4829b4609637a8a41b14987b7238ba4a7210213043260, color 0x49526863378816a065b4958416b941583b942ab120312052360, exclude, exclude, exclude, color 0x748b27186b45360145835b645684078142759ab032231617230, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x672a2038356437a459916a2339871506487794680815102412530,
    color 0x1874a4532567985393a2764926a0674585a378646820113014520,
    color 0x431559634976789367045a2a87502a713a6281398910624a24150,
    color 0x2039a857134697367485326a937507486165792aa841102625130,
    color 0x73250a3967a4953964a1693568573506487475688a12201417230,
    color 0x87694583687039a41923901627570648595423675a11243027810,
    color 0x239a7036185347874a8436a9786506487465712a0415201621530,
    color 0x7480389689a3163a43601929347056487921576a5aa1221724830,
    color 0x250657439a653476810975798a39a8674674819a4810221a21650,
    color 0x621a37395346a479417a238936750748627584199805102612530,
    color 0x263571a8436459a2180984a693a285861a3473656a10924053120,
    color 0x471a3297386892658a01a659a834659a894528175620137014230,
    color 0x97752a4a283435539884697a456083975395a7826a10112012340,
    color 0x6295a98295338673a603751834506547881a67425740112412630,
    color 0x76a83199a356576403968542a7887519a29418a75410223023160,
    color 0x73573a846287649746253aa564308654782541699a10112025830,
    color 0x6397482a93262678a89274148a907648549561737150113035620,
    color 0x56a846a5872182732401791567907548698716454130132926830]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2368] treecertify1060_2368 (by decide +kernel)

private def treecertify1060_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x46b95283784015468973207b56a79180279796b85632435012430, (packedPaletteRows 6 0x266017280b91054422a0903014)) [(0x4a9256b378418706897370285bb950142b66b7a15632538012430, (packedPaletteRows 10 0x130809820aa8055200688154109940144206090f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0ba5766b2a9ab83798328a0958b613280797656312615012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a640ba924b3b95a14768265ba29709756b258195613341012340, (packedPaletteRows 10 0x1f101540299401c501221070c088480411220601014)) [(0x06b2438385975a6419759078a397b87b201479865621435012430, (packedPaletteRows 9 0x158086a4035020a6017280b91014420a2053014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x04758a8a4b4b7187660323b72a973608ab46756213551013420, exclude, color 0x2805a8231493695485b963689a07645865a82b9431102612430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x068473274ab109b596389567a349b29a37097b6a5621145013240, (packedPaletteRows 11 0x5e082b010d40889803ca022440912028420c122e0607012)) [(0x0b2475aa4266989238784396317658907a51927a5635114014230, (packedPaletteRows 12 0xac4006042ea015480ba085d022e8053220488134111a084f030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06b253457467929457a740367381a18a405856313912286081270, (packedPaletteRows 11 0x56042a8217300b9404c8816181509048242410a60615012)) [(0x0b725439a467a2539767903434a1918940a83651a912286081270, (packedPaletteRows 11 0x5d402e880d410ba0445009e500b22068481c1212084b030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25b3565b91478397ab4329757a3490874568926aa901102412830, (packedPaletteRows 10 0xb100d4805a042d008e600d28038900c12120609012)) [(0x0a827746a65298b958315097487b1975206196785632143013240, (packedPaletteRows 12 0xbc1055102a8209408aa015c880a2409108384834122e0607012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x736a85293485290aa9017465891374075182a6896514236014230,
    color 0x3a92a562360845785997208a15637048796847a55641132012430,
    color 0x2373a74269a5038657106253a9851086a79598476541182012430,
    color 0x25a47297483031869a538076516845919025aa725631647012340,
    color 0x235068981623574997616a42539a2705468457a9a418213038710,
    color 0x82a30792a961356865749a735438a065478762959741102812630,
    color 0x05416958a63271a86323a8547984a57048692a476431102725130,
    color 0x453073437268a4a9566291535a7838096579a5787811402621430,
    color 0xa066982a31358797a3394a565437a085467784924521102712830,
    color 0x796246a32a447259a879853064914783869158a75603115013240,
    color 0x7408364361525097a961403a9887a5804679a5466712213923510,
    color 0x216928a45a7a39463857753689637170958756895604412012430,
    color 0x877063538542498a6463a975a567140195894a615912203123470,
    color 0x2a43687953849a69a2120475739a157048687529a401132517830,
    color 0x0956384577469337952a374185712a8061994a58401620312a670,
    color 0x74aa835875730a983710236543691065487854696a21142012830,
    color 0x3043825a7907284765785a616347a8a9360a86135612241013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2562] treecertify1060_2562 (by decide +kernel)

private def treecertify1060_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x086380915672657345a97186ba2485769a273a959b12301a21380, (packedPaletteRows 9 0x79000c025d021a4057108a8485c120a0849030)) [(0x1a7839b68720245a9a4037b539847270398b32895654115013240, (packedPaletteRows 12 0x1c0435202a8215408898034a01e4051120686024241a1097042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7a34a74b59503b9903b711376809521a6527456212664014230, exclude, color 0x57b4a3b537a5846182765867a220876b683ba9a012301621350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4ab27b3687a7560416802ab59520385a739574865612416013420, (packedPaletteRows 7 0x45040e805720298843c12220607012)) [(0x86b24897934475089a107365a5b03751935176985621426013420, (packedPaletteRows 8 0x8c0235102e6017280390114482a0909042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x780b9a5752813b82ab34937a90467548a3597a3141302524810, color 0x093aa865678037685942a172b154a0391485656242316014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x063473ba39728b057a982515829b958a0815a93b5642114014320 (packedPaletteRows 12 0xac405e011aa00d4802a2035021a8051202488154242e108f030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1376b04662493b548578793a082756598647ba5203114718230, color 0x780a625b19238a20b912896a35940a91375b656443651014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18a30587532ba69b0472b629478476a0868b74355623115014320, (packedPaletteRows 12 0x1c040e00a2900d40269014c480e208f0c048425c122e0893030)) [(0x3ab75b847890929318405a693a8204ba784752695612531014230, (packedPaletteRows 12 0x3c4055201a8115402798024a02e404f14078903442060603012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x08325b29ba798a7a6581b8a56703b194a581b56431924014320, exclude, color 0x189b3495702a820658b95876086b9a6b1938456432514014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a6738374671579532a4bba84919062824a1b868b12403623170, (packedPaletteRows 12 0x5c082d042e8113402a940344816220d108b8242c0c16028b012)) [(0x70250b63786974a8624153437959b46371864329b915201321850, (packedPaletteRows 9 0x98087c012d4022881512088604c2122088d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x63969a10745b10b538a728535a0b892845a61a5813221029630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4710835876092bb781b496a965797625028469155632134014230, (packedPaletteRows 11 0x26202b010f410aa041500ae241510868605412220611014)) [(0x17a0263b4389b2b5201896825969b680445683175649351014320, (packedPaletteRows 8 0x7a403d100a820f408a98034a02a4045030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa7907a64221358483642a76584980964553641789812103536120,
    color 0x03935a268412a76787a0321a768789405958a4615624193013420,
    color 0x074783926a85142364398651a465885046726a949a13201517230,
    color 0x17806372453a32869a50a276a9578590439654786542116014320,
    color 0x7140863a93794528150a566389a8a760335794685622415013420,
    color 0x0aa654973868399784902a17526398a054138a565622114014320,
    color 0x0a546093725784a53281599857689a63771423966714201321450,
    color 0x1784a429628607a90917385a46370289a96875146533551014230,
    color 0x45a5026938507394388694256471578362064a872912119076350,
    color 0x716926837822540a8543579aa9346a69818a53765604217013240,
    color 0x284034a74a5875266990382a67aa568073a785465612113013420,
    color 0x28a75493274136059a58676492847689189163745601325014320,
    color 0x28643a979683853215704682976976318a4135795601524014320,
    color 0x046369557253147a8a7439a268958067149a27869013204126530,
    color 0x34890967a602315a27083975869087456a2694854913142527130,
    color 0x7324894622036a65079a3145a988a0514a8517965613256014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2592] treecertify1060_2592 (by decide +kernel)

private def treecertify1060_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x27913b8b60b49389b7a830163795640697b674595614221021430, (packedPaletteRows 10 0x2b02058087a403d041a4055110a848540c2a0295012)) [(0x08b3529a917408547896a7417354628a5b04a6926912651012870, (packedPaletteRows 13 0x75007a041cc02e440920238a01c480e220710438815430260613014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x84504a376256b8797384a145687a96402b376a5012213613280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a5095629143878372908456b7a45a807387419a6a21123035120, (packedPaletteRows 9 0x1548089102c80ae2109084b8244c0c260287012)) [(0x0b8475a37219349ab878a9545ba150683a3892516942207317240, (packedPaletteRows 6 0x2e9017440ba085d0092600f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0586249754884721390a5b514a950775b41a8a9321123073420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28a0516355b6944ab3187969ab178460396b8a35b301225928410, (packedPaletteRows 11 0x26080b010f8042c011d2022810130049103c411e0883030)) [(0x7b51389366250a24a6a475457a306547881a67429a08112428630, (packedPaletteRows 10 0x1f04175003a405d102e811740259010c420e1215014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14a05b6379265649279a48892356845307369845b402117817620, (packedPaletteRows 13 0x38081c011d20128101300591054809e20530c038484412260885030)) [(0x6a79b7436517b4850738462546818056982163454901223523170, (packedPaletteRows 12 0x9a8055202a82154088a014cc01e441314098904c42262057030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x794ab3756234b8948416526941812867923b85970501305621340 (packedPaletteRows 15 0x3e081f01134805a2045042a6005202a8a054482a2215108a8825440a21217030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x803b7692a436a3726351b53ba6456870b2857a7104281521430, color 0x54133772a5498266798536930376918419a62a9201408621450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x034828aa175942766790352369879360a9a537645615124043120,
    color 0x24731a898a7605469508391a8a9635046879a7466513221021430,
    color 0xa4408796821369956137941a6a580547673682455912203a38210,
    color 0x27615903556a344a363a79a817970468194678158901225427630,
    color 0x296783037a15473a53a946a654380564194156871501227429830,
    color 0x05894a52976437486341594a37571063856912a7a812209631240,
    color 0xa20968435087648a20a76543756570a98768a2139811342532140,
    color 0x94703a536a027426a948365787546652780768595a12113013240,
    color 0x23195043558674a796794a658193a872346832916402106713250,
    color 0x3842506a693781765a6a974354604975159471288712203134260,
    color 0x789824629a4357678a63a931a9845089719247685603112012430,
    color 0x46a5a383590726566810497389109478a24917a58512236014230,
    color 0x681347959501934640286a793a40654878a45169a527132027130,
    color 0x4388a35a79067a390963a89176360498718a67425624112012430,
    color 0x9895a365a234a7567241586594714078623187694801302721350]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2688 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2688] treecertify1060_2688 (by decide +kernel)

private def treecertify1060_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa8b23369510482936469a081746a908645752b644b17231017230, (packedPaletteRows 10 0x2b1015840ac1056011e811728099104c4816204b012)) [(0x43960ba82269a5596b15783aab6930854768a2b97013201518230, (packedPaletteRows 12 0x2c202608130209808ba40550226501120268815c242e1083030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0842a923b39457ba946790537ba15740ba4589625613612012430 (packedPaletteRows 11 0x5e080aa0114808a2045042a404d11068484c210e0915012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, color 0x52653745a0672498a0472867988106956783a9812331a015320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x01628946241708b879a671793a285739037a94685623451013420 (packedPaletteRows 9 0x178209a400d009a44051209848540c2a0287012) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, color 0x48a421650357a3761537a968750468b8a452696102213784210, color 0x3803789309bb57aa7424975894ba70175a43856212851014320, exclude, color 0xb35397a9608786b631a82ba306845721a96b89a105221821530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a67934b89b72873412a6b19752850967b7534195632154014320 (packedPaletteRows 12 0xc085e00aa9009410aa0455009a440d20288821c21220891014) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x0a9b433b6726a15a0794a569645a0b83974a656219321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa58742b350844375049176b86376795b81985b639b10221361540 (packedPaletteRows 14 0x2b0815820ac0856021b00958027a805d0222500922078811c300e0881014) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x235a93978014628a4398a06174659608457592844617231017230,
    color 0x58a098359247314a8639047125a60748576358929711263425810,
    color 0x0986a954a41278a894a0272758974560913679a85632163013420,
    color 0x6572497a6901429503285aa8792506487149a7568a31143037120,
    color 0x904092525a473476637a4557489a8796176825398a11203631240,
    color 0x02a26847834a348a59703617a894a6908814926a6593112012430,
    color 0x09a65546348279378a2581799673180913a374567312405186420,
    color 0x816a745672450979859348a63894a926717293855602a15013240,
    color 0x378522a8468043943a42a756465738690a6953780510112612340,
    color 0x3a670a76524539937429354695a0564785879a168912103416720,
    color 0x5639783a97a05664679a45a2364493780248a1930510225423160,
    color 0xa33708a7945196a3692138179a3056487418796a5024102627430,
    color 0x952a047526938435473851398140a468968a4712701620512a630,
    color 0x967245a702a8158308149287a59490357a1479355632661014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 2816] treecertify1060_2816 (by decide +kernel)

private def treecertify1060_3074 (α : Type) (reject color : Nat → α)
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
    color 0x1a260474783085363495897256a9195a270768a15623148012340,
    color 0x82304863725a0976417592a66a49572a9859a3175615341012340,
    color 0x324859a7639265186390a4876987a570486a72454a01231519230,
    color 0x9633258654069854a70874a9174658a047574a32a521312012390,
    color 0x2797295866390a843610a839a8495065487584264a31241017230,
    color 0x235027479a6a453847899086456a187539a87a625613612012340,
    color 0x54720357342369a16497856193a4808954291874a912106862730,
    color 0x238479a8472135067598a2519a467625a98a53875601341012340,
    color 0x80443697615250788a904832679135804673659aa912312724510,
    color 0x874a903163556893873741a5657430854765a8424021201621830,
    color 0x85a2360a4704594561970823689a304958637465a912712372410,
    color 0x36460a6731043857a483095195a87087456485977a21221516430,
    color 0x4049a792828576972530765865831a28301862a95613649013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 3074] treecertify1060_3074 (by decide +kernel)

private def treecertify1060_3080 (α : Type) (reject color : Nat → α)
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
    color 0x8560734a3924059731769a8598a7a258024a85176512431012430,
    color 0x08748a9728647aa9456a5392326930487157a6985621615013420,
    color 0x459609836a27542a4181a3597a1084736358a7929716502326410,
    color 0x654061269894174a8973945138a07546898a3752a521302732610,
    color 0x9482043738205376546936a59768aa7654075a928912119012430,
    color 0x72a4267893531a069835158a76a879a5267513895604146012340,
    color 0x34a2368684314507a5979a58798874a9691a75635602125013420,
    color 0x42685196a75075498a596017a7890286a34876127812331032450,
    color 0x862453a274569878423a2796982140678a3786455601513013420,
    color 0xa482053498574364580687a379a97a502536a1943912116062580,
    color 0x6857957a24092834a5293068a4608645773568a49612113037520,
    color 0x94086345a05176798381a976a296759801829a455623431012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 3080] treecertify1060_3080 (by decide +kernel)

private def treecertify1060_3088 (α : Type) (reject color : Nat → α)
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
    color 0x18709632854a59529772a8a698240a36993a64856534115014320,
    color 0x0817593353a764269a9468a4389480721596218a6712506421530,
    color 0x073498a964710365871653a97852857609154a8756324a1012430,
    color 0x95378093a7226315a48584916582909a185563474012607167320,
    color 0x8654a23729a1359894162057a748676a9396857a5601342012340,
    color 0x03770898a56234199456a57864558a16465783a14612302127390,
    color 0x38259a02a9508576644375a48696714a993172487610213483250,
    color 0x7a968a423479754a8230678529617594894863155601623013420,
    color 0x7a956084725613835a9354675490a964734917864012102327150,
    color 0x956083a7923a414839635a74569057468a9615748012102425130,
    color 0x42a78a2698094317460378653977804a694875625631552012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3088 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 3088] treecertify1060_3088 (by decide +kernel)

private def treecertify1060_3136 (α : Type) (reject color : Nat → α)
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
    color 0x4a8650136345869727934a793a80197689a648715012402721630,
    color 0x8242a69a3a8273650789414576390786a1a574965631251014230,
    color 0x864560a3a69971758127385a4952808975175364a012403143620,
    color 0x869374a739225a9a16147068a83978469456829a5601235014230,
    color 0x20976a59a5343658718270466456497853586279a710312482310,
    color 0x2697394a28730618526547954874765898473a515601321014320,
    color 0x80356193a786a564493065a268498347a245a7987510225423160,
    color 0x6069a1475356a58784903652a6873849a29873a14810221321760,
    color 0x767039382a4735498936515498306548718697244021201516230,
    color 0x20365693897aa862708a51357468a9204124a8565641531014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3136 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 3136] treecertify1060_3136 (by decide +kernel)

private def treecertify1060_3200 (α : Type) (reject color : Nat → α)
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
    color 0x9384274a586243751248a66a39750a63986a51932701201631540,
    color 0x50527a63743605a8399a7846869577436803a4926912112412350,
    color 0xa97850436768355a872851464269aa793137a6296901201321780,
    color 0x82760947635a28a4855643927a908734a93518674912105317820,
    color 0x575470a361a9549648765aa239884370928491636901221827450,
    color 0x034a0988557a34642641954a65995716863592177912302162340,
    color 0x5961968678537a53357048284a78749164231769a301223029150,
    color 0x7a489688794543755241a6296a39567a818a27693601201521740,
    color 0xa86753765904596114835a725a84396a02a634199801221423650]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3200 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 3200] treecertify1060_3200 (by decide +kernel)

private def treecertify1060_3328 (α : Type) (reject color : Nat → α)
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
    color 0x547827263642a13a87258396a6318936871765340810405145720,
    color 0x37a0847259863a8369a05294659a4730829135765614a12012340,
    color 0x2a5689356827347a95549a1264506189739a47164710302126350,
    color 0x13924478672a096a2896a7a8651859361945a7835603457013420,
    color 0x0278498454956765728a34649715a01893578926a013203123540,
    color 0x3235a62a892389734a89569468a056487a8564717017201415230,
    color 0x5a234652795446977a46389871a05876183a79126910203123540,
    color 0x403a7846a345835a2057363576178560a94a68715612182012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 3328] treecertify1060_3328 (by decide +kernel)

private def treecertify1060_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x73689602259a542a78a5132871647689a0581957364091403143520 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6146] treecertify1060_6146 (by decide +kernel)

private def treecertify1060_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x79a834294a8213506875621679a954a853986231875560147012340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6148] treecertify1060_6148 (by decide +kernel)

private def treecertify1060_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x72a380a794683541756494982a75460761952a95381681302152340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6152] treecertify1060_6152 (by decide +kernel)

private def treecertify1060_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa9846259982a43675157a83793718a7106852a75496560412012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6160] treecertify1060_6160 (by decide +kernel)

private def treecertify1060_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5a72390568348461564237895a587990a1764798621061203123450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6176] treecertify1060_6176 (by decide +kernel)

private def treecertify1060_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x741731898396601a5460924a8583a460548746a87959a2132027130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6208] treecertify1060_6208 (by decide +kernel)

private def treecertify1060_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x074635a8472369594515a87368956a780641623a479a01203128450 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6272 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6272] treecertify1060_6272 (by decide +kernel)

private def treecertify1060_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2369087a5132749a63745836998a565064878465912071102425130 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6400] treecertify1060_6400 (by decide +kernel)

private def treecertify1060_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa1043257497289a9a654056371698389760a2875a69653214014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 6656] treecertify1060_6656 (by decide +kernel)

private def treecertify1060_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x23a94642a90582764757860319758a8035693a98715561241013240 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1060, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1060, 7168] treecertify1060_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1060 : Classical.choose (branch_form_goal 0 4 [524, 592, 1060]) := by
  apply from_cover_form_goal 0 3 [524, 592, 1060] [1168, 1288, 1296, 1344, 2066, 2068, 2096, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [10, 10, 0, 18, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 1060] [1168, 1288, 1296, 1344, 2066, 2068, 2096, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3074, 3080, 3088, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 1168])).mp certify1060_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 1288])).mp certify1060_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 1296])).mp certify1060_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 1344])).mp certify1060_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2066])).mp certify1060_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2068])).mp certify1060_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2096])).mp certify1060_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2114])).mp certify1060_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2116])).mp certify1060_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2120])).mp certify1060_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2180])).mp certify1060_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2192])).mp certify1060_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2240])).mp certify1060_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2306])).mp certify1060_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2308])).mp certify1060_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2312])).mp certify1060_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2320])).mp certify1060_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2336])).mp certify1060_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2368])).mp certify1060_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2562])).mp certify1060_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2592])).mp certify1060_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2688])).mp certify1060_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 2816])).mp certify1060_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 3074])).mp certify1060_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 3080])).mp certify1060_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 3088])).mp certify1060_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 3136])).mp certify1060_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 3200])).mp certify1060_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 3328])).mp certify1060_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6146])).mp certify1060_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6148])).mp certify1060_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6152])).mp certify1060_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6160])).mp certify1060_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6176])).mp certify1060_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6208])).mp certify1060_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6272])).mp certify1060_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6400])).mp certify1060_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 6656])).mp certify1060_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1060, 7168])).mp certify1060_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1060])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 1060])).mp certify1060 ht
