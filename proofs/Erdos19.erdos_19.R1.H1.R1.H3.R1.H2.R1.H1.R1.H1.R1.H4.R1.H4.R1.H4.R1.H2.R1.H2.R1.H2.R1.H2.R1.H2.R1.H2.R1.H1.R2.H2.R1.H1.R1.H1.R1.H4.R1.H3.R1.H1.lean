import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1090_1156 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 13,
    reject 41,
    reject 21,
    shareMany (0x71548368a9a620145594707546846296307a8a79b212325018340, (packedPaletteRows 23 0x3e201f01034201a041cc0265007120984834092da012c20b6045ac0215016a40b4a032482d2116904a4605a122d0886824)) [(0x0157224396b537b6a568796a20a37b9b905274658a14231014530, (packedPaletteRows 21 0x34209a0855021e500920228841c30261217024b80a4308116010a80852042501121109047460421221088c824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x682459378b930a1678a4065471a564403859aa7211327025360, color 0x39689107aa56a53957a40854625624806763978413221021350, color 0x24a80a7893943b4a1865527b43696507487ab5b062131712a30, exclude, exclude, color 0x3016a7482948590a549a4768178624a69280590125331236540, color 0x716802046379417859a807645a849250482954a312326516370, exclude, color 0x695243893a548a5b716b7608ba23507648ab6b9122131042530, exclude, color 0x69b79a2328634784ab409a5b15481056973a6a5023112812340, exclude, color 0x9834364975b753685a56048b2719402637a372b111b28084350, exclude, exclude, exclude, exclude, exclude, color 0xa9504376835401836908546274a86289a749798113221a27350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x193382a47a4b07ab875b8b83968b693654a425675607112012430, (packedPaletteRows 19 0x4f000701055009a101ca0124041140288854241a0497012a6801b08115012a4085014a4229204e848)) [(0x16a3803277b5b5a43948a298a6a75b88675426575604112012430, (packedPaletteRows 24 0x9c100e021a840d408b920248082281312028485c142e089302436803b02256010a8095204280a5280692034844a40a51812848)), (0x803a632a07594a893176524786b98455674642899b02131712a30, (packedPaletteRows 13 0x3820ba0454a0124815202388424302e0906c08554022808921148c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x273817abab406a934986314879a438684a465b8109227021630, color 0x7269a846398503b61b83832a9a35978a427566501b152012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x435b69ba57283461721458aa384b5764284a687002131615230, exclude, color 0x173804926b9a54389357849426577b6889b6756203161012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2769763488a53029649a158074593780576b8629a412134015230, (packedPaletteRows 24 0xbc013d08168113280b90134481a211710238605c04ada00ac1066045ac0295016a4075015a502d2216908a46052242d0a16848)) [(0x0b41638526352970448b8ba495a59635980928a67a12134016230, (packedPaletteRows 14 0xea017408990144242a090ed0076083b021d480e91074843a409d1216850))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x39624107575896b28465ab967b7541844172868021313035290, exclude, color 0x23816a09247597387ab458a93b7585a95a847b5012134014230, exclude, exclude, exclude, color 0x846693b114a728a3b8730748927a8b65ab7269a012124064130, exclude, color 0x87a152b3b4823a0563a08393b5780576a928556412174014230, exclude, color 0x083a41a225887a67b574063ba68176083957a16421213035240, exclude, color 0x84071639b34426978358479a25b850762b57a79012123653140, exclude, color 0x86b904b5a3ab845a32439807682505764726aa2112174076130, exclude, color 0x8a1237967352078495a9485a6753509ab482745612134016230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a46b8329b84057a3a7490867b471a8706a197525613612012340, (packedPaletteRows 19 0x16202682113006940444822209110298484c1412091301456102304158106b0085405a808d204a890)) [(0x012a875b3295374bb4a84780a99a468895b639a25613512012340, (packedPaletteRows 18 0x2f040f5001a0454901a404f12078843c411e2049090680913401d8210a8085012a4415210e890)), (0x34ab264b89b4a926798a0539848167b156728a365602513013240, (packedPaletteRows 18 0xf100f8204a1025021a6017202088854302a0a110489610530405810ea807501224811210a890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9278428778ab93695034ab551647b9764a5b765105313034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x387597896ba3075462a424307696a403859a6b151511212023870, (packedPaletteRows 22 0x2f10078028a102ca02a404f12078845c302e120d024a8095b401d8408c1085804aa0254050920b4885a41212054890)) [(0x32a5760789b37ab8a6b3048a7546518407b85b26b2153120193a0, (packedPaletteRows 18 0x2710078042a10150412810d300994034501a20930909680230425600ea0294884a41252048890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x8ab2667413957547269a387983b30682458a11401124a023670, exclude, exclude, color 0xab58b039386906a627521089779a06784595a57131232a21630, exclude, exclude, color 0x8a03753292bb9834b7935846ba597026145677a011214645230, exclude, exclude, exclude, color 0x9a58023434765618a5098671694750918a5747623213a014230, exclude, exclude, exclude, exclude, exclude, color 0x276804349853ba93675b98046503b9849b78656115212024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b0882a55174a3b1657271464397750846a7648ba02131462530, (packedPaletteRows 19 0x4f000f10115009a104d041a811112088842c301a0905012b68033082d8104b0085404a80892104902)) [(0x87402693b935b907176520483a5245078464b789a652131812730, (packedPaletteRows 17 0x38208c0434c012404d14068843440ae1807048b8221404a5a014c0825014a48252112904)), (0x807924395b1a34a51657261479b8665084754b28ab02131862530, (packedPaletteRows 15 0x462023040950099404c9026404910838605c240e0906d00a6105302295006908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x319a71b69288395745326874b85157646892556003412042310, exclude, color 0x398242404696a3b516857b7398056748a98748b102131752630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5930439a24bba90316572046876b4605847a26897b12131862530, (packedPaletteRows 19 0x2e801708118085c014d0826811520218901c422e0a17044a8091b02294808a0294904a42252090902)) [(0x2a6b390483a5a71b157b085648ba28930a7675247b12326069310, (packedPaletteRows 17 0x98089a800d082a8213300b9014c442621131025860241216089102446802b0811480e902)), (0x932652041b87a384476a075658a92a3601886b341415124075320, (packedPaletteRows 22 0x278013a009c204e082700938023a1034a01e48170c078243c112a0296d00b610430229480aa02b4a05a482d2116904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x863b04395973417562980a4896705846965744a252131012730, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064a38617463b05a731794582b85ab2a580758b69813221026340, (packedPaletteRows 16 0x5a103502125015202b8125c05060248c2096082302256006a0294903242192092902)) [(0x76248a315b90a936572078a51486759084b856299a13412042310, (packedPaletteRows 19 0x3e801f008f802aa8035042e5015120a88454412a2045090b6805b082d8106b00b5015a482d2106902))] [exclude, exclude, exclude, color 0x26194148b775b37b9894649768083967a537156035221021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x51aa34874578989757563b293a2015a8381a49b013224024170, exclude, color 0xa719379b27a8263685290b58a75068473685a491b3212085310, exclude, color 0x357880a7465a58314b65a7261b2ab860963486b013224124350, exclude, color 0x4a7b0186086b567184975235846a2740567a372313221053680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b3159576943086aa2482460895683b08a5b74658a11232027130, (packedPaletteRows 13 0xfc007c403e0226a015420ba084cc006481312098844c410e180aa80)) [(0x2753aa3b6970498b97b41396875ba93b876a04658614221021430, (packedPaletteRows 17 0x18402c04160106820f4083940248082281511058840c24160913024b80a2b08295008a40))] [exclude, exclude, color 0x9a0580a3891489656832094a7465b350a66487a124312612390, color 0x073446b857a867bb783106562b5329805795856314221021430, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26379482a7335a96849b085397917a81476ba4525602115012430, (packedPaletteRows 18 0xb01178024a8035081a810f30079015424020a0704888125c048d8416c1036045aa02d4812a02)) [(0x1a3652b4b4807a353a489b2738785ab845a427565607112012430, (packedPaletteRows 16 0x9c080e0226820d3006940349026221309008284c05260252c2036044aa0254812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0a41238437365785a96875064569607ab86427b212134052130, exclude, color 0x3b579a567884a95b8214790a238b57464ab2898102131042530, color 0x358894676514a4a79043795a715817569273865202613013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2891334657a04789a63770a986465b803959ab516511242021340, (packedPaletteRows 19 0x16080b02178048a103d0422810b280990154482e2087102b82254091e028f012b6105b040d5006a02)) [(0x624a3078521ba9343b849052a84658950a17859b1513162062340, (packedPaletteRows 18 0x1b080d8046c014d042a601724079015c502e1813090b8245c111e0256c2046083aa01d4806a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3258b73a2419a48764a4a96465975038689255a011312062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3ba4612558397679345a760b7a70a649967528a213412042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2039b3a287464a09165749ab5a683705846b8792a912131862730, (packedPaletteRows 12 0x2c0405041a481710288482c121e088901256102aa015480aa02)) [(0x29b0aa093744873a165754608532670654869b42b412131652730, (packedPaletteRows 16 0x2d001e202aa0134209a0845022a2411108a882544092090b012b6101b02214814a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x21a6423587391365749b7917b5079b4879852b5803412042310, color 0x683aa5b1962897352933674b7a15416075b9895702118086230, exclude, color 0x2364106348a3961579a605b82607a5488a542a0752131b82730, color 0x0ba73639356a7917616507659ba90457245785b422131012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23498a5486709165465378a46587ab798501a5397b11223023140, (packedPaletteRows 14 0x308058082c0255402a601328008a054412e0897024b80a2302195010a02)) [(0x0ab96267381574ab45853046748b213806762839ba12125053140, (packedPaletteRows 11 0x4e801284154107a044cc00e501324088285b0411810ca80))] [exclude, color 0x2897a7b5b9b924508a3413ab671508676385997013424183520, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x524b6879247850b461053798372609b456648a7313121053420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8976a723a27456b36424895a19a87016857358a65603112012340, (packedPaletteRows 16 0x8c40460826840924078903c40921809048b81204050a024ec2046085b022d5016a02)) [(0x3175894b429b682963745260a6b590567486a7898b13212075310, (packedPaletteRows 16 0x3d0006010f00535001a0424a0164055108088224302e0a15048b8223b081d8114a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3246b589ba64a63629ab4a184917685079b2895803112012340, exclude, color 0x6437095a9b2457ba3064742b7953a09891a25b5182321016370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x63ba708b9480531a13a9574ab8b27392867504568a11224024130, (packedPaletteRows 14 0x1b800d8806c2036081b010741079804ca01e240910258485c122d8412c10)) [(0x7b39048b3a720536859269478a51798185760465a622114014230, (packedPaletteRows 11 0x5f001f04174206a082d020e501324038481b080d8206c08))] [exclude, exclude, exclude, color 0x0ba489a75742824757650398549618706436869322113013250, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x085671a4216989b787324b0a4b17870b496b545326413023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x673039088b69b71765a1b290b25a3507846287654a52131912730, (packedPaletteRows 12 0x6c0455040a4051090a8284c12260895014a8092340118208c08)) [(0x274940a3836057b961673b5a3a56ba8765015a945611224024130, (packedPaletteRows 12 0xbc1016020b008f4207a0444a0221811090382454091a0252c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4897a7a4083213913406b98b4aa0b978b6827653221a1014230, exclude, exclude, exclude, color 0x1a459b8690136570468257981b50684762b3987233412042310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a9215793087367a4b92605483529b0659a56ba76712134042130, (packedPaletteRows 14 0x2f00898028a04148086241110818824c242e088f024b80a4c04ad8206c08)) [(0x19b62043a0798b38ab837926798a3ba7490427655646112012430, (packedPaletteRows 12 0x1c040e010aa007420a860442422029101256802b080d820ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xb63a837053ba45146725828b5a1576805276987012134a42130, exclude, color 0x68525a6a0b79392580b288ab35740ab93741a49116232071680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x03b78097aa305b154b46825762538b876a0245695a12134642130 (packedPaletteRows 14 0x27101328029015450222411102986024142a0903024b80a4b082d8212c08) [exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, color 0x86965a28045973b7820b49a57671085659728b7433112012340, color 0x5993671883b05165771b92ab86605748b85a2ab022131792530, color 0x05986ab7394068451794a634752658707453b4712323101b290, color 0x275387834a61a96916250a98350689577425865402131a12430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x25b387a43651580974b9a0928445609378698a6b6a14312012350 (packedPaletteRows 15 0x5e800b10058028a802d08168217300b9405c90264051108a8485414060895014) [reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x5a78347946bb0365936a05846158a170856296b78a23112012340 (packedPaletteRows 11 0x2e802f080b8029a1024a01e4805102b8285c122e0893024) [reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x5479382b049b636b7a4571b7857108569385268203112512340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x357a046891b27938b9607ba4164754810a98b4a2a923112026370 (packedPaletteRows 9 0x7a003c012d4016820f280684824091a028d012) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a3a589846394ab483429a5081495170856296b87563112012340 (packedPaletteRows 9 0x17820aa105502166007202288134301a0917024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x687506a95a334a172953823790a39854059866459711212026430,
    color 0x5a8123977893460aa974172568963a7896a42a696504132012430,
    color 0x700a265387563984a489529760645490758357a49813112412360,
    color 0x37538297a6271a5394566374198a62809a5456186a01214048230,
    color 0x4a74203a9350981a64579684a57966287503815a8611223073140,
    color 0x7534a19697850123a74028691a657093687627455684312024310,
    color 0x5773046568041592a728934a368a9a98750658974a13212023510,
    color 0x67834554775023a28946539891a76186970296873a02114914250,
    color 0x4320697a4892a3928338a45067985057619a4857561216a014230,
    color 0x53692a8243694a4a9724759017a857108569573aa803112612340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1156 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 1156]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 1156] treecertify1090_1156 (by decide +kernel)

private def treecertify1090_1168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1a479234b7a08614358956079a1854039a8625748b52312062310, (packedPaletteRows 17 0x38809a045ca02e181708448122308118106b009540429025405490884603a2129090c814)) [(0x0b89a8931387102a529a6508475b93b958726574a462312756310, (packedPaletteRows 20 0xe0006012e84094089901244222204f0c048241c0921810ca0214a04a4425205688414245a112d0496814))] [color 0x39b65804a9776913b715065528942850474871a134221028360, exclude, exclude, exclude, exclude, color 0x759b4189a25372b436b962ab5806758481a7b65031421041320, exclude, exclude, exclude, exclude, exclude, color 0x83a966b7351405b4605a9b289a27865159a3ba0104223123640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 53,
    reject 69,
    shareMany (0x3964a183687370549b47905662a782980536757aab14221021340, (packedPaletteRows 14 0xf0403500ba104d02225017120b8122b08158110b00a5402a9021240a884)) [(0x412a339787892540a9a84056b7629605a28378765614321017340, (packedPaletteRows 22 0x130103420ba045480ae210d084b824340925a014c20b6025ac00d500aa40b4a05a4825208a8c0b4422a122d0896824)), (0x97547341618320587539a0568b694a2805967697b614321021340, (packedPaletteRows 19 0x4e202b008f4207a0455010e2095084282454112a028ac08260242a0294808920b4845230290906824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x21487a02b78a357695b86697424a65987bb6956015a21014320, exclude, color 0x46b96231b8527a3798506a587b80243967b4979114321064350, color 0x08976534681a387b921826037a955160a9b75ba145232026130, exclude, exclude, color 0x59a7372828a12b69a9b388b5a730895a7b46564017321015320, exclude, color 0x43079872614358b741167528a62653a480a848a052131652470, exclude, color 0x8749a017436641b2896b03a527056398479a65721233108a420, exclude, color 0x6852a493820b751972a8958964076948b546574312341016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x25810a9434570a5b3763596764a8939064ab382a8b12142612350, (packedPaletteRows 20 0x7c103d08168115300b9013c48020a0d04878124c049da010c2076044ac01d5014a4094903a421d20548c0)) [(0x03b19289b84363475b784960a5638750b96426575612152012430, (packedPaletteRows 21 0x158083a1055021e8091280a88434301e1095048980953401d8416c0885804aa0294812a02a4a052482120548c0))] [color 0x6b4392768a850654457a7b88941536795349692103212013580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x16729034a458248a7a39567a4829a7948635498302116016320, exclude, exclude, exclude, exclude, color 0x25638346491a19079a18b786789389a6574567510a224024130, color 0x23810765546a57939674786639a8574a4a829b9012132412530, exclude, color 0x13a797849b20563484799a395764a7854256756206131012430, exclude, color 0x2a96a1534596873769564987a57348a51348784001221021360, exclude, color 0x14356803547673a2899458b7a23a26957a25627002114614380, exclude, exclude, exclude, exclude, exclude, color 0x3782897a409375ab535ba91a2b1ba2472465765403115012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb8a10624345704683ab93659986a55306a8238ba7912142512b40, (packedPaletteRows 17 0x17a00bc405e1022841340868903440820a0ed0076043aa01d280e91074843a409d0a08848)) [(0x31770248aba4861074650594a84659075ba529176912332532140, (packedPaletteRows 21 0x178803c04550226809728089204430261091050a82444112da00ec08b58032902d4056910b4845a4099180c850)), (0xb48a9923115b304b9674760553ba6095678275648a12132672130, (packedPaletteRows 17 0x9c00bc085e00928101404a94054902a405312098884c422620470c08680430201480ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3514720a31a67865894b9870a569109586a62584b642312042310, (packedPaletteRows 12 0x3c401e0816840f0c098283c121a0242d00b6043aa01d4056920)) [(0x174624ab93988325b85305672b879a35798975845602114014320, (packedPaletteRows 19 0x1e2007010f420aa0234a01a480d202088854212a04950149809534029600ea0234905244292114902)), (0xa685234a073b1428274906579158b417538b98648502316716320, (packedPaletteRows 21 0x15a00ac4056082b0215808ac014d020e600b24059015c40921093048b8095b40218406a8095015a482d2208908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x24738a12a496a98935850678694263a81567479012315054320, color 0x02a56387498810a315aa74989597538074a9565121324024310, exclude, color 0x27358683694a94745870b9567834586941b95ba101221023470, color 0x3b1602a34987aa86587097a94607839a2657495142312462310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2543b103a9840975b678679a4657984ab10a31b48a11252024350, (packedPaletteRows 14 0x1780058202c085d080e500724068883c211a0a0d01468094b0121500c920)) [(0x6a493471a185085452b6208779b358076948a435b913212023610, (packedPaletteRows 22 0x1b800da006c40360096840f408aa024cc02650132409901244812210ed0046102b011d6016a80b5013a481d2056884)), (0xb1530230b896974b568aa7604650478a63962a9b7a12312412350, (packedPaletteRows 15 0x5f00231017820bc020d010e501324088605414218412a8085013a44212088884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x372982064695879ba5180bb48764a538067176595614321014320, (packedPaletteRows 15 0x1e800f1007820bc043d082e8105140a89014422d8404c08a6024280a92092884)) [(0x102874b93b9a29736438569672435406897a3b147801521651320, (packedPaletteRows 17 0x15802498044a022405510228605c212a0254d00a610530229808ea8075015248292114904)), (0xa698415373b5ba87967456428a603498257213b47801521021360, (packedPaletteRows 17 0x15c00ac4056082b0095802b92044808220870c048245c111d8404c08758022a0152116884))] [exclude, color 0xb5314379a8798a372982589ab7058491a745667104232025130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x2189379439aa72586a35a786405a69787485965014321014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab05129878b2a3953a765972ab60578481947b4301621761320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1952740b3a983a5b794ab8293a2970784ba64b755623115012430, (packedPaletteRows 18 0x2f02038089a0224c022480520268814430220901044080a3404ada00ac20a6042280812800910)) [(0x8659bba434830a1923975204a4198085647174897913212025630, (packedPaletteRows 22 0x1b80118208c0835401a8415408b8a05c482e2217108b8825c408e090b012a6802b02196016a406501324829220c902))] [exclude, color 0xb563827b7a0a569673aa0988471803969268349152112032570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x342b19b7706a9a495860497a3b0625795896b65215134042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2563419854607bb5a3a70878b6a8074536b6b8749a13212024510, (packedPaletteRows 19 0x1e800b04058101a801c80aa2203108884244092a028d01296804ac02d404692094884a42252092902)) [(0x0174b23b5378a0b1589a61752a664a75930a96455624321014320, (packedPaletteRows 16 0x6a021ca0224813110684244141e091104468123b08218110c0435804280a12412902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3758964b5aa43629727809a658401986a5456b8113212025430, color 0xa207914394b05463b5769659243586743b59a1402172167a320, exclude, exclude, color 0x357a5b809708a46409b281547204a9588ab35b9113223423a10, color 0x094386247a743a85708258948a53409661574a9121321056320, exclude, exclude, exclude, color 0x25a97b463798b6576a09371610465b39a5b316801322a12a570, exclude, color 0x3812051446a7b29b790a8a85874950abb483756713253023410, color 0x20768724ba9055a6107a87b204a378654a5685b334121814320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x659387608a413a4992452780ab13804891ba6465b013212726430, (packedPaletteRows 12 0x5e0036201b010b4080a023c501e240f10878824b0215500aa40)) [(0x0543863b9a71b40389a47358a2b8925894ab0456b711221025430, (packedPaletteRows 17 0xd5005a0434c026500d14068903c441a210d10478283c051e024cc206604330119500ca40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x075334a9472750a6b958963a23891a295470556411626021430, color 0x23740b553759679166a709653ba064175b465b8114232024130, exclude, exclude, exclude, exclude, color 0x7b14a98537305ba579208b8a370a5481b746569814232024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a359674457026833a428759968a579648a24896b802112017450, (packedPaletteRows 10 0x7010d500389004140e0496c2036044aa02d4816a02)) [(0x26856b3a9170586383474789ab7141b67a374b253a02112042680, (packedPaletteRows 15 0x4e201a841540859802ca02e2817120b8884c21020a15048480a4b08218108a02)), (0x159743b9456028739b326759a37658674532854aba02112016490, (packedPaletteRows 16 0x6c080e022a811140439803c80aa2107102884204142a0911024880a3404a5810ca80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x160b758547243978b483535a9b896720a692b290a21a1416750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x25487b39a85906833687690746503759a487a32415121a2042360 (packedPaletteRows 15 0x5d4016841730089015c502e240d110b8825c40920916c20b6023aa02d4816a02) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a23397748805856a4a5998a6958a2702754856111324024310, color 0x092550a66807b237b8b9246517b38950a91877a311362821360, exclude, color 0x2a95043b4817b9383b77085a588570a9497ab56311224024310, color 0x2a7006464a43689897b9b7051609b74ab79a6a8311232b21430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x132549ba7930892686a54a27684ba835746a36186501521041320, (packedPaletteRows 17 0x178049a801d081e501312098844c4126205708408225c092e028901276045aa0214808a02)) [(0x19435279a978a46b73bab367a350b64579a426575602112012430, (packedPaletteRows 18 0x2308038081c024d020e501124088a04430220a1104808225c048d8410c08860242a0294810a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1865b3a3867382b69274aa7b865276a08b4569a205131015230, exclude, exclude, color 0x2a849795062849154178a625574a69834376565302161013420, color 0x1a742b632a0834b956387a38969a85b66785a56405112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079a763bb389410646589a12847260798543b9a78a11223423610, (packedPaletteRows 16 0xd0006041e840d300a9402c441a20570c0b8422c1426090701256042aa015480aa02)) [(0x0728496319ba5108456859b31a6379842602a9b3561a425023410, (packedPaletteRows 16 0xbc043d401e840f4083a02549022405310838425c122a088d01226045b012d5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x127348aa97295b5857a78a2440b537a99a51456031321041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8023a269796b0aa358650757ba890a3b578165744b11321856320, (packedPaletteRows 15 0x462023005340439405c900a211705098224c091a0288c2026042301115014a02)) [(0x25739468a840a9638a7508ba29480a37546165749411321057320, (packedPaletteRows 13 0x5880bc04254016840b40839405c422e0916c2076045b012d500ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7243584b288b7457339261836501974368a9796605112012450, exclude, exclude, color 0x756a8358867214602344b3516874a395b957893101272025610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1375860b457640237a69097ab89a7a04569239452322141a15670 (packedPaletteRows 18 0x70403810bc041d400e84074088980349022281112088884441222055084b8245b08218116c04) [exclude, exclude, exclude, color 0x285763940574b4b591036a7b8368a0593495ab4137221021570, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x6570264b389a48437a980ba4354081975329493752162052760, exclude, color 0x36519b67a40278ba7544079957244096ba6588b211323031670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x18930b6747679a2a73a046b8a21631890b794ba85622314014320 (packedPaletteRows 13 0x38028a105d020e5013202782434092a029301256802b0815810ac04) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x6479bab8759916805482a871820a465754763b8101229a24610, color 0x638249747a085ab535067b8751506378315a47a122614014320, exclude, exclude, color 0x17839a576029b670a6b42ab930ba674979a1456241321041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb826374aa0928628ab902771b9a1a90b468437655643113013420, (packedPaletteRows 9 0x17840bc085e009e811301256802b0809810ac04)) [(0x78263b95a052a828649026b158919b06458437655643113013420, (packedPaletteRows 13 0xfc007c803e101f040f8107c043e012a109704898095308098114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x135097043b99875a38787635694758b042765562b2161012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b69a3457042631a7b514b6952773a568403857a8702161415320, (packedPaletteRows 11 0x5f000b0417408ba024ca0264807202a8a054421e0292c08)) [(0x267758ab90587396b33149895a41309768a4a628b802152a12750, (packedPaletteRows 12 0x4c01354026840d40849015430020a0302438092308258106c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a48027663b8035479b427363a6b9987ba0b57985649112012430 (packedPaletteRows 9 0x3808bc0155400e810920288603421220905012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x5ab24794730328b26690ab19a613a95b9a65476302114514320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x793224754a8a06875389b8056a209a351b7157648b12314014320 (packedPaletteRows 8 0x7c102d080e501524028905c442a0a17012) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, color 0x23048189a971365738675456738650a95749a9a014212624310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x9a4720b3736158a2810657b26843a56807b615745841321046320 (packedPaletteRows 12 0x9d004e402710138409c084e022700938022a8055022e0907024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x194b78b9504a93658480b527b5832508b9aa86195631221021340 (packedPaletteRows 11 0x56009a8413408798024a01e280d12078883c411e2047024) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x549a06a849535418829328706375970891a46645a713212026430,
    color 0x75388396547a052342870649693a440689a9a4582712112016530,
    color 0x755620139a8079816349486a645398a7650a24758412312052310,
    color 0x489372a4896a57043795361a6896179a845245675602112012430,
    color 0x399665a843a04195645a072751a8207965478539a011223423610,
    color 0x935714627a46386847810539a57260854a9429a6a502131892430,
    color 0x582a706566401536940398827a9950247a64978aa712313432510,
    color 0xa283542a778924147951603548647639a5869a749603121013720,
    color 0x972a5854785a0346a709367869430846791a29676312152012a50,
    color 0x34a34876992508578940568a97408265a3929a18651a321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 1168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 1168] treecertify1090_1168 (by decide +kernel)

private def treecertify1090_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2790713465b996873ab595a68034685ba71694658010232124730, (packedPaletteRows 17 0x58207a101d0206240310898245c11160290c2046042aa021481692084842a21290890824)) [(0x4356918596b8a07b1b71307645526742376488b47a10221428350, (packedPaletteRows 20 0xbc101d202a480d202a8a04c30261213084a82854122a089702456402b08256000a40b4a042420d1086844)), (0x4258367a3297109289a1407546a689579a438b585810321417320, (packedPaletteRows 21 0x98082a0434c02e404d1206881541215900ac2066041ac02d5000a40b4a05a481d21168c0b4425a122d0896824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64083a4ab1774b6337896452857a528067965b5013221a21340, exclude, exclude, exclude, exclude, color 0x03189473779584625b24160a78564653878465b150292621390, exclude, exclude, color 0x07a36598942481037a9485a94a2712a95035756213668012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a4392379576078538a34b9a267869a6a97425675608112012430, (packedPaletteRows 22 0x70117410490104502e2217090b82834092e0248c80b6105b022d6016a80b5204a80ad281692034845a40ad1816848)) [(0x1987bb7823ba093a43476a328b8a695678a426575604112012430, (packedPaletteRows 24 0x1c04152026841341079202480822807120b8845c409a108d044a8092b20158414c0855404a902d404e94074842a40a5180a848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0xa674389a3598065476a10536723727895894a94110225123860, exclude, exclude, exclude, color 0x7388501969306542582048769174548bb47369a136212423510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x64855269b03796ba93a643884ab124579148b3b1012230a4960, color 0x16ab8378a03894794a837269273aa9782476556402116012430, color 0x7352819b961a6b05254695a71ab962393475648107234037210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x873102463627a5839465029b8759b749b6a6b594b710132412630, (packedPaletteRows 23 0x47002320158408c0446009e840b408a92054500a20550c008285412299006c08a58052a0014814a02a484524095180a850)) [(0x38ba9702983404b95458179b26b52382b70627585614136012430, (packedPaletteRows 23 0x56800f0815300a94054902a404f12078843440a61094c8076085302215012a02a4a05244292114902a4603a24290a14848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x1b8342ab83797194a587094b84916b6a9687365023267013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28a1b7475383056a57882b4a34b894b74672a64015132012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa8148065617035142a524864b57aba703789565713232028140, exclude, color 0x68a0295595187a748937a804a91687463476507120213639210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a49509a8b322b74627448b695b715a76501a7b35612613013240, (packedPaletteRows 19 0x640229015420aa0844a026481320208a044301e108f0148608230215500aa0294904244252112902)) [(0x01b4528692878b0334956954b7b74957560a39b25613612012340, (packedPaletteRows 25 0x158021a0424a0124815202a8814c301a1213084882844121e04950122640530829820ec08858052a00d405092084883a42212054890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x01289ab4873a40b934554b8a77a872603ba7265213515012340, color 0x01a6b45358a470b837b857aa7b6876509238b56213612012340, color 0x8719a53a93821b54547a018b389a57633b58962102424043510, exclude, exclude, exclude, exclude, color 0x23a8389b27a5457420b59a8147ab95b7a15b365408213013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x518a942537560864967a2037957a8b3a784647388a10212413650, (packedPaletteRows 23 0x2e082f0093420394004902a4049120488414242e109704498125c0521900cc20b6084ac02d5012a0224905a442d2056890)) [(0x97350a4225680764475b36b895895123894ba9376810216413250, (packedPaletteRows 17 0x13900bc013d201e8115300b90154502a2415110a88404142d8216a80a5013a48112056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x285570936a9a8983a70968b4656350ba1a875ab311212026390, color 0x3a68072258a0684647bba94657b61297588b74b510214513260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a956375973809aa854684546537649a746a910011212426350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x832946754a67a693b5a82835135a8018567798265604112012430, (packedPaletteRows 19 0x5e080e8413280a9205c481a21090c0284854112e0484c80b6045ac0295008a0274903a422d2054884)) [(0x168a492bb5a627488a277ba239785037648478395605151013420, (packedPaletteRows 18 0x2f10038206a1035040e811330029205480a62813120b8605c210a0912c08258022a0092106884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1895274427a038536650978692506948a3657b6943121017320, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x547a437815309b63a94935b72a912b9a719b760180225125430, exclude, color 0x137283984979ba34ab582b957870549b6254756052131012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x095348158a6b36b53b80426b9582b095347569a116224024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b6219a3358a84064b861398277935b8510527466542156012430, (packedPaletteRows 22 0x1f01174804a105d041e8113300a9204c5026240f10898811c302a0a15048a8223b0829600ea0274905244292114902)) [(0x03718a3b68a8b473ba4174902642b8a90782976b5612136042130, (packedPaletteRows 19 0x35200e8105202a88854409e121304498122b0815820ac0855802a9015404a94054902a440d210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74b2109384379a39809632b3a8b69a6828b6456612174042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x827607a3ba712946391508659b62a5398a7a58144610321587320, (packedPaletteRows 19 0x46082301054809a045ca01a404f10878815c30161081050a8092308118114b0005202250252416908)) [(0x74310b246733981456a30856a417525ba479a7648b102265a7310, (packedPaletteRows 19 0x35202e6013202b8a05c482e221710898811421020a0704498093308014814a0294a04248092110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a4083939886bb981065772ba947a2382a5749b11032672a310, exclude, exclude, exclude, color 0x2a890376b538497ab7485146ab7086399716b56411262021340, color 0x9a75341483208a68b0697a296183a96b6798456117324024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a46b4a08b4076b96138179523784926840163b45013221823670, (packedPaletteRows 16 0x7c1055202a8415410aa041c2426089702456102b0215600aa025490524415210a902)) [(0x314a62056570867564827935ba8145847b04b37a9713212083610, (packedPaletteRows 18 0xf0117408a98054a02a480920228905c421a109704848094b08118212c0865014a44292116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x768430ab490788694341765257949286b0a8959113221023870, exclude, color 0x81b930457806772955638a681467b5893478b49213212063710, exclude, color 0x3675a6b4a67a9b5189735b58242076848b34a72013221083650, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b68a0364177849aa27b29378097a8350b1864651514212026430, (packedPaletteRows 13 0x17c003c401e082e82134088901544816108b04458124b04198116a40)) [(0x0b1946573283ab09894b25a8b4489a1175860a395623512012340, (packedPaletteRows 15 0x5f001e9011420ba0434c01e501520268a0344412210f0c078484302115014a40)), (0x37aa44b672585603983a20879419467018976b955625112012340, (packedPaletteRows 16 0x3d001e011a9013420a94044902a4051140489044122e0254c80b6105304258108a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x287549ba8131370b39b77068294960b7864b69256513412042310, (packedPaletteRows 17 0x5c00ac40552022841140859802ca01648150c0a84854211e0254c20a60842a029480ca02)) [(0x87b60a3b9a5168935a369587204653467812398a0710442142350, (packedPaletteRows 19 0x46200b004f4805a104d041e8115300b9403480aa280b12028810c302e1217084980a4b202d840ac10))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6a74b57a5250376349623942481549a798746b9032116012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12938a4935a057347a48b32667a98847a59426575606112012430, (packedPaletteRows 20 0x1c040e011e841741099403c482a20530c0b84844212e0a01044880a5c04ad9012c20760442a0154810a02)) [(0x3a9b29367b804785417a18238a3b9784b96256475602151012430, (packedPaletteRows 13 0x17a003c401e081a9009420aa084cc02e405310268600411259008a40)), (0x174399b85270847b63542b6aab836b74598426575606112012430, (packedPaletteRows 16 0x1c040e011e840f40839401c90262813108988104112e0494c8036102aa0214812a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83a056476ba5478146a37b50b287a278651196a89010223123640, (packedPaletteRows 10 0x2340178083a40250816280b048a80a5b202d480aa02)) [(0x364a2031589907867a4897232a364b97560874565612158042130, (packedPaletteRows 19 0x1e202f008f420a9800ca02a481520298a00c21260917044b8122405159016c10b6045aa02d4804a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x738439a5715207446b04a38a5919ba57987b506210123523140, color 0x270a5713ab70498468a61a986b867a599b63464310223923710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26935745a19063a8b596a07517589806a9bb37684b13212027310, (packedPaletteRows 17 0x58202c0835081a8117202a8904c442e204b08488224c04919008c204608230229500aa02)) [(0x46593a572ab8a3384227b4501987b0647585b49aba13212086310, (packedPaletteRows 12 0x4c0406011a900d4101a043ca0224815120a8843b04158106a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x371a82930545b6824ba56164b8906138a782965495312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b7503638a42475b9a488534904b87a6058baa9b7922113013240, (packedPaletteRows 14 0x701038049a1054408a180d084682234091a02910126640330815820cc08)) [(0x093824378b936b95a145198730b5287574a924656a20161512430, (packedPaletteRows 12 0xbc043d202a8413408794044902a241710838245b200d8406c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0475a198689357a5993a0273267a89601426556142165042130, exclude, color 0x14890a7983036544a58745858927a6297037a65223191012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1234709347a0858a65675a83b9a36a86720957245624115014230 (packedPaletteRows 16 0x1c040e010a9011420ba041ca01e240d11078845c122a088d012b6401b082d8212c08) [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x123042ba837ba5607ab563968aa8607156ba265744132012430, exclude, color 0x18790586340a5a45236985a18937a1804983565224616013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x267530685b879a7945953ab0469850a968713476ab11223023150, (packedPaletteRows 13 0x58082c0235201a8417240b8a02442221209048b8224c0491840ec08)) [(0x0971895ab63907b1a332679a7b8a44a1870247655682146042130, (packedPaletteRows 13 0x134203a084d020660052028890444422204d0c038485c0915840ac08))] [exclude, color 0x085296761570a97a1689bb21a9a82650364574a317223038510, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa48291567049633958b390257b3a86087148245a5612165042130 (packedPaletteRows 21 0x15c00ac4056102b040f808ac0225082e820940889011c482e220f10898815c242e0a1701488093b081d8216c08) [exclude, exclude, exclude, color 0x563a7b268b3147381074aba3270784b3437659b205121415620, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x93b8a50b35648ab609781724a827ba3434765a6110226827310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2950b73135804917786aa6482545635689b8b4676a10312742310 (packedPaletteRows 14 0xb20058029a404d042e600b202b8a05c482e211509008281c092a0295012) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x48938a92b70a276b6706945ab817a9832635a65532115013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x894a60337650584ab97aa8471489673918b216755625312012340 (packedPaletteRows 12 0x8c405e082300574201a0434481a2205102082804112a0295012) [exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x04a3895314507b74a64ab7b169a3b6902167556925312012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0467824249313a7b39ab706975b629a7064b95a15613621014320 (packedPaletteRows 12 0x8c8015202a820940889805c80a2281112088884442222055090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3a7420b9a013944a85b5947a89ba7175860689725623512012340 (packedPaletteRows 12 0x3c105e040f0049420690144421a205709098425c142e028d012) [exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa372879298560a314a62085179367a554a7166549510238168230,
    color 0xa7183298594436579a68718a2069378a97624a695604132012430,
    color 0x4790a83348525a76632902569165486195a5a6187910342128340,
    color 0x935627a79283840a8a497836a183714697a427656505112012430,
    color 0xa64968535977401654038a498279a2785615a8769010223123540,
    color 0x7935174a186a892a4582605464591487569538679603212027310,
    color 0xa98053a76763144a37956430328692758616479a0810224125730,
    color 0xa31a865723859a796a82973697834419780247655602146042130,
    color 0x69046987aa74563a48708329235a88540164287a5612157012430,
    color 0x650a789741094338a5478925a45677158609382a5623612012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1284 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 1284] treecertify1090_1284 (by decide +kernel)

private def treecertify1090_1288 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x415875367863604923698087459a82970b146b94a212325017380, (packedPaletteRows 17 0x9c004c040d082e404b120588134120e048ac8056105ac02d4816940b4901a41251094848)) [(0x20b8438016596519bb764a97849a77986405b4655011232728630, (packedPaletteRows 16 0x3c80160802821120238a05c482a2215090184254142a0286c8055201a300d0912824)), (0x2473953a8a5b18702ab180874675990ab3475b896412321015320, (packedPaletteRows 19 0x250826808b300588144212604930146640330819808cb0065401a481920948c06442421221088c824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34217763956809a7685407546a984901385488a211326021370, exclude, exclude, exclude, exclude, color 0x697a5413b6807684a57105829402397564b975a138221023680, exclude, color 0xba534371795508139a1b7394a2872ba97546589014221024b30, exclude, exclude, exclude, exclude, color 0x2184309635a7a2a598076487699a64803548589512321016320, color 0x06b8360a3a3476b2a92047b8757498b06a46559111232721630, exclude, exclude, exclude, exclude, color 0x5449308a69251b735908647b6a27643085675ab112321074390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5632057743b9306227a46b95481a148976b94374b02115915320, (packedPaletteRows 17 0x15a00ac8056202301158027a405c409a1211048680933201d8410a80852042809520508c0)) [(0x1566309b8237289467b4a4785a35bb834799a86ba702121013620, (packedPaletteRows 11 0xe0816840b40408a03c482e108901246101a8091280a848)), (0x39748056ba325297469b42a87381a1498657b536a602117018920, (packedPaletteRows 19 0x1e800f04078089a4035082e500920208a02c302e121708458282c121d8414a80850122482d20488c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95620173968a453a46783a2a59875439b2876431021560871a0, exclude, exclude, reject 0, color 0x38a9150862742506975409734748098749738a8162123613520, color 0x19339507624842892ba4ab6358a359b3b653445082116016920, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2566491183543a8b954737690ab9865a8793a7a012123046820, color 0x965a837723524986164584a4b5574803874933a012126017920, exclude, exclude, exclude, color 0x176b654293aa34984a8095b54639785ba32b440022161512360, exclude, color 0x25659713204978874b378b2a866854a19ab454b102167065120, exclude, color 0x877192434ab13a05ab86568ba74572b16528b56203438012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x503693782485a206746510743b8b475b68ab67a89812123413520, (packedPaletteRows 15 0x2e10170041404a9205c808e20550c0a8245320256012a8095204a80812214902)) [(0x265164987b85b34029a3503a96a890764588495b3a12123018420, (packedPaletteRows 22 0x1f100d4806a103ca02e481714048903c301e1215048b8225b201d600ca80752032809d280e91074811a301d0a0e848)), (0xb341559782a49a6076540873b446576852a238a6a712123063140, (packedPaletteRows 27 0x5f002f4017900bc2006042f01178023a400cc006501324058882c40a2181305098244c11020290c109580529015404094094884a40a10a14848))] [exclude, exclude, color 0x3485027685706493b919b82a957609846495715123131247630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x63475018b9290478459836472a75756029b3558122113063940, exclude, exclude, exclude, color 0x056ab4841326340a34629735878b8670b765a9a122115075630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093562a87253b7593867a486b04568706b969a321711412042350, (packedPaletteRows 16 0x9a1055042e4817140784844212a0a1704838125405099016b0095015248252056890)) [(0x023365a99268ba37a8b78492b045668034779b861711412042350, (packedPaletteRows 18 0x2a840b30039012c5016240b11068824c30261091050b82434090d840cb00b5015244292056890)), (0x3b756203126708547b96892b574566a9380a89769a11312082350, (packedPaletteRows 17 0x78204c045d20228217404a90114409e049501246102304116008a0244902244112052890))] [exclude, exclude, exclude, exclude, exclude, color 0x34750468697351537768931a262987456945aba101223028410, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa37504636573898a74189a662a2984677945386101223024510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a3491578715360964830b796857068359498365b614212027310, (packedPaletteRows 20 0xae0016080b0215480aa1055042a808928049202480ad8214b00a5404280952414910a4825240a91214884)) [(0x382462ab69ba7904a76304972b510793ab69b768b814312012340, (packedPaletteRows 19 0x1e802290114201a0214409a180ac8056102b0415808ab0055402a8095240a91054822a4095120a884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2874b1387a13a6b36a949565603a54b7956baa9014212028310, color 0x8ba09304637ab79627521684077068454b69794131232821a30, color 0x54364928a59014381730857237902846793a4a8161225075310, exclude, exclude, color 0x3784673841a6702a95605627a50a6538925a42a114312054370, color 0x95371a337a506746b940468b247015a3a5b9748126129023560, color 0xa4597285381765946601974b897620533657b2b113224043510, color 0x297480574a6a865320a86245196830a7837a5a6314212017340, exclude, exclude, exclude, color 0x2a39617843679957a8409a5540953a6778a366a014212524310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3241990ba693074887656a85456ba861539715ab5821342021340, (packedPaletteRows 20 0x3c805e010a8417404a9404c5026240f102a8605c21020897024680923201d8416b0065404a809d2400904)) [(0x12a783058763094aa4879784456634a1890b6a915921362021370, (packedPaletteRows 21 0x3a00bc01150826820f240b9011c481a209710298485c04ad9016c20b6025ac02d5010a02b4905a41192056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x31b4695825b2874a783975467a483095957a868012321015320, exclude, exclude, exclude, exclude, exclude, color 0x25637813947926b483847a86097ab816746399a102124063120, exclude, exclude, exclude, color 0x259b517984ab58349374bba104687952782a9a7102313032510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3691a529ba69b5078651a0b62878a087645278a94513132082130, (packedPaletteRows 15 0x1e102e500b10298604c1226089501496102304116008a4045012250112208902)) [(0x71308b09ab6357a926758291705ab60784549b6a9b18232521630, (packedPaletteRows 23 0x3e021300554806a0254a0124047140b8905c442e2089102386044240e090d04448093308118208b0045204280912808910))] [exclude, exclude, color 0x48a206a95b06857b9380729a72578a641574679211313634520, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35b7409ba6437267512684aa867068456ab7995011232421730, exclude, color 0x72602b93387059a514306796b408764585692a9513182482130, exclude, color 0x068b9413865340b274827566874768b07a5b8a9113232021430, color 0x49786393a607a4865104872a538709469247a5a211632021930, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21693394b7a458026b97085754a705a3986a75148a12321061320, (packedPaletteRows 13 0x1748099404c808e24090c0b84224112a0256c2085203a80ad2410902)) [(0x49537a0857a18493b96508762a573a29085869346211226047310, (packedPaletteRows 20 0x4e002608130109804ba104d04165003240a8a054482a2215102b8121b012d6016a4075015a502d208c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x95338476b9104377a690785a267a89368ba54b52112250a8310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x724525ab10ab2981408758b443709856ba814a9315321087320, color 0x857b148463234095ab30865b97058647675a4a6312121078320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x816b3a073760864a9179a3855242534976067ab19418221023680, (packedPaletteRows 14 0x2f40118204a105ca02e4815140a8825b082d820ac0435014a44152096902)) [(0x2955a104839085ab6936824763474a356804968ab817212063510, (packedPaletteRows 14 0xb040f8049a084d0116405512078423c090e024ac20460252c01d4056920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6377a54b56087a8b11380465b42043857945a428162210a3760, exclude, color 0x47a6204b39076ab52547897428ba45705387686311213053210, exclude, exclude, exclude, exclude, exclude, color 0x760a59b5087b2a8293b865b44380657aa8b9584311212923710, exclude, exclude, exclude, color 0x76348ab7084638752a0b745610b3a54698524ab211312052370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4baa739632401589985720857415679105a368695624312012340, (packedPaletteRows 16 0xbe0026081a9013420ba083d010e601528089013c11299014c20a6084b010d500ea40)) [(0x35869b37a2504891a74820a5874568190356414996213120423a0, (packedPaletteRows 17 0x78207a402d081a600d28069015c502a2417110b8823c212d900ec20b6085b01255016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x786a074816085695412759435753467980a569b212331031820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2563ba66a3908432814519748a95b78493643a85b402121016320, (packedPaletteRows 12 0x5a402d012a240f08408283c111e0494c8076083aa01d480ea02)) [(0x19b392ab3250489186435208674566895b47a469a801312642310, (packedPaletteRows 15 0x3e00a6840b410b94004901e404b11028815c302e120b01276403b082d820ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x276685379b148b9a8802765456ab17641476b5a031312042380, exclude, exclude, exclude, color 0x38796a52b57637165024b789844219b52457656103136042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12763a99a3b7853435a8b57989a0487569a427565606112012430, (packedPaletteRows 17 0x38081c0215200a821530069402480922057050782404112e029701276102301295010a40)) [(0x7986ba235472945684b9b32712b0174b865435765606113013420, (packedPaletteRows 18 0x1f040f8089a404d04268095300a8a044482a209510208225c04959014c20a60252a0254814a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x856443713937b3749982aba5027b49a5a5784192021b80a8730, exclude, exclude, exclude, exclude, color 0x85577ba2493145b42275aba80364798149a8b9b103232017450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3569a742738025848419705ab8960839754a57934b121210a3620, (packedPaletteRows 10 0xf400780868820c241a109704868223409199012c10)) [(0x2ab64055628859b746107934b827346905839b759713121043620, (packedPaletteRows 16 0xae002d202a8415410aa0234900e405114018483c092d9016c10b60252a0294808a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x36787a2a204b58404387ab96a580679b4a59656115123043120, color 0x03a3897164572427240a9958178a6053a873556216164043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa28839736791587b5407a8244565103b7a9b4a256901312452380, (packedPaletteRows 11 0x17002b1015808b9014c482620430c0b809332021840ca80)) [(0x0384396841a795b25a2a957017a6ba03894a95b65614212024310, (packedPaletteRows 13 0x74206a0244a01e4809202884834211a088d024561043042d8086a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a5891641784687794a2554603967458875266a301312052310, exclude, color 0x174887941a76352936589a91036958743a96765204512024310, exclude, color 0x073497b88b32ab8628097a96486a709b739b456114212024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x4b756571364806353ba8068479294a24087917939a11223021560 (packedPaletteRows 16 0x8c2026082e9007420ba085d0122480d120a8825421220915044a80a1b201d8410c10) [color 0x1ab4a5634994075367927508189a5326a97b605022341612340, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, color 0x39a465540738b2b5982307178410678539536a9611242726540, color 0xa56b783b30592614709785b8572780a6319a6b2132129068350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xba18936263a3b579686ab57145652748930183a20402441512360, (packedPaletteRows 15 0x5e201f0417808bc025e00aa8415404998014a01e241311098812c0905840ec04)) [(0x30796a32197158a847726854456548037698649ab901312542310, (packedPaletteRows 12 0x3c1015202a84014106980448096048f012b6405b08098216c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1945059866748b26a4b087423a549b6a035a86397322118019620, (packedPaletteRows 10 0x2f02038081c024d20164057110a8811c122a0256c04)) [(0x3a4510772276498b7a4a65806250516489b984b1b919323031720, (packedPaletteRows 14 0xf04078106c0455202284154045901145022240f0849809230819820ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0xa38b8b50984146ab104a667345a367b226a9373022181412580, exclude, color 0x5887b03740635163a746192823a64b85a43586a011227527310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1976ba38908a7439a82b6073859704965b8427655643112012430, (packedPaletteRows 13 0x158801c040e010a820d240b8a014442e2045090a8423c091d8416c10)) [(0x1a36b79280b9733a482073b898a87b0649a427565646112012430, (packedPaletteRows 12 0x1c040e012a901140469205c480a221710256402b0815820ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x08a373ab4a7b247593260126614085a7b784a85265113013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8b3b72613290184597852950674565349b8a649b6401312782310 (packedPaletteRows 9 0x118088c015d20268401240a9013c411e2045012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, color 0x317a2b4985b4a0398b508a685109b8456a84156213532012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2983079397518632a5687a604a960a58739b47685612521014320 (packedPaletteRows 6 0x2f00474809a105c80ae2057012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a27049754a605b2463a92b7b39897a34509b4355625116013420 (packedPaletteRows 11 0xe020700874108a0244411a181108468284411220491014) [reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x02995b456ba02b63758948a1416289a0a8416561243130382b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x35681b29709a8372462a60b7a7b4079265886471b4132310a1930 (packedPaletteRows 6 0x16820d28048822421120889014) [reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x749720869a303467481a3697815a882694a70645a513221019430,
    color 0x8435186265a624a891755739104a7637584a38767902121043820,
    color 0x482780a761464819539735698050954276aa29679a12313032410,
    color 0x6a430577246345985834789096aa0865293879362912121016540,
    color 0x748340aa284259766507365869a365870495873a9a12121013420,
    color 0xa634287452863787355206a4718197065a863a979a04112512340,
    color 0x549508476827a37985a031542a53629401767a384316128026950,
    color 0x35a26974373058249868a35216a817469305a4794902115816720,
    color 0x65709193648367874503745aa499183a062568a93a22115082670,
    color 0x9a385876440793a6970482a551619a05837738a96524112012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1288 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 1288]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 1288] treecertify1090_1288 (by decide +kernel)

private def treecertify1090_1296 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x037a869423951237876185464b259945a6037893ba10421615320, (packedPaletteRows 17 0x1a00a94054902a404d10868814c0926028ec8076042b0115500494094902a422d0908824)) [(0x3698a174768920753b5365464279804235987938a810421521360, (packedPaletteRows 21 0x17820ba1035022e2417024b6404b082d8116c04a58032a001481694074905a422d20968c0b4425a122d0888824)), (0x38745198a813207459b45546b29780423698779b6a10321b21350, (packedPaletteRows 17 0x7820aa4054a01240550c0a84854212e090ec8066103302196000a4064903242191096824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x326791869713b896859b54764b75284536a4540010321521370, exclude, color 0x2148730698353972a579a792464a95783663a56018521014320, exclude, exclude, exclude, exclude, color 0x61584b728a3391477a455609372b294517456a7013226016430, exclude, exclude, color 0x38ab5687263095189754769ba80723a4b696bab210321716350, exclude, exclude, exclude, color 0x3587982696a3b196b1250ab92710a6b927465740132a51a5630, color 0x3594728892307164a8454596a748037a982a95611a372012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x19379b4a3a720543987a665bab576269ba5426575602131012430, (packedPaletteRows 22 0x704114209a045cc01e480114088905c409a121102486401b02216010a8055204280a1280892084844240a11810848)) [(0x18537ba979b204b75a8366a99ba362986ab426575602115012430, (packedPaletteRows 17 0x7a001c043d202281072803920248082280910278421b08296008a4044a01a422920468c0)), (0x1897bb39385205479a4766a89738a2a4765426575602131012430, (packedPaletteRows 18 0x704114208a0204502a2417108b8825c408e180d090461052c021500aa40a5011a5029204a848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x31789402b8434796968b72552978b3972a18b65016346012340, color 0x895230a86187065456a7b587b9a6b3783b96a79123215023610, color 0x89243a0929b54a5337ab7b5169674ab91ab2556013662012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36a148765247905a1a597586497580846792681ab812332032150, (packedPaletteRows 23 0x1e021a840d408992044480220930c0482404051e0254c8096045ac02d5008a40450102502d210e902b4605a24010a16848)) [(0x3b814a7692654079384b06a8793866a045b2a8495b12132012430, (packedPaletteRows 15 0x1e4026900f408a9804ca02a2815120a8844c2121900ac085540528095210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x2a347b838a26584768a10367b96269473497856015125013420, exclude, color 0x3a2159767859084346a6a6b8370754685978b8a210132425130, exclude, color 0x28a15587978476029ba0ab6928064a9b73468ab613123013420, exclude, color 0x7651406268743519a49094b5ab46b97a062859b312732052140, exclude, exclude, exclude, exclude, color 0x29563475a34735094a68071691840758a979aa8112832012530, exclude, exclude, exclude, color 0x3b94798482701a2954b8054a694b03672736965123515013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a8b302597b821767a19815b6528919348a394b75604527014320, (packedPaletteRows 16 0xbd0026022a900f4206a044ca01a21050c09848441422024ec8035404a80a92416902)) [(0x497ab32421a985a36a5b064759b6273569813795b501621071320, (packedPaletteRows 22 0x1380098204c0426008a900730089205480a22807120886044121e0490c8076103b02216010a8035014248212110902))] [color 0x47907623829289a934556a86473b86a7156a4b6100321a71320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x328077a659bb93852618971ab3867546618b296100532127530, exclude, exclude, color 0x3a902576a3448699678815a5783125481945678100236125430, color 0xba8679a73981982827b06474ab761698214659430231201a370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a84379936a6384a93505274126a2768782a656104515012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x457307b982370854b59296b7a4619b356a46354a2a10212613570, (packedPaletteRows 21 0x9a008c4026082290154081a023c481e211109088424c14020893012761043012d601092084824240891212884)) [(0x05276834a5732879b7891486465394b1067689129a10352124350, (packedPaletteRows 22 0x34017820aa405d082a500f202888444411a20550c0a84854210e0496c8026104b0119600ca80b5011a482d2088890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x369a5ab724375b715569a45610836497946712b012342016350, exclude, color 0x098a49772388a8b45539037a17a04b98a493765212515013420, exclude, color 0x76049b39708649547528787416b02589386544a213213513670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13573465879aa673596864247a502895437b84359b01221021360, (packedPaletteRows 17 0x38801c0144a01e404912008825c40a2180d090a8225c04a98408c08a60252a021404c908)) [(0x43587b2978b32539617515a92670b874639934875604121014320, (packedPaletteRows 23 0x26021a8415408b98044902e2817120a88404412e20450c0a824532029840ac08560252c0295014a02a4905241292054884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7a269213a47054836784bb83960657488b47994130112862730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x165b036724a24968a1493a9b254a5796489b165305a21013420, exclude, exclude, color 0x4a78029963b8767ba1b9b67aa37b46988143656204921014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29458136a69794036b59304847385085647ba7498512112072630, (packedPaletteRows 18 0x1b0405802aa404d0226808b28059010c422e20550c0a8485c04ad840ec08358042808d2414902)) [(0x234a513b9638940576596043b894a0856474b6a55a12182082130, (packedPaletteRows 17 0xf8202c011d080e810330099400c4826121704876043ac01d480ea0274a01a480d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x24614377329a36587515097382949842a982465018165042130, exclude, exclude, color 0x45715a99372086821b649a39540867452964a70310132425130, exclude, color 0xa1394b134809a27569264b6973075648654a174510232621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a34b18a6b802593398b942a4688093ab45b49585612661041320, (packedPaletteRows 19 0x3f001f400f9007c203e081f010f8047c015508022803102684204142e024ac205604129001208a902)) [(0xa2b3784565803924b9a156926b7459ab86778a941010121475320, (packedPaletteRows 19 0x56102b010548039801ca0024807202889044420208890245809330219600ca0234a0224811210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3149673ab8806b5584a94b4682756a382571606210321521340, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x397b4213a50765a490875184463085796894789125212073610, exclude, color 0x084a3a92954281a651b569ba2565804719b54b7310321649320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8536b4289a5075b78a3478a6794204736597543a1a112210b3580, (packedPaletteRows 17 0x118089a405d081a600d28069010450122405084082854122e0492c2036044a80892100904)) [(0x816a9203485076657932a8b7314739a65805a6879b15212073610, (packedPaletteRows 19 0x4680230109480ba0424a02a4805120b8841c2412109704838092308118088b0045012248112088902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8a653b6b8a0789a57743662754203475897b515311221023860, color 0x3b5790a56b065a6946437927347398501a5b94b211221073560, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5984731463056968a60572a79420781917983a8314226023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x26a98a547133470579b8108685769035968a7b655614221021340 (packedPaletteRows 17 0x58082c02350822811530049404c808e280f120a8845c04a99012c20a6041b012d5008a40) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x234578685990651a169064779a28a9235884515431221074360, exclude, exclude, exclude, exclude, color 0xa1543759b139ab26828469634b804561974657b010232824130, exclude, exclude, color 0x9a7389561a3450765971048287592496a7465a7013221421630, exclude, exclude, color 0x58349a380a67479a48051a26532640a98745667113221025430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x175a96498a2048a58a45b36937986264798426755602115012430, (packedPaletteRows 19 0x5e0407010f4807a101d022a404d12038845c24020a07048b80a5c04a19016c20b6045aa02d4812a02)) [(0x17a840b2743306499b5a63a5b597aab5740425675692112012430, (packedPaletteRows 15 0x468007010f420898044a022481120238a034240e090d0148640430821810ea80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1758a62453439569a8302787968a875686a2565304112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a46194327b2a985479a196072bb830941a85ab35635125013420, (packedPaletteRows 18 0x2f0095480aa045d011a6007280692034808a281310278245c092e029101246405b08218096a80)) [(0x315a9985a8b043792873b248465803a1b477b1496710252421350, (packedPaletteRows 10 0xf100780209203c80a62413104a64032a019480ca02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x255069937a067a875894146518b45397a48757b310262124360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7823524b89610895a40647697529a50347841785543132107b320, (packedPaletteRows 16 0xbc405d2022840d408b9403442061817090b842341226049301426405b02298096a02)) [(0x24638b9172601478a780596982554903a87957847a31321046320, (packedPaletteRows 16 0x2c20250812810b404b9805c501a210b104b8812c092d9016c0866025aa02d480aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x21844895a387104a6098ab3956304a6987a9256613552023410, color 0x218446b591704960a8173b5630496a876938256813552023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x138a465b5a9468875406475267a204975389a7857b31221021360, (packedPaletteRows 16 0x1c400e008e9015300b94034482e1817090b842041412091301276104302255008a02)) [(0x953a78421933584b8706477829460457938148b5b521621061320, (packedPaletteRows 18 0x2740138209c084e0096900b4205a0454c02a5015240a90104141a0494c80a610530229808ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x39758ba238936178504712879bb397656197856406521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x378506761b44569787929b80a964820489b57154b421331031260, (packedPaletteRows 14 0xf01078047a041501165015108684814212a090504498095320298414c04)) [(0x185023798a63b594b47aa9277ab48502b7a944566720131412530, (packedPaletteRows 17 0x38201c084d20228411404994004900a21070c058421c1216049501256402b0819810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x079796ab83a54a1641a395b397425a709626b65342171012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1932a06324b7ba69a408758a65247b9605ab5a835642113013420, (packedPaletteRows 9 0x38081c025e00a6901140878a03c122e024ec04)) [(0x1683406a37b05695a784592a497b7134a80794865622315014320, (packedPaletteRows 18 0x701178041c0135081a810d404a9403c80ae209109088285c1126049701478094320158410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x193082b709a295aa857ba85247ab35807584356342119013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1699075b57038a35b9a8768a73b2ba49570427655642116012430, (packedPaletteRows 12 0x3c100e0207008d4803a104502264813202b84814212a0252c08)) [(0x78b5246a4357091279062b4a68190a7b854b84396911232054710, (packedPaletteRows 14 0xf080f8028a40450826808b202b8811c302a120704838225b080d8106c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x967a3803b56854770b8a1287185074a24276556243116012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x12769328a0a874759a8092b9a25a8506947437565643113013420 (packedPaletteRows 14 0x701038042a105d021a481710898815c122a029101276405b081d8116c04) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, color 0x1a823257083b497657b6aa3b950a87b556b7265443112012430, exclude, exclude, color 0x0ab5267689ba94343819852325983067347658b110224345610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1937209752403a46a9b868a58a679ba8760428b75643112012430 (packedPaletteRows 10 0x7010f480aa1045020e501708488245c112e028d012) [exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5793386298514807b6490a4945660b43578824b5a712312012390, (packedPaletteRows 6 0x17040d4043890342106088d014)) [(0x385a198a5132094768a771b8465047396ba9b7a4b720321421380, (packedPaletteRows 9 0x78208a40350816600b202188154300a0893012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3847708a923286351a0167b265a9a364075645985654121014320 (packedPaletteRows 14 0x2f01078028a40450222809528028a03c421e2055090b8244c11260493014) [reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2806673955981678523a2414687a534706943756b0102124a3510 (packedPaletteRows 6 0x1e841140499401c242a0895024) [reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x7907836a63430859258a92145461a6849517a5464a10232126830,
    color 0x574832a7382a670419a481a99a273496572246876506131012430,
    color 0x534a857a983086a7327126496457046138a648379710252124350,
    color 0x3167829489a758329a87512976aa4507936134575604621014320,
    color 0x73a967556844078a64849625491082a79513281a9a10523123740,
    color 0x399583aa7848067159105748a25047593866a3785624121014320,
    color 0x49863746704a832a7562515389770564918a89179510232126430,
    color 0x81439a83694837569419402758672a695383a7166507221021340,
    color 0x98436896470285a2490a29273a656a0341834a566517159013420,
    color 0x4390834a9825a7658707892a76478236095a97515614321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1296 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 1296]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 1296] treecertify1090_1296 (by decide +kernel)

private def treecertify1090_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x26a78846539a30491b707546968754530b798a531911221028360, (packedPaletteRows 20 0xbc1016020b008b4804a023ca00e480f2028881240929810ac04b5801aa02d481694044845a212d090a824)) [(0x64897830596a30491b40764525976a20437587351a11221528390, (packedPaletteRows 25 0xda006c103601128115404898044422a2091102a82254092a0290c8086045b012d600ea80b5205a502d2116904b4605a212d0916844)), (0x98a2418353186570a37b39687296306574982465ab14251021430, (packedPaletteRows 17 0x13a009c404e080300974107a045c442e1217050080a5302198088a4004a0424215090c824))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8513963727480b89ba98a57465057b3a967a9ab122312015380, exclude, color 0x5637401979882346962a3403a489086547b6749182152057130, exclude, color 0x2a6513795378b06405b8a9a7828026a75976ab9131923023610, exclude, exclude, exclude, exclude, color 0x583387a1976695946a4377243a2a694870456ab015221021530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x79ba43802a47028a5458a9375187917584663945b902113513420, (packedPaletteRows 19 0x3e081b00534809a0214a01a404d1022848340499900cc08658032a009480c94064844240991804848)) [(0x763a438026480296545b94a791a781857465a6938902113713520, (packedPaletteRows 23 0x3e081f004d4106a0454c00a501524059015c440a1217050b8091b202d8116b00b5401290114056940b4844240ad1804848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, color 0x9572a03568497264a53867541a893928a68798b102147013240, color 0x17a9730a23b66248458964aa468b857669873b8022113013740, color 0x36945ba9573b0854ab0a3972b624086974a8698111223023450, exclude, color 0x895560147832379a7b3b724a9438756462b85ba102182065130, exclude, color 0x6855b783734085a40748632694240576ba76141131221023580, exclude, color 0x27ab4383186079b2458364558b9657469654b69102113053720, color 0x3b826b4973b72a054564a2b196157846a47358a502113013720, exclude, color 0x27197ba8546389561657468597a8635b3a518b9003221021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x346921066a3109b82528a3b68b59a78a940a48b9b512143043120, (packedPaletteRows 23 0x1e0092810f404a9013c411a108f044780a3b201d820cc0875803aa01d480ea0274a03a441d210e90274603a241d0a0e848)) [(0x34a12785a657946025056b376b8452764a8b783a8912143013250, (packedPaletteRows 16 0x3e0006042a5013240b9014c501e21130c098284c12260881014a6041280812816848)), (0x06312b65384725679597a85079548a702464a89b8b12143013250, (packedPaletteRows 18 0x13004d4809a0835022e6017140b88454410e1215084a8224c05119006c109604128091210c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x486530679486a78520275649b5433a7109743a5183212029860, exclude, exclude, color 0x26714a6783a409b59952aa5b960a547bb357656314173013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x468970a87b2a2b7915b1748aa24583b9475834b95603121014320, (packedPaletteRows 12 0x9d0035201a820d4086a02145002220708496041a80892114902)) [(0x4729b0956357286915b16847a89453b7865876b95603121014320, (packedPaletteRows 21 0x9c004d00560213004f40828a004442a21050c0b8485c140a0904c80a6081302296006a80a5015244292054890)), (0x104b7538ab798594457a903192847257864364a86901223a23510, (packedPaletteRows 16 0x1d000e20070117300b9205c809620550c0a8423c04ad9010c0885803280992056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2895b39346a64ab450a3b29985624967a674571102113053420, exclude, exclude, exclude, exclude, exclude, color 0x273504685a7349b3789a141a7b5b87a48a45bb9101223028510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x36b74406158b08545ab84376a7b29586740865a99711223023510, (packedPaletteRows 18 0xf80078802c021e009a810f30019403c8092210910218485c142e029701296022280a52092884)) [(0x8a463379567a78029a20869a4650518397412547b912312015360, (packedPaletteRows 19 0x46202304118025a4055022a808d240584823202d820ac0475805aa02d4056910b4825a40ad1216884)), (0x0155773982436b059ba874b2465348a79602a689b912312018350, (packedPaletteRows 14 0x2a8203404894034501e210f102686054241a0a070245608328099220c890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x87554317a362a0bab0294786a90867459785ab6132132085130, exclude, exclude, exclude, color 0x64aab0582310784581473957ba78564093846b5211223073810, exclude, color 0x619343892a6274557574646570563ab9ab972ba012312019340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x802a49b875433b721658062794843768059b97546013621514320, (packedPaletteRows 19 0x5680230411802998054a02a481520298a014421e1217012a6405302298092a02a4845241292054884)) [(0x5b274976384a89a2160a4529785a39067584a3576013621514320, (packedPaletteRows 20 0xbe005d20028217408ba023ca022481311028844c408e181502486405ac0215016a02b4845a412d2056884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x687a44ab3980536b22504753840658475b16898111232027630, exclude, exclude, exclude, color 0x3479ab521976b05540a63a9b74058764b543776122113043520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3b7613546992a078720945868a930875465986ab412132086130, (packedPaletteRows 14 0x2b20158205c011d20066009280790124300a121304428095b0415810ab00)) [(0x6a78510495624398b35893203a685085746729644912172076130, (packedPaletteRows 18 0x2f0415480aa081d022a808330089015c09160256c1076045ac02d480aa02b4a05a44292116902)), (0x3591a4687b6904388b256091673a5085647a8574b411232027830, (packedPaletteRows 13 0x58105a403ca026480320298a02442260913044a8093b0229480c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x93645366582a709a770912818a93078645b9a82512132075630, color 0x73482346895076b452b6978165b9746598573a9012113053420, exclude, color 0x6348506b6a1349898a5405b93a087546a914b42211232056830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa94734053a615937b605765269a2976503868ba48711224024310, (packedPaletteRows 16 0xad0056082b00874809a080c901e4043048b8125b022d8086a02b4a05a422d2090902)) [(0x5276b12436740589a908768659274908365b38649813121057320, (packedPaletteRows 18 0x17040b8022a401ca02e20490c0482454092e024ec08460252c0294806a02a4a05242292094902)), (0x073148a938bb8357654b099267129436078a78455611225024310, (packedPaletteRows 16 0xbc203d04268115202b8a044422e0917044a8094b0129600ea02a4a05242292096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x32556b0964723484908656742b4b3057a8b7480113128756320, exclude, color 0x091a4a68ab18329676725896394560a87398156423551014320, exclude, exclude, exclude, exclude, color 0x2483473a301786587a51a58907635a89a985456911224024310, color 0x9563124b458097357085648b92406587ab83476316121084320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x346576b3b560859a148036a2b842034875985b7a7811221023560, (packedPaletteRows 17 0x138203c041e0092901540868845c242e109504818093302256012a02b4884a422d2092902)) [(0x3765990b85a086a84a9837b287427349560653a11411221023680, (packedPaletteRows 19 0x1e400f010f4804a085d0216600d20298a04c42262049090b8245409120254c10b6025ac025404a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x27348095970679a394265a51644538606753886118212043790, exclude, color 0x876359b6a70869748375293420348569b3985ab115221023670, exclude, exclude, color 0x256593aab86b43902476b874109435784798578011262453160, color 0x675442560865a2043878937413807549b7185983112620b3160, exclude, color 0x94461098b30577bb38476289342568106a189a7316227023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a26b94843728369711780abb96273a48b0694865635121014320, (packedPaletteRows 12 0xaa044cc01a501710828601c09120244c8076084b0215500aa40)) [(0x6473a0718965398a7224657095847a0563198859b913212026370, (packedPaletteRows 15 0x360206900940439014c422a208b0c0a81254052d9016c10b6045b01215016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xa73356146969835870187b298428a970369755641b221021340, color 0x0b2394a8966a351178a408a4b994a5b83648965236121014320, exclude, color 0x654b084815076833596789784112759460b647a212313035280, exclude, exclude, exclude, exclude, color 0x976334a5877a50384074626a94024569384a558116221021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7399a87137854092452b039ab25a8084765a85b46012113453720, (packedPaletteRows 12 0x7c103e00ae811320288885c1219900cc10660432a019480ca02)) [(0xa3b295013587468245827690b74a9087564687939612113a43520, (packedPaletteRows 14 0x2b1015840ac1056042b004140459803c502e210b102b8245b202d8208a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3a9a5012360644567038a7869b075864b67a994212113b73520, color 0x84a55768036279734715971b64b9281aa248b2b103123045870, exclude, exclude, exclude, color 0x13754832ab0b2686a8b97a7629987ab68965356207113013420, color 0x355774ab9b31582246890a14b747389569857b8103212024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043827939842a70664976a25b5858761490a56381612113053420, (packedPaletteRows 16 0x9a085d0222601520278811c24260a0504858124c04a59006c10b6025aa029480aa02)) [(0x19769a7432520869ba08356776585a9746134b895624123013420, (packedPaletteRows 17 0x3a001c104d0222809530049403480aa280111038814421220481014b6404304158088a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x869408154767a4b235690ba8a085b467576487a313112025430, exclude, exclude, exclude, exclude, exclude, color 0x25675a930398a8bb476257463a67845048b9aa6113212047310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13875a992586724b24b9388b25909b845a6436755606113013420, (packedPaletteRows 17 0x38081c0254c01e5009202a8a054422a204d0c0682404112e0254c80a60452a0294814a02)) [(0x24967853529013981670ba587a2a3804759ba8719043521a14320, (packedPaletteRows 14 0x2f0049408698034a002480d202b8813c242a109502496045b011d5016a40))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x388267756446a895493a51a942158762a763829002113513740, exclude, color 0x78a4499b2323b5a6167527b636478059ba76809103921614320, color 0x25b742635386a893741684b7046829757b91891103261054230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3624827b79a79215914a658a54b04895367a93585603121014320, (packedPaletteRows 16 0x3c405d201a8109280490114422e1217084782404051d9016c1026045b01215016a02)) [(0x3b748a9258703a167150b69a2b86408395a89a745023121614320, (packedPaletteRows 16 0xbe001e00a68117404498024a002480d10468423c141e029101276042301155016a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b37892594603161a85a82499340b8567986450023121614320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4688075ba43a0b42911ba387735a8293b76a03855622141013240, (packedPaletteRows 8 0x4c0435201a820d408a9205b04158110c04)) [(0x95ab05873b4a8972811493a03789520749ba84656b22171014230, (packedPaletteRows 12 0x9c102d200e810b404b98054902a28070483640230419810cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x256047a9a0681987349b589b641b8369a035665411225023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x654930aab7624545ba39201295601874965734b68972113013420, (packedPaletteRows 14 0x1b800d900aa405d04265013202a86054212e0a1701478095b20298210c04)) [(0x279a0549725b281681a940584a73408a9574a9756033121814320, (packedPaletteRows 14 0xb010b40809805c502e1807084b8282c122e0891012b6405b04258116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2a638a73525964589b0a2179ba158467a6b739b002113813520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x436a035189574bb9207a38815926741a0897a9b55822113073420, (packedPaletteRows 13 0x98204c01549022210d104986034211a088d024680a3304198116c04)) [(0x1b3606157807549a275389759b2498a165034576a822143093120, (packedPaletteRows 9 0x17c001c105d202e820940489204450122091048))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0ab33564502795267a92a75bb1467a5045b8397162143043120, exclude, color 0x0453a67512706a74379a88b92587b460b6485896113230451a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x53660a98b8259478207536915ba174650a94398aba42113013420 (packedPaletteRows 15 0x2e081700554809a0434a022480d2022848441422091104466405b04198116c04) [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x198232b608b34a7703a89938b6a097865679265446112012430, exclude, color 0x2957452b3170616859a674a2a38679549a387b0043521a14320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1934850a915538a6266249807a8614b395ab8a470703212624310 (packedPaletteRows 12 0x1c805e00aa900f40839013c4222208908458282c121a028d012) [exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, color 0x3a20452983579a6780ba2869219370a61a69565416314014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x38a872569531a908b50428b646550634b892b69596143120123a0, (packedPaletteRows 11 0x3e400f040f300a9403c501e220f10878823c40920903044)) [(0x597338b278514809690ab247456b07935a882975ab14312012340, (packedPaletteRows 6 0x1704054809a085c2106088d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x950b274a48638ab216607982ba743769058ba8947013621914320 (packedPaletteRows 11 0x4e0827010b4805a0425010e4811108386054242a1097012) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x35a9065b860b151785796a924a8246793807a6814813221029350 (packedPaletteRows 9 0x7a003c01450416811528079015c242e108d048) [reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x854a60553470481a92276983397a5a61897506457813212026430,
    color 0x5a67869a542428791421607a398a5746385734599802131016420,
    color 0x74672a5428a38907a9802764645035816799536a5613112092340,
    color 0x0997528352a213a8161075a84797384905a6a4988043721514320,
    color 0x478902a2486a319765a7905a64270981654987633613523054120,
    color 0x364362958927561a812734a5738278043697968a9404151012650,
    color 0x56a519376417a38a67854072a4923985641348699800220125371,
    color 0x7836a8465179025140187aa92560347a8659a8466523521014320,
    color 0x34a75495a08247967063895386a8290361a2a3856512147013240,
    color 0x5904838568132a169a0547a749643879056754a16023921a14320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_1312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 1312] treecertify1090_1312 (by decide +kernel)

private def treecertify1090_2066 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1a8296038869373045b793074957ba89627b84650542151412630, (packedPaletteRows 17 0x15c00aa4055082a820b408aa0214a01e480d14068905b022d6014a80a5205242191806848)) [(0x015893b4264237a469b974a950a265b9b0a5225a5631361012340, (packedPaletteRows 22 0x23400f8401a1044c022500f24089013c301a108f05078243c1121a00ec8076045ac01d5014a4084a04242211810848)), (0x6a5179b3434782037572606a19534168906a4465b912152024730, (packedPaletteRows 20 0xae0055202a84154088a024cc026241310888824c408e1211044880a4340218116b0085404250212110848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5277ba61198383a963983749853b647508465a6012152027130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x376a2359641584a7a9495729157621637aa78b6040310210352, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa499b378684a21746681a06275b2798725b3828b5601341012340, (packedPaletteRows 16 0xad001e402b010940839804ca026481320208885c121a048ac8056102b020d500e920)) [(0x1472870238435064b3986a6b7565b98b586709b55632141012340, (packedPaletteRows 22 0x704154104a043cc00a501320278a054441e210f102884854142e0495014a680532025840ec08a58052a0292414908)), (0xa94293785b2a81746681906275457a872695886b5601341012340, (packedPaletteRows 22 0x2b4007900bc4056082e90134109a041cc02e5005202389004440e20970c0b8485c211e0488c80b6102b020d500e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a24a3487b739782a89651ba6025b6b1089a79165613423013420, (packedPaletteRows 13 0x11820aa0424a02620570c068224340099012c205540224811208a884)) [(0x0a54b3428b73972b882b91872927a6810457b9755613453013420, (packedPaletteRows 15 0x57002a9015420aa0835011a208d084682234091a028ac8096024aa0112414884)), (0x07482382967341769b51429a50a8549602b879675631531012430, (packedPaletteRows 16 0xbc103d081e811128089204480ae240d09048225b40299014c20a6025ac0295014884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x314a57028273b9b498b49a8ba94983a57b84656021721013420, exclude, exclude, exclude, exclude, exclude, color 0x321b5043489a57b17b8a0786a58a65302ba2797124314024310, color 0x2143b936a387948bba92725465605b9a8478a87016212046310, exclude, color 0x31475078872a4568a906548b5442936057ab65a261321017380, exclude, exclude, exclude, color 0x0127833486b859a5649b05689a495670826b956231431012430, exclude, exclude, exclude, exclude, exclude, color 0x568093385a15064a1b08547b969308b456a946b221321418320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02883396a5b7a5b09ba3779ba8967136a87504651712112026530, (packedPaletteRows 18 0x2f040b4802a102ca0124047110488154122e048d01446802308118108b0045202250112408908)) [(0x025371a94548785b6693786093a48399b8054465b612112024530, (packedPaletteRows 17 0x7a002a1055020e500d12018843c301e0a0f0487822340929a006c20a5805250292406908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4800775a3952380aa8b65b49631bb6894056419312112425830, exclude, exclude, color 0x79354687348283a68a646537015a977498465a9012112025430, exclude, exclude, exclude, color 0xa537b4103750a9628b209a44897306574898ab9815232425130, exclude, color 0x6348179a8790857b53560a993846026784465b9212115024730, exclude, color 0x65418683a7ab2693a738a50ab73420986b46510072145245630, color 0x8374208aa5b09137b6a997b4537b4a5b7a45765121239014230, exclude, color 0x03a99247364483597a8b6501b53a5706488bab5214112082930, exclude, exclude, color 0x965a7045670193a216201941394a08564769ab4315232725630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2165937a8834075b584a407898764409156727b96413263023180, (packedPaletteRows 17 0x5a002c10160206840b202b89054242a0a13048b812540529a00ac20b6045b012d2116904)) [(0x24768341783a059198aab0577598490a576b8b165613223023140, (packedPaletteRows 18 0xb01058044a40250812820d280b9015c40a6109505018124c051d840ac08a60222c0112416908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6b448a2131257439a7065485a7b6530b6776887231521061340, exclude, exclude, exclude, exclude, exclude, color 0x12a96b9a46b30469b180319a852b347685576b002412138a620, color 0x0678393439bb505682a2689546485a13909a821124112054360, color 0x587104b963b07676480789b534381095b6a8142213252653170, exclude, color 0x71a9b027a95483b405648254864835b097589b9321721015320, exclude, color 0x694b20141386b783065487928583b9604746aa8321721071320, exclude, color 0x71a60228b07593b869a7889714b8493670487ab312312062310, color 0x7a804825257560a597971a83b8a439671b19bb9012332132580, color 0xb56927a35280758a7b760386943081a6599a8a8112312062570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb36277486184035979871196a8a92368b92644655a02131024730, (packedPaletteRows 16 0xbd005e202f0817820bc041d202a8115108788104142a090ac8056102b0211500aa40)) [(0x1035a364869769283a827741a02479a9a4758465b702131824630, (packedPaletteRows 15 0x2e8007100382059402c902a240710868224c0926028ac80b6101b022d5012a40)), (0x938072a36b285648783977049bb14931749a5465a402112512830, (packedPaletteRows 15 0x4e801708074803a085d02024817108586034241a108b04888125b20295014a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x753286436b9047388147859a92856942b746595102131026430, exclude, color 0x27a4b8a851307636b405748a76b2529486b8668131321025370, color 0x5739186619826745b827963b047b98853a175ab302152023140, exclude, exclude, color 0x769571b8928ab5a432346709658780297b46550012184246130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32008a67698184a977a9317045456971b3048b9856123624213a0, (packedPaletteRows 12 0x3d0055400a8417202a8883421220913014b6405308155016a40)) [(0x01379b43289637b015276a62b945696874a306a985142120a4310, (packedPaletteRows 14 0x2ea01541079403c80962417104b8811c30160486c80a6105b01215016a40)), (0xa238b4967963b693a68b7058475483475109697a1712112024380, (packedPaletteRows 18 0x2b8015a00ac1056010a840930089405c50022209102b8605c1416091704438121b0815500aa40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09a6732987b54871896480945613486057b467b215312052390, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0547789136895a96a349076ab83826905a86465212314024310, exclude, exclude, color 0x473808b19577026b569394a688b537498ba5465212316024310, color 0x0a56391436778402ab86b5796565781a9098a87121323051420, exclude, exclude, color 0xa347873ba7680358ba0465936420a4657865bb4151221021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa631479337482b7858207a9359b4a985b10a4465b512152024130, (packedPaletteRows 18 0x1b8015a00ac4035401a900d4206a0835021a808111078843c411e205304498121b02218096a40)) [(0xb13365877a5ba79366907645926a4254930788ab4941221021360, (packedPaletteRows 16 0xbe005e102f01178041a800d2016600720208882c42162055050a8225320215010a40)), (0x37827860a934058376b10469b4976564982a74659012131524830, (packedPaletteRows 17 0x158803c0455201e8415280b8844440aa180309058425c1202088b024580a5302255014a40))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x573a939847861528415046589b5746824a397b722601621017350, (packedPaletteRows 15 0x56800e6009280a92054808e240710298243409020286c8036105302098092a80)) [(0xa1497726b8735a2359a06548865944283596765b29013210173a0, (packedPaletteRows 20 0xae0056200f0415808ba400d08265013202788424411e20570c0b8485c2112048101446105b022d8086a80)), (0x5283740b73951486a190564784756a9436078b989021321615320, (packedPaletteRows 15 0x36081700854802a045501122415104488154212a0895014b64043082d8116c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x417a635823874989644656b97595204837759580213210173b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0834287a3496738b5299457617a4969102a78a865621535014230, (packedPaletteRows 13 0x178208a1045021a8089202b890144086090d024b6805b200d8116c04)) [(0x032485b9789210594a7673baa98262754a980b6a5631451012430, (packedPaletteRows 16 0xac041d200e840d4103a0444c012501720288a0344422204f0c0684814052da014c20)), (0x938b40a28264257a79807ba97a2986b1790481565613463013420, (packedPaletteRows 12 0x4c801d400e9011280b90114141a089502456402b0815810ac04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37958a1bba9b356285209869736a650847a8708101232621530, exclude, exclude, exclude, color 0x062284a85ab452a7167504614b78986021b6256313785013240, color 0x4368306579194ba2792876554679158ab06b8b8101242521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0955b734372370aa9b81a9b8748a98a4195704656b12132024530, (packedPaletteRows 11 0x46012e6017140b8845c412e205108466802b0819810cc04)) [(0x98b5173435a3708259a0a8b9b4796704695b14656a12132024530, (packedPaletteRows 15 0x47000a84114088a025490062403108a8603c212a091504478123c052da00cc20)), (0x08559b34372370aba976a1b8184a974b86510465a912132024530, (packedPaletteRows 13 0xf8048a4045081a821330068884c4126204d050780a334015840cc08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa4927583a63705873a598182690172ba9456496342115012a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa59084ab89073487393765871a2614279a60565432118012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18337962608a79a269483a5369874a256046550042151214730, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x17532a59879647a6498a36408a492076428a9465b802115215730, (packedPaletteRows 12 0x1c040e011e840140439401c900a240b090b6405b082d8116c04)) [(0x75438691370b5a6b5a3691a3a37b22ab754604651602141247530, (packedPaletteRows 16 0x9c4045402650111408890444422210510488814c300a108502486404308118110c04)), (0x18432956a70b432b93aa76399357675b498204656802151217430, (packedPaletteRows 14 0x7040f8048a8045202284114108a045c480a210b0c0a8285405119008c20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x2658731b84ab86987630479a491564951846557001227124630, color 0x264a3576a95864498780157839519a306495407103227123680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a32b85233975b6749190749167a7853901aa56b42152012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x82b43075978a4b986793b64a501564706b359a895612512012340, (packedPaletteRows 11 0x1e402304118082a8015200e60172023881243006090f024)) [(0x032448a9734b19305a7166572ab572483a7b097b5621881012340, (packedPaletteRows 13 0x15820bc041d081a82174082901244812220d090884234142e090d014)), (0xa2489063638537a84b43704579157467b908687a5612512012340, (packedPaletteRows 14 0x272015880ac1056020aa005480ba104cc01a501312098844c40860907044))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x27383176a8510a64b538a043887a937ba546559061221b27630, exclude, exclude, exclude, color 0x8945763538601779ba0754614589309518a896b221327018340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b752394a82b493b78b45178903686780419b9875612662012430, (packedPaletteRows 8 0xac4026102a9015280990154302a120d084)) [(0x01478372349865307986aa3b29b6879845ab62655621451012430, (packedPaletteRows 11 0x6010684154109890444422204d0c0a8485c121e048f014)), (0x014739727358a83b6b4a5830a59876584207b2565621461012430, (packedPaletteRows 12 0xac205e0806840d404494054902a280712038843c24260915044))] [exclude, exclude, exclude, exclude, color 0x2164408935a77a52a8475697298973645a93a56031621013420, exclude, exclude, exclude, exclude, color 0x427076b615838507597408546824602b87a699b132139432150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6a80493b5243714b5908645b89894560375ba75312612028310, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07382347b26a172059a6387a4956385294670a655614851014230, (packedPaletteRows 11 0x5e202e900f408394014480a20570c0b8484421060a11024)) [(0x0ba8923463a2173083b28ab64965285964a707685614551014320, (packedPaletteRows 12 0xad00150412811740499803c80a6281312098883c40860a07024)), (0x416735497892a03848a920572986102673918ba25631545012340, (packedPaletteRows 11 0x561013010f480694034901a4047102a86054142a0915044))] [color 0x39a220644753198566a78947829a58327989756041351012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x74856595371207486b0876946539104685a6898121342021370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2930b3968145274908546b7269684350b7568a6751321018320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02378b415819564a5839706bb69a7745930b84656a12342072510, (packedPaletteRows 12 0x3d0046400aa015420ba04445022211110298480c1406090f024)) [(0x03277b4158185aba278659a0b59248ab047524659413243063810, (packedPaletteRows 11 0x1d402a840d4108a0214a01e220f10878810c1406090d014)), (0x954a681015a034b358907546b29a5240369a879b8b31221621350, (packedPaletteRows 8 0x6c805d0212404d12068843440aa1815050))] [exclude, exclude, color 0x541a8639357614647b780652957a26478194aab013223023450, exclude, exclude, color 0x065471a2639804974ba895646b8559678b874b81231130327a0, exclude, exclude, exclude, color 0x73892a6b728a399648197604a896368475631ab014721041320, exclude, exclude, exclude, exclude, exclude, color 0x86310863754646937395b925b729754380a8757014221421860, exclude, color 0x57794842056796276a051345a90a639854465a3112332024710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x297339586a1640289b508645b428940523867ab46571321017390, (packedPaletteRows 11 0x5e022690134104a022ca01e4047120b8845440ae0909024)) [(0x24a3305a38104969b1a0764586a27b70523686b475812216183a0, (packedPaletteRows 14 0x27040b4804a10250212808b280a9201c482e2087102b8425c11260497014)), (0x5149976375a7349b43808546829b5264380973b67b01221621350, (packedPaletteRows 15 0x56101704118081a405d082a4809202a8a04c442620550c0a82844122a0897024))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x096a24328a45394781706853a771486095b7958162132072430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x857239819a06a437086459574240a853976957a321421018320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x12485403667527a98339a58796a8924379a5893a5602141012340,
    color 0x0386721a889254690a465a4975735685946309a75a12132032180,
    color 0x61598204372944573a37836a8957398986a474658a01221016430,
    color 0xa1547943838650a618691075482872340795673a6951221024380,
    color 0x0156732a4743a82059a28962297564189675085756a3413013420,
    color 0x053a77918a954803662752a0453684a50674889a9411232621730,
    color 0x0793527613288479596833a0615835a407618465a812142042730,
    color 0x24869803a473a0971a5a9458956743701a5965160613228523140,
    color 0x25a8608a31640475a751447681a7438983756a056913221023540,
    color 0x83a21684697850734a7511475973692421a684659502135028a30,
    color 0x297798368514a08733a6908a694566340a5874355611252021390,
    color 0x1582436796353a827672848975a9480742695465a902131015630,
    color 0x53a4609a687991054457041a2917802485769856a713223823510,
    color 0x614453808a23097a9740564852976380594677899721321615320,
    shareMany (0x79842043a327319a48a7b4679056a9809b8573a66512552012340, (packedPaletteRows 5 0x17880bc203e02268417404)) [(0x81a9048342569785a739aa6270567943027965866521341012340, (packedPaletteRows 13 0x17c00bc8046202f08118208c045e012ea0094801a105d042e8117404))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0xa3871093865a371927626a4959a4874089a154656501282124730,
    color 0x310964785a98a37a28974065863a45a6240784650721231516230,
    color 0x53a739894a68417a2842576096783140659784657001232125430,
    color 0x70981943351752078649a07546a65893064588564a21321621370,
    color 0x864774536235a3104354608a79a959072a6155982911228018340,
    color 0x957332765769140a386195462a845683029474a8a001221417350,
    color 0x6a52a364289715803980576934896904257684658771231014230,
    color 0x64a5907837073155a637856429a463296487084a4811221029350,
    color 0x67a48093673096a753a0874552947290354868654a11221521370,
    color 0x9247635278631560439148492724a788a5976a985601351012340,
    color 0x257943656738083a556988704687930419275a499a12116024380,
    color 0x362a6078579145716548194a782a303428967a459412835032610,
    color 0x2a1968459354236821746075378a97492a158a895601736014230,
    color 0x852890419637465437876a4064a2906258a19a935912157072140,
    color 0x23a4895167358a996a3874366a417175640894657802112024530,
    color 0x9324a3a548379867856679301987251602a984658602114214a30,
    color 0x740a9369a83014797458723aa3168158749a04985621662012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2066 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2066]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2066] treecertify1090_2066 (by decide +kernel)

private def treecertify1090_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1824b07323468b765a81b29a786b99742a679a8b5630431012430, (packedPaletteRows 19 0x56080700554208a0445010228170c098424c112604850125680532015840ab00b5402a8095240a902)) [(0x597a346382a6506541982b298784b3a7986687a37420141013620, (packedPaletteRows 18 0x1780038205c015d04268105280a9200450122089102b8481c212e0a1701276403b080d5016a02)), (0x47539a3242865085481b714637b395a876496ab56720121013820, (packedPaletteRows 16 0xac802600a2840f408390104502a2415110a8842c09260250c8056104aa0194046902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x845940a39b08546178387567b9236174ba73457120125a23180, exclude, exclude, exclude, exclude, color 0x240b510a34683b76b24685998b8a927435647a81a0215765210, color 0x92a4852398062747a6617a878a1746588a19356310493013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8659a24934b5065b647a2b683986413897553ba97b20112013560, (packedPaletteRows 18 0x2340118208c01550412501324008a014480a2049090484254142e048ec0845803a809d2408902)) [(0x9b583170456b07574ab31a76a27342369856a59b4b10221923570, (packedPaletteRows 22 0x2340138209c043600ae8117404898044a002480d20218900c408e121504838094340118410c0835014248212110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x7298b13a943670947556284a1546461b624b7b6350112072390, exclude, exclude, exclude, exclude, exclude, color 0x53b646839580754167149b6832a4938bb754878220121013560, color 0x5829163aa760b7689b2b81a4563a9b57b732979130152052360, color 0x5a77a468859065481a978b28942436759657a69110221023580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2b9365a7a655607b491b7b639434278574b3a89110221043560, color 0x7925968745808a6507164683a7ba3567a16b83b132231021590, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2683a04974a8b95a195b383b96ab58319657a4655610224024130, (packedPaletteRows 18 0xf400f8802c0435201a840d4081a021ca02e4801140b8603c24220a17044181224049d840ec08)) [(0x15437b7a76a9096329326a94358a3572695a74566520114014230, (packedPaletteRows 18 0x701175005a1045022e6001140b8905c44222117104784844122a0248c8086105b02215010a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x6a3380825b98457ab2699138679453549a4655a210241061230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x850594a362773054196827086a73b90b758456b421132812430, exclude, exclude, exclude, exclude, exclude, color 0xa92883753a4140686589495364a99506b4456b001223162a830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x862a72b9453230849918a15067ba5048a657a4685639131012430, (packedPaletteRows 11 0x26201a840d408a92014440a2085102b8242aa02d4808a02)) [(0x7652834993b6a0475197b08576b93420896847695621135012430, (packedPaletteRows 19 0x56100ea00d408294054900a405514088815430121095050a8245411120486c80561052a0214814a02)), (0x07317389a492894a368452578b9a642b60ab5a495621135012430, (packedPaletteRows 18 0x2b10178027a4035081e810f40489205c809a2415090882444110a0256c80b6103aa01d480ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x984b23a5740978783a0a863b65170964a745b56635118012430, exclude, exclude, color 0x077a95854a38347628b3470465a86197361a86b115262021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa3b890ab934224796487268bb178a194b87674395620113013420, (packedPaletteRows 14 0x234015880ac011d041a404114078883c240a090ac8056042aa015480aa02)) [(0x8723128943b80975a63ba328176a3a57648954b75640152012430, (packedPaletteRows 12 0x8c04460092900f42008a01440ae0a1502498095b202d4814a02)), (0x13a87249942308ba747786b9b9673a9864b624ba5630112012430, (packedPaletteRows 15 0xe020e821740889403480822805110a84254091e024ac8056042aa015480aa02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, color 0x235149a7a8b3784587b902a79853487a4a62756031152012430, exclude, exclude, exclude, exclude, color 0x6845b7563b8570b931946a26b42347859743b48110221023560, exclude, color 0x7a2483a93453096865298651985a6a498572a56041132012430, color 0x0491a582875a29767896a3072883094a6349756341126013420, exclude, exclude, exclude, color 0x76383a0958a09645a98178216a205786b657309114223723510, exclude, color 0x039529742847066b7693ba15b31a5b942a96556432116012430, color 0x12750a364b838b45a385b269386787a52b45756470112012430, exclude, exclude, exclude, exclude, color 0x3712a483990b87ba0952aa9872850a477549356241183013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x795280893264ba8697a82695a1329143a68436575640115013420, (packedPaletteRows 18 0x1f400f8807c04550226808728029205c300e1217050b8245c1122024ac8056105b022d5006a02)) [(0xa7827068352493ab3976539b893a61a2674426575640115012430, (packedPaletteRows 16 0xad0056082b004f480ba103d0226481712088244c112e0490c8086105b021d5016a02)), (0x73b6408a9a62b958945a2736219b7159ba6437655620113013420, (packedPaletteRows 15 0x3f001f100f8203a8055042e480910298485c14220495012a6405b08115010a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x16b7308247b3469846823aba2398a49b47ab6562a0116012430, exclude, exclude, exclude, color 0x86539a77342089a193126839738686744265756240151012430, color 0x2378695a813594698bb6a984560485a39314545101242021360, color 0xa3885b373240766b58a58916751468a74265756240112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x164803ba478bb85739536725a6ab5242786ab39b5620141012340, (packedPaletteRows 12 0x1c10560226840d40808a0142126048f01246804b20298412c08)) [(0x1439048a6728b8739a956792568ba942653a83ba5620141012340, (packedPaletteRows 14 0x704094807a0834a02e480114078885c302e0a1704478093b200d8414c08)), (0x69472370b739093823b89a548b51a6712a467456852011b614230, (packedPaletteRows 13 0xd8806c105d202682134089a0214482a121505058245404a18408c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05bb9a695134395aa634763b0329b624068756a141225021430, color 0x5891824736a6a93497a620758367954975456a0021138512430, color 0x2317348587397a04a9b648716465b5968385a65160252021340, exclude, exclude, exclude, exclude, exclude, color 0x8472a6b380a68493b576b23a18971247982785634011b012430, exclude, exclude, exclude, exclude, exclude, color 0x0a842472b6970891751895aa597475a93828756332141012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x78294092a3670b8294637ab61857a6b8497b5a395641183013420, (packedPaletteRows 13 0x158807c0155200e8213280b9012440aa108105008221320298404c08)) [(0x9b32726aa42b08745ab61392879561746583a89b5610473013420, (packedPaletteRows 14 0x2f80138208c0445022e8081140788154302a1215084181234048d900ac20)), (0x283b396795b2047a71b45a387b486172658689575610263013240, (packedPaletteRows 13 0x58208a4055082e404114038814c30121213084a8124b40299008c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x317a0249482b7a79839a57849b8ba391b548156210327014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08712a3ba464a753b5472038b56839a5608427655681162012430, (packedPaletteRows 13 0x7820ba044d0112405310478484c212e091304498121b401d840ec08)) [(0x1382076979635ab9548ba2578a739a54287427565640116012430, (packedPaletteRows 14 0x2704038083a401d080e8201140b88834302a1093024b8095b402d8416c08)), (0x067129b59585b7a3a987a320b83a6a80695427655631162012430, (packedPaletteRows 12 0xbc0426008aa01124049012440a2180f0908828234011840ec08))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x247853a61a06493897950874650897357958a56131242021340, exclude, color 0x13a936b2807a59b9729a6a957b872b4a627ab56440131012430, exclude, exclude, exclude, color 0x368a38b7089aa74b9a0261b9830249b84276556241136012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b19aa45867b53358bb702a8a67974860a427655631162012430, (packedPaletteRows 17 0x118082a801d082a500920298904c44262089102b8483c2122090f024b8094b20218416c08)) [(0x13520268439a675837b7a3b8a7983b8974a427565640115012430, (packedPaletteRows 14 0x2708038086a405d010a501324008a0544226180d08498285c11158412c08))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1ba6479630397847385a9248ab8734a9347569a220116016720, color 0x09863327b73904986786ba1b9818b9644b72956247112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7914203665b906842584bb8a35a9b36849a437568921125013420, (packedPaletteRows 10 0x1f200f8807c203e0816841341008285412020897012)) [(0x152b04689537435a86847a724979b38527bb79388a20131012540, (packedPaletteRows 14 0x2710038209a402d082a8209240290104502e2055090984224121a0495012)), (0x13289473879a034a5694ba85b7768b62497459825620115012430, (packedPaletteRows 11 0x1d200e8407410ba0214a0022813110988444212e0895012))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a05384169a9b0725a276856549673818b6935a130242823140, exclude, color 0x4513a65293885b2aa64b374609868b956b938b802112a013520, exclude, exclude, color 0x2a9839089350765146354685b46874954578976110223423a10, exclude, exclude, exclude, exclude, color 0x98a7a74630563a564b37482a8b13658a4375668220114017520, exclude, exclude, exclude, exclude, color 0x0654389424a98ba8b5356a01b57a0614914a856232618012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b577382356928b644563920914a7170856a96488624113013520, (packedPaletteRows 12 0xac015d402e90174109a045d0116404f12078883c408a0915012)) [(0x192802598376b574a687a329398a2a37589473685640151013420, (packedPaletteRows 10 0x2f0813480b92024808228170c0b8285c122e088d024)), (0x173823468795059a2b9a35484958398b67564a795620171014230, (packedPaletteRows 9 0x154107a0414c00e500114028821440aa120d012))] [reject 0, exclude, exclude, exclude, exclude, color 0x754a31484898370b2761b5498ba67654ab698b5160232021730, exclude, exclude, exclude, exclude, color 0x2547583781960873a90764946589064b39b48b6131252021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x031874a34695703a75b2795b89b64b657a86352a5621142012340, (packedPaletteRows 12 0xac101d0822810740499203c421e20530c0b842441226088d012)) [(0x682870b34704513539495a6815687376598a9657b712214026310, (packedPaletteRows 8 0xac011d012a404f12098882424020a01044)), (0x69287a864517403ab510657885b39349657597b1b312231026480, (packedPaletteRows 8 0x6c0436009ea0134209a081d011e2115024))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28b5a70670685353b814697386b4589aa73187b410221a21560, exclude, exclude, exclude, color 0x2a0a9089243856746935a758a686235a4365738110219569210, exclude, exclude, color 0xa062b3060548985a3a8b9816925819a643756b9124123463520, color 0x45526b60895393ab6815726984a392681a849893102210a1350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x132703a89465897b9578ba53732ba978b4a426575640115012430, (packedPaletteRows 14 0x2b10178201c041d200e8411410298014a002280d0c0682834121a0891012)) [(0x17a8b4832b043a637a5283599a687647a89425675690112012430, (packedPaletteRows 11 0xe021e9007420a90104502e2405110b8845c412e204d024)), (0x796a28a38408b3939a7b3926817ba16a748427655640112012430, (packedPaletteRows 8 0x7c205d04268113404694004502a1217012))] [reject 0, exclude, exclude, exclude, exclude, color 0x137a2326807ba9a8b78297393a687869694ba56440112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36729429507b75b603879a81549708628923656141543013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x349760a898724a45738642a59851736526992867651013a012430,
    color 0x4187630425a299a76a3582697887a649a379215a6501345012340,
    color 0x8472103965a34475816a89827a967a54267729a56530138012430,
    color 0x278143025839776459a4869aa936845a697659725601132012430,
    color 0x12a84023a86939547a785758369376897a66579a5640112012430,
    color 0x7491a32898a380475a374309965a30254a8548676521157012430,
    color 0x23175079aa5306568744027896814568479a49368913212463510,
    color 0x24637a89937108a365137a548989a65795a184566510224024130,
    color 0x13569a48736204a98987382795a7963846a427565620115012430,
    color 0x897a326456320487971a5159a3a85248769495a86530161012430,
    color 0x1783a36989240574aa43753997a8364a785426575620112012430,
    color 0x24879a7453910685a45a3681316978a374697a856510225023410,
    color 0x72865348943aa46395aa928381a65169584427565600112012430,
    color 0x1764038a57a3627943826a3598894734528a75469a20116015230,
    color 0x1237089634592a7a9647a3259a728845a9756a796540113013420,
    color 0x13690a754978a45a35998273872365a8697427656520161012430,
    color 0x1789a456940483a975632785a36898a9274427566520115012430,
    color 0x1274096356a93a648983787235a3957a7962758a6540112012430,
    color 0x144602375a93a359787a63752898678a6459824a6520191012430,
    color 0x188a036465323768494a7a79a27957459a6497255620131012430,
    share 0x3a840139794bb87a55459b31a2b592578469b5874710223023810 (packedPaletteRows 6 0x1b400d9006c4036101b0107802),
    color 0x270a5607486918a836a49153718259a327535647a810224594610,
    color 0x19847a58420654a7a6998267a37892a5984427656530116012430,
    color 0xa9940318483a360716259245988a76558a691546751023262a130,
    color 0x2a890347623aa7394745839258856476851984a75610162012430,
    color 0x2a48043a8549a2796683967593528687a497965a5610121013420,
    color 0x6237894aa5789541436287367a9384506789842a5601152012430,
    color 0x86270436457041339a859a786817aa756944a8969312213026410,
    color 0x2715986a34349a5a94776280935678a47654275a5601132012430,
    color 0x390a5465a7a49389847876257382626947a42a895610135012430,
    color 0x920593682a837643968a3795715a91827a4275465640116012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2068 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2068] treecertify1090_2068 (by decide +kernel)

private def treecertify1090_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0148228533729976bab749a06276a67950bb56415613354014320, (packedPaletteRows 19 0x5e008684034048940449022404512028845c40921210d0046404b042d6014a80a501424421204e890)) [(0x07314285a37929735a1969408aba6487601859475612235014230, (packedPaletteRows 18 0x1e840d4107a040c80ae210908468284c111a0256d00b6405b04216008a80b5015a442d2056890)), (0x42a79b03437520854a7953829684a19867098b746b25113013720, (packedPaletteRows 14 0x2ea005420b8a05c482e2217108b8822c0499a014c80a60832c019404c902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x09683651787450a544738967a9283570391a55a141226023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x53a604639708647b9a7631547b92a57029574b4121123023960, exclude, exclude, exclude, exclude, color 0x0923a86445370663587a93272b4837909a876b6112416028410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x738490528639a2b45b471637a25b98794a5947a85601123013420, (packedPaletteRows 15 0x3e022e8415408694004410a180d08488224c04a19010c08558052a02d210a902)) [(0x3a74504322b8681971657469981a56984abb98755602237014230, (packedPaletteRows 16 0xae001e200f0115480aa105504124041104b88134112d9002c0855404a80912108902)), (0x3172890b584a7b63979a05734986a648b59a594856122b1014230, (packedPaletteRows 18 0xf8007a003c04560086840d404298014a02a40510c068425c12020295012b68053201d8108a80))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x47a122734b25a6b9b4996695a206547893a8556301173013420, exclude, exclude, exclude, color 0x7219a07338560854b96689754686a170a678149123352021350, color 0x35217938467279b898a63a89420469588567964201143013520, color 0x23a1786b74296498798a6a3927047ba389a3b56401126013420, exclude, exclude, color 0x19784082a537b982904ab29b57b5740974a3856323151014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x097342856a477924648912088263563a507b58765631159013420, (packedPaletteRows 17 0x178029a404d042a500720228905c40aa180f048b8095b401d8116b00a5202280ad2816908)) [(0x238b407237488069b9a41967a5b8367594b497b25631152012430, (packedPaletteRows 18 0x2f40158083a10350102221510808823421220a1504888222b02296014a40950152501d2114902)), (0x0a778352659a965a3b4918402367885064a492866421139012530, (packedPaletteRows 18 0x2b8007500aa1055021e500f24049015c48221093050b6801b022d6016a40b50152502d210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x248575a688049573a1207b67430a84695972464331162012530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x310452840b820859767a39466751489a570a47385912213a73210, (packedPaletteRows 14 0x1b01174806a045ca02e1217084b6805b042d8116b0055015a44212116902)) [(0x329a5b0a663907587454b3a6186747024894ab979726113413250, (packedPaletteRows 19 0x5e400701078022a102d0402481714088905c422e208b090784204142d8210c0805805a80812210908)), (0x42593608bb46085794a8b956816341329703b2a45926115013280, (packedPaletteRows 21 0x9a00ac0815082a821324099013c481a2055090b84254142a028701276803b041d810eb0075013a441d210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, color 0x31a622438ab975b8a8790367b614792b9846a49016213073210, color 0x08539549a245609ab471695a676328707613aa2131224014350, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78449062637085279594718574528960a35489a321163013270, exclude, exclude, exclude, exclude, exclude, color 0xa54731364086974769085153a44a957368a5489212216073210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x69370305295a57943a89186740b57a80a67294658a24131416230, (packedPaletteRows 15 0x362007020d8082a404d020a500f20238845c12160896c80b6081b022d5016a40)) [(0x257386478a1405ba37b313ab78ab387985b60465b614221021430, (packedPaletteRows 20 0xc2016021aa00b4805a102d02268081140689034441a211310498424c11260292c8096084b0225500aa40)), (0x81307a98b67130a485b62907467a6396ab9184659b14232427130, (packedPaletteRows 14 0x2380058108c040d08026017280589054440e181709036402b0215500aa40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x8653954896343a911a67138a2876270586465ba014221025430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5792a3436477b19521069846ba732069a7465ba014235156230, exclude, exclude, exclude, exclude, color 0x587939a93711087b2ab2584a7b43b105974568b014232425130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2871594778630942549630a846b27530987a68596431126013520, (packedPaletteRows 15 0x16202b00514208a042d01266015202a8815c120e0256c80a60852a0254816a02)) [(0x32aa563979b80b482465189035b5a847a9b97ba45421123013720, (packedPaletteRows 17 0x18403c013d2022808d3007940345012240d110688234409e180104486082aa019480aa02)), (0x2389707445b8705a38a5b628a4146a5b78059b276431132012530, (packedPaletteRows 11 0x16202f021330099404c9012109705078245b20198214a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x87a065319232370a49a5076965314598a19646012782a581320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3778849951b142b8a83a530b59067458495a75b212313027410, exclude, exclude, color 0x0725664578307946579208419550826bb89459a321134812630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x237839b4782b04786683163ba5973b469a7496285601192012430, (packedPaletteRows 9 0x15808aa044c502a2101044a6402b02295014a02)) [(0x8237594b376a094a5456172ba6b37ba5468526746401132012530, (packedPaletteRows 18 0x238011a008c4046102301118022a804cc026241310898824c408e181708408225b02295012a40))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x43853a787519075495b04862b32a03858ba43ba117224023710, color 0x32615897983278a5b75a7a9862750a695a43864021163013520, exclude, color 0x893153427ab027b55288a4ab9875a849ab87364201143013520, exclude, exclude, exclude, exclude, exclude, exclude, color 0x18696a7472b03829b793b87a89b47486a954694202141016230, color 0x78b8249943606265b195ba2679078b563975856431123013420, color 0x78292453a348655781967a85390697a896a726a401132012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x923766a8a8930b54651053b43a8b98b06a9b5a985421125013620, (packedPaletteRows 17 0xfa00bc01152012840540879803ca01e480f20248903440aa121104476403b041d810ca02)) [(0x832a494627b579a65b196735b5a2607564a437ab5601123013420, (packedPaletteRows 18 0x238011a008c4046042301118023a804c48262113104988114301e0901014b6404b04298108a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x12869843936b2779b4b784a36907a469ab42656302118014230, color 0xb63264755b9084719589376894a556703718b9a112243023140, exclude, exclude, exclude, exclude, exclude, color 0x2b614869a3547274a5968ab7298ab4606387a59301123013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x835b93b02a475096362a170458ab9870a28b94567621134814230, (packedPaletteRows 13 0x139006a101d022e500b24098904c408a180b048582223201d820ac08)) [(0x07ab4523874664a829571390a7a836526a3053b65621147013240, (packedPaletteRows 10 0x229011280b9204c4812211109088425b20258210c08)), (0x068b49268a4574a8295a13a065a5936235b073785621148013240, (packedPaletteRows 12 0x7c2035081a8097300792024421e180f048b6803b202d820ec08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x08512439984a78b2ab73a07b978579a50835b56421153013240, exclude, exclude, exclude, exclude, color 0x134b781a3587803652a2064798a752b15846565026134a24130, exclude, color 0x485274a532b9082aab88195b9a511938ba6b436012364014250, exclude, color 0x5129a6828977a44b96072a189a5b74b698a7936041852012450, exclude, exclude, exclude, exclude, exclude, color 0x4760235394bb0a458b687a115a8775a83bab556231842012340, exclude, exclude, color 0x786588937529601a9a17263ba978263a799a836030151214052, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b3478a5248a36787b19506867435a64507956245621138014230, (packedPaletteRows 15 0x5f000a9017410ba045d011e601320278811c300a1095044a80a53400d9012c10)) [(0x073a4823b24825765b19805a37ba88a930795b735641125013420, (packedPaletteRows 13 0x178806a1054a026404912048822440ae1817090b8421412258216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x832140562489ab6a39786b7625a4736575ab456031128014320, exclude, exclude, exclude, exclude, exclude, color 0x931868a489373aa692a701554650468964958071032425213a0, color 0x04218579738825ba4972a258b779a40ba3b9856341153013420, exclude, color 0x952770118697a3434895a857a46954804358706201123435120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x43b81125886bab4690b439b6a25806473a69806201123435120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a2620b77909a425481739868b6a74765809683aba41123013420, (packedPaletteRows 11 0x46022a900b4208a04550126404b12028842b40158204c08)) [(0x093a27a5684930bb5838b9261573884b9707284a5641172012430, (packedPaletteRows 9 0x55006a404d082681152403848342129a016c10)), (0x724b39a5950ba2646710b6a5a23b9890b47659435631126013420, (packedPaletteRows 15 0x3f001f080f8087c01152022809720238824c24221091044880a4340218210c08))] [exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x93648376ab58046a9102436b8a041975b42585a212173023960, color 0x49386724a489057890a38156a70586473975656221153013420, exclude, exclude, color 0x574461926680b8710349598b3405b4783958b8a232161053260, color 0x2675647714b10a8933089469a3b80b8697465a9131224027130, exclude, exclude, exclude, exclude, color 0x37948211848663450a943854a720795896a52a7021173532140, exclude, exclude, color 0x9842aa2452072b970938ab75890375863ab5456131154043120, exclude, exclude, color 0xb7132078a09a43a4b8a9673b984865709ab8760241132912430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7424b23a78ba59b63920861567385b4076b85a5631152012430, (packedPaletteRows 13 0x15c009a10550222808924049014c4822208510278605c241d9012c10)) [(0x048132b96a7258465997308a259ab8a650ba39b55641123013420, (packedPaletteRows 15 0x5e202b00574804a1025012e500f24078a03c30260a0f04878224c051d8210c08)), (0x983b3528b9047856a97a903215276a6b798478ab5621153013420, (packedPaletteRows 13 0x18409c044e00a2840f4108a045c9012404d12038815421020896c80))] [exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x54a19236980547a8597208a672057a63793a464321164013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x931b7654567264586a390527980584973b76578241123013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x05851369793a274066473a74894a8b854a094685a621123025170, (packedPaletteRows 11 0x468016901740419803ca02e2097084382814112e0287012)) [(0x0b78a569245b3742883b16439047998035763a855921126016820, (packedPaletteRows 13 0x15900aa805d0426808f28039203c80aa2815120a88824422a2087048)), (0xa49b243883750719416539a0b57a66579a1b57685682243013240, (packedPaletteRows 13 0x15a00ac4006102b004342029804c80ae20510c0684204111a0287012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0713389527a68927362ab290a2845430865954675641187014320, (packedPaletteRows 12 0xac043508264047120b8881c40ae1209084b82854122e0297012)) [(0x3894075678322089b67413a6b5627a48650497b85621153013420, (packedPaletteRows 10 0x2f01078028a1045022a8093280a8823c241e1095044)), (0x28b40729789330a546a41a69a563b948560497625631152012430, (packedPaletteRows 12 0xbd0016202b010f4808a1045022e6017280b9013c301e120f084))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x25a603974916837a946046556447a5093745a89113272021360, exclude, exclude, exclude, exclude, color 0x037857343291a798bb058a8b4371980a19b2756242515014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0675442a371b089868976a86723786a01983b56234421013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2a68807547179435b99a8650b9618093657764a33514212026410, (packedPaletteRows 12 0x2c085e02168415408aa0244482e211110488814c242e0913012)) [(0x05187592ba2798686336ba7094a65680934a3648492115701a250, (packedPaletteRows 10 0x2b004f5003a085ca01e240f102b8601c242e1085044))] [reject 0, reject 0, exclude, exclude, color 0x4b506593379a469ab3715a257b23047817ba47a016221421650, exclude, exclude, exclude, exclude, exclude, exclude, color 0x193846a472058aa3575366573478253a5327889026141017240, exclude, color 0x03786a453709a9b95406343715605b171429bb9212619574230, color 0x6357360470ab53ab9207459b95a45016787b69b114232426130, color 0x098258aab7036b736518a837b976398054697b9112295065210, exclude, color 0x1556747678539a82a34593b9a47496a089a26a0023112612750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9314a883a6409527b40b739625867690b8aba5985621123013420, (packedPaletteRows 11 0x462027010d404a9805c80aa280f120a8845c40921809044)) [(0x8416047365b47a25b830978629865a7b4856783a9521123013420, (packedPaletteRows 12 0xbc2025080e8215404b9200450162401104b86054212e0a17048)), (0x89163463754a702b48a0398627ba80ab4975487b7b21123013420, (packedPaletteRows 8 0x5c013520268413408388154241a108b012))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab14668354079294b65a825a8689045b538497b321123013420, exclude, exclude, exclude, exclude, color 0x0287a586a52946519b670a2798890a735698a97331126013520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x4198a30456732269a286736a8198a742895a51295601743013240,
    color 0x07264183a8365a804a4749a576654589a70957633721123025140,
    color 0x2355490a11627768478589256a745a47836438678901132032150,
    color 0x063943297a287864584a15a890a7863509729a565641132012430,
    color 0x0321453467a54678996a857075893670459a98268a21132012430,
    color 0x273640163a8507589a49173696a843427805789aa815221043560,
    color 0x5382305776489a435894097a38a76914a89064656112215027430,
    color 0x27a9563789243085a584184a76a39846579476926401132012530,
    color 0x3a2174965a346980294880539a56708a74648a577621123013420,
    color 0x0a215834346a49875645a890739a69508a6876955621132012430,
    color 0x8a372a643948045968905372162584905a85798a6521163013420,
    color 0x05278349378446a4658936501a97567098a965a7a521123013420,
    color 0x74962435356460789a8793a0818a1640792a68a55211223013740,
    color 0x1a3940568524879398674a309a8360796a874a255622115014230,
    color 0x784930253925a785a6163a70a2589079a459a6486841123013420,
    color 0x82450372a9376a4658197650a369509768a9a7525641132012430,
    color 0x0892376479a86475385a152960a372802982a5875641136012430,
    color 0x25960938584181346a87709135a6746a908347566713225029410,
    color 0x046a72358654a38095649876189644a9350379a59521132012a80,
    color 0x389a20a4a45201738875469a87359469750695715612231014230,
    color 0x694001a2489a586a3583572078461509a74357462712213634910,
    color 0x671456598703571749805469a29842604879a8134831223026150,
    share 0x9389206aab720a37448b67439836a8b719860645b812214019230 (packedPaletteRows 0 0x0),
    color 0x4a956934825a082a426530289692778035aa38755614116013420,
    color 0x7a13294785263890469556a7a783646a759945825601182012430,
    color 0x978443672839a26a1535a0787948168a4711a2945602565014230,
    color 0x532a609346347a58a70721399674246570875986a912141026530,
    color 0x799aa8864508752584103694a72363507a84567a6421124013520,
    color 0x6270583746083a9a9319328783a95976540257465641152012430,
    color 0x43307225680968363a98a475a7891846970749565612215014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2084 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2084] treecertify1090_2084 (by decide +kernel)

private def treecertify1090_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x4a32b76495939528b76a058681237185b43398b76520116013420, (packedPaletteRows 19 0x57001340118084c013d402a9017420aa0855022a808f30008883c41260a1304876104280a9240c902)) [(0x1982463a785b49baa9420385ba2987b5986358475620113013420, (packedPaletteRows 18 0x7010d5009a083d011a600524068a0344802220d108688124301e108f02476103b021d600aa02)), (0xb139539a754841837894056762719265738a73b48410224025310, (packedPaletteRows 15 0x5f002f40178206c045600868413280990104441a0915012a6804308154052902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1436b3978a25a80678652084979576b058736ba55629112012340, (packedPaletteRows 15 0x27001f04038084a40250812810730069011c502a0a15048b8091b201d8108a80)) [(0x94367853342504a67b692084971a76bb90736a955625112012340, (packedPaletteRows 18 0x701094204a045d0122600d20288a03c4822211110438605c212e0295012b6104304298110a80)), (0xa74b336756311589851909a483928a62957b64656b10224024130, (packedPaletteRows 19 0x3f002b40158808c102d201e840f4107a045cc02e5017240b9011c4802220710888122320158410c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x62a845477369324a8b1560772598376a48ba44b130121085320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1b37964250b878593208794785b9a708b698556423112012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70890a3865a35748827629174045616074834a96b613252421350, (packedPaletteRows 13 0xf80269404c90162815120a8885441061094c80b6104b042d5014a02)) [(0x234786891795834bb673a9106745606739b93b585b15242021340, (packedPaletteRows 21 0x58202c085d082a820d30019403c80ae2415110688144302a1203084a82844122a029501246405308215014a02)), (0x8947a0a6358458476237276810456179684a6139b913252021350, (packedPaletteRows 15 0x4600a690134209a040d010e500f20258a004412a0256c8046105b04295016a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb934a158997baa3750257684655167947a539672104120423b0, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa43b905685a22746982a78956193816934a34a765620115013420, (packedPaletteRows 17 0x17a00ac0425201e821730089405c900e404f090884214121e028701276403b081d8108a02)) [(0x839a3b8445ab76a927b5067561278176893947385620115013420, (packedPaletteRows 16 0x8d0046080e900740899015c502e21171049881243012109301256405b08258106a80)), (0x2ba84629458a9b43a83506253b9a6158697796b85630112012430, (packedPaletteRows 18 0xb0049480ba105d042e8091240790134481e20530c048424c142a048ec8076103b02155008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17756a34883b239a708b6b258a43a6876843556240121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x70695830b914514645189637627582478653469aab10223823410, (packedPaletteRows 15 0x3e801f1007802ba4005042e501324088812c302e1217084a640530215500aa02)) [(0x1a29829343755a6875076a2989357347a98b67836540116013420, (packedPaletteRows 19 0x5700070117802aa1045020a600928099011450022205108b8812430160a17012b6405b04098116a80)), (0x3167804657349a7645ba9518827b12b9863a4b876510225023410, (packedPaletteRows 17 0x7a00bc081e020f0051408992004442a204b0c0b8485c1426090902466083302255012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x178a042937a62b656597435b9a8943793a2b7b565620115013240, (packedPaletteRows 14 0x7010d42039400444222109090482844121a0490d0086404308218216c08)) [(0x7a292457384b6285498b0539748196ab136781a65630715013240, (packedPaletteRows 17 0x15c007c0455202a8415410aa024ca01a4805120088814410a2057014264013082d8216c08)), (0x13860379879b2ab6952aa46538495877a2569b675620113013240, (packedPaletteRows 15 0x5604070109408894004441221050c0a848442112090f024a8094308118216c08))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x314472525376958698056ab96a45698b27739b902181301a250, exclude, exclude, color 0x1498a72368564a5640a1359948ba375a2669856230271013240, exclude, exclude, exclude, exclude, exclude, color 0x39546176497158ab708a9267618a67a84b4b7a1220313032490, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73a9034a254583b18712b97aab259892b45592b86540131012430, (packedPaletteRows 10 0x1f800f8087c011d020222110846680330819820cc08)) [(0x32b70243984a97a836b9a736816b317a698579826540112012430, (packedPaletteRows 13 0x158202a402c8082220b102b8485c1422091701458095b0825820cc08)), (0x7238027b3a4692b15a19658aa6937986b475a9436540121013420, (packedPaletteRows 12 0x7c103e00ae84054088980449016404111038424c092d8216c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3655a986a72849b0a4395761494715262745b911203130762a0, exclude, color 0x12877969a345856780a5369823a765aba952865430119012430, color 0x367a6987884a3293b02174b5464b39789834a54110262021360, exclude, color 0x92a829a53a579450183a4437683458677538968170121043520, color 0x84b937a3257b4510539845284619b4877948ba7210123053120, exclude, exclude, exclude, color 0x7951b89354806a837907a43b62573715257688a01212ab25190, exclude, color 0x16204989445b75873726882b5975624bab47565330191012430, exclude, exclude, color 0x1a3718348b759480485a29b73a75ab19a859b65220174043120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32a8b97253468a9b7307369ba1b53167b5a56ba26540112012430, (packedPaletteRows 12 0x9c1015401e500b2020888243026048b01286404308218210c08)) [(0x72390636b74528b19a185396a279b8a546b596b76540121013420, (packedPaletteRows 14 0x1f04158082a4045010e5013240088844410e109504888125b20218206c08)), (0x32970587a54379a843b28935913a817845a5b8276540112012430, (packedPaletteRows 11 0x56080a901741008885c242e0a170146640330819820cc08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x836746594956a4975018937275a3a187644655a130229021630, exclude, color 0x0419ba8378a71397a27804929b7a962bb638a65143218024310, exclude, color 0x06b8741a7710524932684a8356398b60256b75614a852023140, color 0x3754321a65b678b06b58a5a1689685278b7a3a8120213073210, exclude, exclude, exclude, exclude, color 0xb9a6047ab74355ab703681929a2453973674595110226326410, exclude, color 0x26895649b57685409b7a1b7a84a4b7687b9a548110225023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x35b8928aa97517086743702b6545609738a2a9488614312012350, (packedPaletteRows 13 0x7a00aa402d082e5017240b9014c501a2413110988454301a048f012)) [(0x37488432b5a991a612670759486b3296751a9756561023a014230, (packedPaletteRows 16 0x3c405600a2a017480b9402480a22401110888444412220570c0b8481421260915012))] [reject 0, reject 0, reject 0, exclude, color 0x49638037387294b25b67529a9776b4981945356021815013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0153b346b790849a86b5a92a968945609a65856221413013420, color 0x29a63a7a6351807598230649545682678769a78014213413250, color 0x08a4326a98b6102954bb5682a71685a0b849156314523013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1747204564290b65a96bb87495ba7897b50382955632113013240, (packedPaletteRows 12 0xac100e021e8411404694014480e204d09068424c12220497012)) [(0x38974053247ab5781896096a751a46a8975a91285621342012340, (packedPaletteRows 12 0x3c401e082b00495008a043501264817140b86004142e0901014)), (0x78422469354a1736b95a0875a39b89a52866a5745610231014230, (packedPaletteRows 11 0x3e081f0107480ba1034808a2401110984254122e0493014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x865701495862a9173b80647b1a5857a84a875a6324312025310, color 0xa8478b9739b93462ba60a47465673a9b39a7656110282021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x386802a4473297b626b57981a4b38768ba419b765610231014230, (packedPaletteRows 8 0xbc08560212901324008884c30260905024)) [(0x347b0598a4b2236863986b37813ab182674ba6455620115014230, (packedPaletteRows 14 0x1f4013810aa4025021e600f280790104442a1813090a8424c14260293012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x38078a565315a3747297046ba56876ba58465a611023242b130, color 0x461352b2879a793ba3094b179a36ba979728a56012558014230, color 0x356757878392a4696098a17465819436a143246120952021350, exclude, color 0xa47957b84130847b03852538a93609572ba3998121542023140, color 0x39145832847a379a0375949ab18749a1b79a4560125b5014230, exclude, exclude, exclude, exclude, color 0x24b086a6ab938577ba4738681a7b24ab9764556150215014230, exclude, color 0x792049a89ab3872628b6aa1b891837544b76956230116014320, exclude, color 0x04a4378a269051531594a956b389a620a256b56237161014230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x85950a7b374a35ab9417084972a9b245683b381a6910221321570, (packedPaletteRows 9 0x118085a1004c0265009240990124122a0497012)) [(0x164502532a79a337b88b9754ba74593b756a37925640112012340, (packedPaletteRows 14 0x2302038086a80350822820d40808884424261091050b8244c09220291012)), (0x784a3856b308b4647a20b75a15a47930856a3b285621612012340, (packedPaletteRows 11 0x3e801f00514201a044d010e280712098824c21260493014))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x268331a4965a8260947b24519879b4389458656170312024310, color 0x6542709a578318912019846358492458b746598130231764230, exclude, color 0x269658758a4393879014a674567941684736989130252021350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0848652a531a4b3ba874b069b54a891b86aa1b325623612012340, (packedPaletteRows 16 0x7c081d081e8213404698024a01e220d10898823c2426108f05018244c091e028f012)) [(0x1247036a589a1bb387826a4778a463467aba4b8556b0312024310, (packedPaletteRows 13 0x38801c0415081e810d28099204c500222130c038424414260911014)), (0x06433887a97605b849297548145b9a8635095b765621312012340, (packedPaletteRows 13 0x178206a40350806810930049201c482a2085090782454092a0285012))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x39a98452786abb8a5028794715b91b9875a5656240112012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x24178095383262a99578a462757963874696a9485610315014320,
    color 0x41a75208a67323788953249aa87523965a8931455601664014320,
    color 0x43251068a946735a9871a354788a932a769278966510124024130,
    color 0xa247543989860913561a05679175863059838a748712624024310,
    color 0x23a780619945389783a42579419a7574368834766510512024310,
    color 0x7a64230529813a9758170198468a3456425a74659510239764230,
    color 0x1793a6244257583698a52047898469a8965a39866507112012340,
    color 0x2633767a981558437a480185a94568a9734a91374510262021360,
    color 0x1377826523544a3694a7a985a628784a752592476500131012430,
    color 0x02179763468a680145a37495389579387605a6988512424023610,
    color 0x23a98473591478a328069572418a9746358876946510512024310,
    color 0x25a809378349426a9628a79465741a91627a31586530715013240,
    color 0x342a04365679282785a19847981737a9215892a66510534014230,
    color 0x425602459887163876736a5967a92598a14a14789a10323034160,
    color 0x13a845724349a6a3780983a797265897546564926520151012430,
    color 0x27360a897432415a5942a8945681a3779a393a616510275013240,
    color 0x374a062382692157589aa48759986749a31917466510325014320,
    color 0x43327a49958a870268920679a95340a83752715a5611646013240,
    color 0x62a501a973864761453a08595793a2379649834189105214236a0,
    color 0x78840695374615a2682573483147953a6796934a9a10212023610,
    color 0x89374a71a6a57923780249564a651936458564376510212024310,
    color 0x37740915a3986187285782a6499a83454a197645451023202a130,
    color 0x698502862a37345893a7572a49546a43968783964610112012350,
    color 0x633a724929844507849a58a617a38a75329957635601216013240,
    share 0x2754638ab2469b5a543510978b392492368a93b47a10621013650 (packedPaletteRows 0 0x0),
    color 0x9778360a45a957596405813642593827634236896410121328750,
    color 0x3a127a5987295a9842079328a12678594717348a6540153013420,
    color 0x28043639784a7597a8a29568835a9769a515a9276510132012430,
    color 0x4339a57456694aa8760742951a6878903569587a5621312012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2116 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2116] treecertify1090_2116 (by decide +kernel)

private def treecertify1090_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x7352413b987507544897504836b869608b26984bab12113023750, (packedPaletteRows 14 0x1b004520218844c11120493014a6802b08298214b00a5015248292206902)) [(0x07935a7249a726b454366249b0465b10a95168378a31512017340, (packedPaletteRows 19 0x3d021e809530099401c902a2415110a88454408a180d090b812340521a010c2086084280a12410910)), (0x3295a60a997374b5ab540247b94651b309585b2ab841312012370, (packedPaletteRows 16 0x6c801e080a900340469803c9022404d140689034441a208d102a812440499404e910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x0146937a4b350677625501aab956084792ab44a213532721630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2915837443930966825468294b560847a67197b017532821530, color 0x746536975b9081798837026465b82479981ab2b112343045160, exclude, color 0x64890a5960148b8233589a64652587609a562ab112343025140, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0279a1438ba73468a6978407465598a3026786926512551021340, (packedPaletteRows 15 0xd402e901328039200c40ae180b08436805b081d8096b00350122482d2096902)) [(0x43597a67179308548a645837ba8234086196849a1912125023470, (packedPaletteRows 18 0xe8105404a9804c901a4055140b8845441020a0b012b6802b082d808cb00b5015a48012096902)), (0x0a83713499767a6489b725b049a5b20a936ba2576512341021340, (packedPaletteRows 13 0x3500aa1055040e501720288900c4096108b04458122340198410c04))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x83049a407b50754975b78b975423968025389a1132121823570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09419783675a5704a8b536749826bb2a681704658513224026130, (packedPaletteRows 18 0x2b04178049a804d080e82134089a020ca016481512078841c242e108b044b80a2308298094a80)) [(0xa193662482b705797439207856465975038b4b895831412012360, (packedPaletteRows 15 0x57002b4015880ac1056042b00914801a021c902e404d12028095b2015808ca80))] [exclude, exclude, color 0xa397174b6935b0a2b6a06486b880a9134778549234112027360, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x716803ba64a316b9534b579a752a0975b44565801322692a130, exclude, exclude, color 0x0499a2388567676a55714a0b69a470952885965113231074230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x435ab264139708546827798a26b79845790579349a12113083520, (packedPaletteRows 13 0x98203a085d020a6015280a9202c8082281710868122b0819500ca02)) [(0x6a53482623970548928359476b46517b948b78927801312016350, (packedPaletteRows 18 0x2b800d802aa8055202a8415410aa040d012e4051108b881143016120105056402b08115008a02)), (0x67b4114758930854a48b39587696a2317948593ab702125023160, (packedPaletteRows 15 0x36801b100d8203c083d081e810540449010c48262101050a81253202d8206a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0132a4a325b859a9b2575804b59bb27aa982364381414013250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43a1979a63870864a7548697b75204815935643a9812126023470, (packedPaletteRows 14 0x1700474082a022c8082281710808285409160254c80561053010d5012a02)) [(0x1759b346a963075486a143586ba239816405849bb472125023170, (packedPaletteRows 17 0x3a00ac403d201e840f4082a0254a026480114038841c40aa1815090a8422b082d5010a02)), (0x82973ab6365908544b625827ba31a39768465b8a9702115013620, (packedPaletteRows 12 0x8c40260807008942079803c80aa280912038480411258406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x34b7886613b05748a655796ba3025873273b8a5142124023160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b42a4a659670584821079a639b6350b792a89759612141023840, (packedPaletteRows 11 0x5f00171011420ba081d020a4047108184834090d8090a02)) [(0x8645ab86365b08549b1034a64a723908745a543b7b12121023860, (packedPaletteRows 15 0x46009a840d4082a021ca02e2817108b882544086120ec8076084b011d500ea02)), (0x34817a345968950a7a042538b582096178a8629b6512163023140, (packedPaletteRows 15 0x1e009290094204a0454c0264815108a8812c21260a05024b6405b011d500ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x09534a356a8765667403528b4219b0387814989113226024150, exclude, exclude, exclude, color 0x9741567675306845a09b743523801564b68958b312129023670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7430486751a8398251a404566837a529a17285a032661217340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4276903a72438956b9a23194a015608679215a865653184014230, (packedPaletteRows 14 0x2f041742079405c4826211310278603c242e0496d00b6403b081d8210c04)) [(0x41380762389b695a29ab90ba58758b2796051a375651263013240, (packedPaletteRows 13 0x9c004c802620130409810bc020d080e121704498094320298406c10)), (0x038ab32924ab67a91975951470847479031ba78b5612525014320, (packedPaletteRows 14 0x2f20175003a1034901a2817108686034141a089301286404308218210c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4977018b8b958373967834960a3502698724565162124024130, exclude, exclude, exclude, color 0x517683a89549826428770a5232b64637abab636031415015420, exclude, color 0x385679ab829ab46294841387a6103279a59ba56021778013240, exclude, exclude, exclude, exclude, color 0x46579384a94a779151034568abb273906aa69562312b5013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x897b103458085476ab345876ab62349671045a796a12125023180, (packedPaletteRows 12 0x9e0046082690134209a0415012e4817202a8841c240e024cc20)) [(0x1342a02985085457869568277914873169069743ba32115073420, (packedPaletteRows 18 0x1b00555003a0454c01a4055140a89054442a2115104a8814c24260a09024b6802308198216c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8643738ba580491721b2936a360b478a492a707262141913860, exclude, color 0x257a6194870396508324541870435689845a795163212074610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75a83049808541b9a89b7ba7294176505a9b440312123723180, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x43aa528357086475892903a7b97167495a8975846802113413520, (packedPaletteRows 12 0x4c100e012e811524099015c420a1201044b6405b082d820cc04)) [(0x8366a991ab08647b51108b355b823408796b793a4a52121023950, (packedPaletteRows 16 0x9c40460823004f4203a0415011a500d202a8a03c482a211510498603320198408c04)), (0x836a54795b087465a92b03861784192657ab35699a02113213580, (packedPaletteRows 15 0x47001f10118204c021d201e5015240a9015c408a1201044481224050a0256c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x73a685a5987641847974358924601598439a696012123023a70, color 0x0439586a47a398924287a503197604a9a427165112535021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa04678908747254834b26b6a149035875b38a28361212713560, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71b4204668755a9b368a9a5720465089654ab9368231212014370, (packedPaletteRows 6 0x1f400f8209c084d042e6005120)) [(0x02174592387aa362691882a740b8a9057a1748365631554014320, (packedPaletteRows 10 0x12a0054202a040c80ae211308488284c111a0491014)), (0x018a27463975b7a49b83785b604655089a465b8aa631212015370, (packedPaletteRows 8 0x2c804d080e5011240289014440e1817044))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x284b5ab362a062bb3a9560895436541768514a9101328185320, exclude, color 0x273103447688765a81906853969a98106a564b9143225024130, color 0x816a2694783745624783054a99472867a573656031215013240, exclude, exclude, exclude, color 0x8169b47257458978670529b46508695454398a2331212014370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa3597a0367845b2952b534053661794a497b606101212423950, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b7a485294a3a5962567637083a1390574a379655621416013420, (packedPaletteRows 8 0x9c405d402e90174208a040d01126013090)) [(0x3978802624a50a591574a938b8a49578160679355612423013420, (packedPaletteRows 9 0x134209a043ca01e4811120b8844440aa028d012)), (0x37482096b923897515646b70a350453867997ba35612421013420, (packedPaletteRows 10 0x2f10174807a0424a02228170c068485c21220a0d012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x319564a24766489a78387a04658537695a82679021312012340, exclude, color 0xa278479b6431a89395a8746590832b74874296b0123210143a0, exclude, exclude, color 0x0a44853297a65933567926082b1790b84526856731416012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a7b2936b7241a083b68b49794a4a786b90849715612621014320, (packedPaletteRows 5 0x15480aa084d02224047024)) [(0x0683347978529b8a1ba7b24029ab510378949a515621354014320, (packedPaletteRows 13 0x15810bc0235401a900d4106a0435011e501120238904c302e1095014)), (0x37182465a9420b768340a98269a97103856b59815621374014320, (packedPaletteRows 13 0x7a00ac405e009e900f408a94014422e20550c0a8424c11260489012))] [reject 0, reject 0, reject 0, reject 0, color 0x3b74206995283ab877486a9b498376a568a4156012721014320, exclude, color 0x34a80419a97853458056768529675038956a476171224029310, exclude, exclude, color 0x04185898267930ab7761495576793610a463b69231224014380, exclude, color 0x54972562863719aa339588a7607a938119a8736014245015240, exclude, exclude, exclude, color 0x31b6745723a958b0452674ba98704b3aa543b562a1616014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb2366794a705a9537b7580624651053b4a99281b8a41312026370, (packedPaletteRows 11 0x5e802700454201a021ca026404d1046881542406108f050)) [(0x283574a6570496b648682097465a0934875198249731512012360, (packedPaletteRows 14 0x2f04158047a805d0822810724039015c481e210f102a84254112a0495014)), (0x857943b5360367b7a9904158a6826804937148766a15221021b50, (packedPaletteRows 11 0x46080b008b4209a0824c012280912048841c242e0493012))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x69450a138722375802794564a73810651869a7234151206a340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6185045a873a84a4b2724965465b8a73650973682b31212017340, (packedPaletteRows 13 0xda006c104e0096900f4101a024c80822815120b8825c212e0897014)) [(0xa18437978509a4b3592048b546559703b8a68ab97b21312012340, (packedPaletteRows 14 0x2b10158205c023600a690174201a021cc022480d202488434408a1205012)), (0x09352484277685a6575b89604656970b38412867b731412012350, (packedPaletteRows 10 0x2310158209a404d08268107280390154480a2215024))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8341967a570568a209586a570a1895746581a79143232024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x17496802727858a449a53569a393a946578584376502121013420,
    color 0x6a041394687a207687250a185978a560847928145413532921630,
    color 0x4377503188436a49a689056729a926570385a9748911224025310,
    color 0x5684971523987027a9041826a7480437569965a73a12331064520,
    color 0x04678a3997155a06a9753196872a78254a9604656513221021430,
    color 0x3964503721a908646782842975a45856740796435a12113083620,
    color 0x623454785a890a64a19538607957049186a976a58912123037420,
    color 0x367596a39538075472840478a9718502693846954a21214013670,
    color 0x2367808a53916947454913a0a7995074a688a5670711223423610,
    color 0x814693a83284577529a672944569037a8655a348270161205a310,
    color 0x4589834616750854951a7091362a9a2308765a746731224023810,
    color 0x09a72349a9257885366170454153458709a784a95612626014320,
    color 0x6a0a5930363467214a87945a48778514092952860412136728130,
    color 0x24347575960864568960a437a788a601579395a89811223023540,
    color 0x73280284395659a24a96a025869a743a08986a936511415013420,
    color 0x8605637a92a358074a5870825653709816421749a914312412350,
    color 0x7398048a392462582a9723a085240795a16a51695611453013420,
    color 0x0a97395a78915804688341a727642875690a56496411223023510,
    color 0x547801a5368437a9673798409764029568a263416a12521021570,
    color 0x67302885a79a63a931182764465549318702394a7a01552192360,
    color 0x56079415a59268048a26208a15478380267946797912331431650,
    color 0x74471a3686a93a74259862807956419584a98354a901212026370,
    color 0x6a94325a8732250648962857a87157498a37389a5601416013420,
    color 0x86375924239568047a403175a5708436759749689512121083620,
    color 0x786a8503373016926a295748a1943965780578460614212425310,
    color 0x49372625386054a48782637a5a918046759769859a03112512430,
    color 0x3a1067a8590854918a5348768792693174067a497542125023180,
    color 0x89279595240748a45678306138a604375894a3855612621013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2120 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2120] treecertify1090_2120 (by decide +kernel)

private def treecertify1090_2128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x813763940b844ab527650a1654986607845a51649012732521730, (packedPaletteRows 18 0x2340118208c015d200a840340879401c500e2115102b8485b080d8112b00b5014a48292112902)) [(0x64598a310b85347627651b847ba4550684784b950a10232721630, (packedPaletteRows 19 0x36800b040d802a9804ca0264815140a89054442a209510238601c12060246d0096104b020d2112902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5038a4b138b8a3527651467ba1746507486899b410232721530, exclude, exclude, exclude, color 0x3a1964805782739ab679216471a85647b2a9476010532421530, exclude, color 0x0689123769bb398738643385a75706489468747215112052930, exclude, exclude, color 0x67704653bb506ab53309783b14085746458a21a218112482530, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x593a870b3781143962a4258489ba7b4196a874560a1023272b130, (packedPaletteRows 14 0x17100b8205c042e011a8413410a94054809a241708488245c050d8108c04)) [(0x4b23b67a2315a82b7a53185a97ab60539678487b5610421041320, (packedPaletteRows 19 0x26801304098086a805d0826811740469801c900e404d1206888044126091504496404b08098112a80)), (0x128958aba2786a2339177b654765904396758b695630521014320, (packedPaletteRows 13 0x158802a044ca0222811120488404412a121508478094308218108c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x76a94036917b4324527a3835b7a6b7418545615510212026430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa689337ab9488b9a4b35152325986026587724685640161012430, (packedPaletteRows 13 0x15c00ac1056021f005748079011c500e2117090b8425b081d5004a02)) [(0x385279b37b4a647941a61623b87a3026587a2b595640151012430, (packedPaletteRows 18 0xf8007820ac014540229011410998014a01a4813120988434122a024ac8096102b0229500ea02)), (0x9632ab9372a5496b3b451523a8b73026587854a95640161012430, (packedPaletteRows 16 0x7c404e0827010f4806a045cc01e5005202b888444092181504888093b0821810ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17240a67a53385465838692932868975a89475642011a012430, exclude, exclude, color 0x8a51796935a471845a43136789087569659a727120224043510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1397305b472926786ab88695a75b5863497985a35620121013420, (packedPaletteRows 15 0x26200704178043a8025200e8109280790104412e1095048b8225c05118408a02)) [(0xa879363a76ab25b3b52916794560b15473a327855410442021360, (packedPaletteRows 19 0x4700274015820ac0145202284114108a0445011a60132409901344802208309018093b0825808ca80))] [exclude, exclude, exclude, exclude, color 0x52860a7a53958987476824561483976a62394b9310112062350, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5398604736439942b6b254561785b43978b34a2210112085360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x423a8b896947923537167285947075638947a6585620151014320, (packedPaletteRows 18 0x134009802ba8015022a6015280a9205c502e221710808825c409a1816c80b6045b01215016a02)) [(0x31a78630b4958b464658b1927a126078954ab6830710223423610, (packedPaletteRows 17 0x78809c045d2016820f28079203c80962213108b8424412160252c8056045301155012a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x34879a93478218665b58b269026b378995b4656110324024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0384a97b7297b832b4a457b939405a7898a3756121551014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4852024837a69a7b189367b2a915273ba5861b6a5610354014320, (packedPaletteRows 15 0x26202b01114806a0845020e501324098a0044126181304478121340299016c04)) [(0x127a6489483537ba956379528947503529876ba85620141012340, (packedPaletteRows 15 0xe080a810d300392034501a2101104688124301e120f01276405308298114c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x807939413954067762551866137a5608472a9a0142532821430, exclude, exclude, exclude, exclude, exclude, color 0x528393484699025a67b577196b1708269445660023115b18230, color 0x0628934487b2789b47b039786b319b607aa7956134162023140, exclude, exclude, exclude, exclude, color 0x17204574296859b95b67638694a7b25679ab156330241013240, exclude, exclude, color 0x1a70978234689ab86483767943a46287b99b6563201a1014230, exclude, color 0x14576287447a3968b629a736280ab49678a8189320931012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73290387294ba6a94b8a27b17691a64b78968a935640113013420, (packedPaletteRows 14 0x1f04178087c011d202e810d2020882143022120d0125680130809810ac04)) [(0x32980a4395456818b97a2bab852b468a95365ab85620161013420, (packedPaletteRows 19 0x1f000704078083c0115081e82092407888044112180f090a8245c111e028f01276803b081d810ec04)), (0x1b3409266427488b653987928a57853964ba49755650121013420, (packedPaletteRows 17 0x38207c025600aea017480ba043d012a404110428601c2426090f02438093b080d8114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x1658023582a759a74796aa829674a8654978356340121013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b4902a254286749a78739379a57389b4656834a5650121013420, (packedPaletteRows 19 0x5f002b1003820ba805d082e8207408a9404c901a40511100882543022121508428243404a98406c04)) [(0x73480823b44ba6ba9692baa16921ba4985669a535620113013420, (packedPaletteRows 13 0xfc007c403e081f010f8047c011d4022500d20208822b2011840ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x748a69b31875a615937482598352107986465ba130224024130, exclude, color 0x2614234ba7b81b8a7a748546068a743b578b289130362062310, exclude, color 0x93276435b087658a708871b5604872b52865356141b23023410, color 0x3497382798498566a731725601695748a568956240113013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1497038b65b278533862a9748936bb97658246ab5620114014230, (packedPaletteRows 11 0xe0212a01541099404c9026404110468483c122e0495014)) [(0xab499875349a2168824b7a32156270a6495637415610563013420, (packedPaletteRows 16 0xac1056022b00474808a105d042e810524098a04c4426210110498813c2422048f014)), (0x7394209b83b2083a48a76849a578bba593019a625621551012340, (packedPaletteRows 11 0x3e801f10158087c0125081a8205108684844212e048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x379a0168b846542a72346b61a463a7b987b9aa8140212023710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1898039b4a577a5264122ba936bb5a48976ab6875620451013420, (packedPaletteRows 11 0x4e8007004d4208a0824a026404f14008825c211e0917024)) [(0x1a970263648b24b948157b8ab78854a3679398415630721013420, (packedPaletteRows 8 0xaa104cc01a5001104286034240a0907012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x293758a581b683ab9a686b3a7b01b9678a46576130225025130, exclude, color 0x453a967b571280698137b59506983752679488b121364024310, color 0x85b5387a496184776296845667415039294679a012312025380, color 0x4876390ab395841863786256024687956547997110223523410, exclude, exclude, color 0x13b058974b573927345b2625a31698578734956290614014320, exclude, exclude, color 0x429034797358b267b5636826515b8947a189556120713013420, exclude, exclude, color 0x938479b45b2878b455316769058a349221938a3120571021470, color 0xa6470326b1745b5437ba445603a978655ba6296210312512340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21a3078438679825ba849a49a6770934a85649575651321014320, (packedPaletteRows 11 0x56800b10058087a02348082281712008884c301e048d012)) [(0x247307b4692a1b9838a96b8a6279b8376a4b86a15610321014320, (packedPaletteRows 6 0x1290154104a043c80822093024)), (0x21650764384a9382ba79564982680ab9764a47385631521014320, (packedPaletteRows 10 0x2b004f4109920348082280111078481c21220495012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x20b83503687617978579a89b6397ab1568456a511023292b130, exclude, color 0x02313477a6948a5896804456591630a796a51a5172352021340, exclude, exclude, exclude, exclude, exclude, color 0x9336b47467895a125375ab868570349147b5808120162923460, color 0x68a70586116574a23147b54805983467a346894310252723610, exclude, exclude, exclude, exclude, color 0x27379a8240a5b93ba0789b27307b59a414ba556451321014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2795069aa7581bb4a863b41867487046a59436573910212426510, (packedPaletteRows 12 0x2c103d0822808130099404c9026404b0c0a84844212e0491014)) [(0x3b98a094472b6a15737a8b674290457386989ab45621321014320, (packedPaletteRows 12 0x3d00564006840d408ba024ca02a2415108a882041102028f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6785349b44367529b23783965b075a91464659b110212028430, exclude, exclude, color 0x713484aa927966593a54972a806743a99365756021821014320, exclude, color 0x3a890849b67157376a44796b045739686875b56221321014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x379084a95265a6a837645928a46973588136a56120721014320, exclude, color 0x0a4868725a395137805679283957a0841385a56421721014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017335973a2b98b59a8764a8b764980573a6498b5621a21014320, (packedPaletteRows 13 0x17820ac040d0812808d20238a05c4812208710228604c240a0917024)) [(0x73a40b824925a36b131a8b4a569b364a859913545690b21014320, (packedPaletteRows 12 0x7d003e201f040f8087c023e00a29011280a9011450022085048)), (0x08a379249b68a715734b8a97ab239408567b87455621321014320, (packedPaletteRows 10 0x2b40178021a1045021a481520268a034300e108d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x635172563a83b7b84b75a4560849753183ba297120162082360, exclude, exclude, exclude, exclude, exclude, exclude, color 0x014a76339a26597745928a964970583a93a4856821521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x03197894a48548367825576963a195607482a471a612532021430,
    color 0x901a36734685318a48a975824162a903456758a45410227627310,
    color 0x741890324895a63a67185a62a95a4583796956a45620321014320,
    color 0x2a73134748198a57563979a39a5830986a1754566510224024130,
    color 0x18954a234276274878a9a3659758634a569369586500121013420,
    color 0x3296a0437819078597a687964565167a430a68514512352021390,
    color 0x7123485a2948a96396a3958a6724039a5865364a6501821014320,
    color 0x0a24198553989a714631a7785322a304859879656516426023410,
    color 0x01294978473a355683a968785a93a459870835476521a21014320,
    shareMany (0x17274a3829868425ab459673569b7035946784656530121013420, (packedPaletteRows 5 0x38207a4055082e8217404)) [(0x136308ba724645285ba7875a9453aa7265b83a966520141013240, (packedPaletteRows 6 0x70413808ba801d20228213408))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x139a03267249838617469858746a4856937978a16520551014320,
    color 0x2676034583978554a9a214398a441569a87754288a10132072530,
    color 0x1349857a63457292848265a5739079a4853634975620116013420,
    color 0x1a780482679536729265873aa3598968a75459a65620114014230,
    color 0x1839027a74a846825a49863965aa39465879746a6520121013420,
    color 0x4735082472362958619a798953aa38957469a8655610421013420,
    color 0x3a98092372642a6375584a46978a4385967815a96510721014320,
    color 0x2465573837a9653a298546986a37190486a493120610712a24750,
    color 0x18653a8734738a3a799546a245604a75968498675620121014320,
    color 0x36970378581aa193825a28574a96565a148795467910232026130,
    color 0x7913376265a728a99825450282147483679a469756013a5014320,
    color 0x3a69031857918754427626a854696473a81a43977810252021350,
    color 0x03549a273519215a6467384751686902754a96857210423863910,
    share 0x65a8591447458682732375349a1968037547a968b71021202a610 (packedPaletteRows 0 0x0),
    color 0x8a699498633852713817a5452670753a698a35765620121014320,
    color 0x6408547a394726a189197837a688973456a958a65620151013420,
    color 0x8390653847092515737986648a7a7549860496755621321014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2128 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2128]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2128] treecertify1090_2128 (by decide +kernel)

private def treecertify1090_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x51827b68a3403578867a90426139b4a75064a465641223105b830, (packedPaletteRows 16 0x5c102e020690034209a085cc02a501311038845c4126121305088123c05260252c08)) [(0x064a39348277b9543657278093b971659b0464651521112062430, (packedPaletteRows 13 0x15a00ba0454c0225015240a9014c4822180f044a6104304298110a40)), (0x7583413a8290654b6a952ba938a96b39b8a70465b521112062430, (packedPaletteRows 15 0x3f000f40018407c083e0216900b4085a0244a002280310898223409218410c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb75390a583b4068961b91a6b53295986750a84295634181012430, (packedPaletteRows 12 0x7e005e102f004f5007a403d081e8205408a901245009820ea02)) [(0x02371a64b5a49b3867ab1895703ba8705129587a5624139012430, (packedPaletteRows 11 0x152022808f24088824c40ae120d024a61043042d480aa02)), (0x143a868987b907b33954072365796260879b56785624115012430, (packedPaletteRows 11 0x56802f0055300a94054902a404d12098605c04a98414c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x1a3488695270346b945728567a29087a85a7656324115012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13297248a7203a9649836a37b86757568a2856a95604151012430, (packedPaletteRows 14 0x704178083a044ca00a2105102b82404111e0491012961013020d480ea02)) [(0x1859749263a03469a8b7725a39a85b4a796248595602131012430, (packedPaletteRows 16 0x1c1035201e8211404694024480e2117104784804112e028f012561053022d480ea02)), (0x1a5973b8b8473b4a48952759693780495788452b5602131012430, (packedPaletteRows 16 0xae000e082aa0154202a0835022a8093280990134421e180d04808222b022d480ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x132978367a369794a263aa89570a78698546756404181012430, exclude, color 0x39ab17023993aa569517078ba505674886ab9b0621232851630, exclude, color 0x1357a874b364a49857b68a823704857a6487256202131012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x074b383215739876ab286035972b448607965a975612145042130, (packedPaletteRows 15 0x5e802a841340819405c901a405110888811c122a0485012a6085302254814a02)) [(0x08572921b36673051a38657924968a78460498725631145042130, (packedPaletteRows 13 0x114808a104cc02e5013104b8605c242a0895014b6082302294812a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x32a143797578962a8953a85694495078673845602116a043120, color 0x7435961a788ab982415901697405874685497ba321232041830, exclude, exclude, exclude, exclude, color 0x80945a0b9503a48451ab249a948b756025b987b312131832540, exclude, color 0x172808a9b34067a642b7879a63a629808a49656334191012430, exclude, exclude, color 0x891782a940265a79240677452b0b594a6547356313156043120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x239a71237b948ab4760a478b6ba9296b7a383ba95601124043120, (packedPaletteRows 14 0x2300474803a040cc006241110268244c1126048101456102b0415810aa02)) [(0x781a627365b18238249265a4b49150467585a4974b03312086310, (packedPaletteRows 18 0x1f400f8209c083e02170051408a980549016405710828810c30261213050b824040525810ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8132596649ab547a2307ab991b766198b9a3656042213013240, exclude, color 0x4397589948b47627561501864905764857b198a231232061730, exclude, exclude, exclude, color 0x342b197378aa46807a6896a73b98a6728962456201134042130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a3139579452a6036591806475562a80869a2789b821134024130, (packedPaletteRows 9 0x15480aa084ca00e2111090b6803b082d8206c08)) [(0x975a40656478367ab283273ab038ab10b84a55161641212025430, (packedPaletteRows 14 0x2780139009c204e082702138087a103d021e809124048904430220a0ac08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa1493698b347a9276502a1855384b65084748a798901232721630, (packedPaletteRows 15 0x56081701174800a080d022e500714078605c241e090d04448095b402d8408c10)) [(0x0358784669a9a8b1a9192370a2b5728057a479b85634151012430, (packedPaletteRows 16 0xbc1056021ea0074803a101d021e6009202288234301a121304898225c09298416c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x268a9047323844752517689849379471805640b106235156230, exclude, color 0x049935737a20857a98a149528772a980a648765114325024310, color 0x37a19ba53743aa2576190b7946065748649179b251232461530, color 0x308576a63974845469351854962785609a658a9101223123740, exclude, exclude, exclude, exclude, color 0x0b418353876a5895b53a069a59689b689a62bb6221113043250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x835b19978607a3a3860a472974a38420578274565621156042130, (packedPaletteRows 12 0x8c011d04265017240b9010c481a180904448125b082d820ac08)) [(0x135724b694065869ab078923a8b69920a8682b755634115012430, (packedPaletteRows 15 0xe020e90074203a044d011e5009240890114422220570c0b8482b081d8216c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x364a58a940735179628796a798a629a59a67456021134042130, exclude, color 0x96813a9b80a63b3a14b253b589425b9a2547656021186042130, exclude, color 0x9637487aa49b289271a4014976058746a8b194b361232021830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09197b43806a4682b478a7826b68a7b0879b656321134042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a66754b2780b36487a09a2847ba1807565a3879543112012340, (packedPaletteRows 13 0x58026a805d200e841528089202c809a240d10868815c2422090b012)) [(0x0b2815ab64a5746b946736809a498a94082835247921117082560, (packedPaletteRows 12 0xba101d042e808528038880c4216180709038282c112a0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x06875a33b2a8407b4377642a351b5680236851942111a062870, exclude, exclude, exclude, color 0xa230b59835367b58a56a2947184035979248b19041112742360, exclude, exclude, exclude, color 0x74940294980266b1530685457b086547a569186121323537920, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x082465473b8473099873b975a12b819864079b285632115012430, (packedPaletteRows 12 0xac0435402a810d300689034441a210d10248605c142a0917014)) [(0x8ba793413a94580b26751a47649b30876455948b7a01232521830, (packedPaletteRows 13 0x58203a405d081a8117404a9205480a6281312098883442262083012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x09a1624b5735496b967a018a377b0a194725656234156012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x024a5b644790a98536895b19231a984089a4256332115012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb5163409934890ab652018547a9b308654747519a821632b21630, (packedPaletteRows 10 0xf2017810bc012d0222480f108886014141e0905012)) [(0x7356934ab67094254520763aa15b618076568b798a24113013420, (packedPaletteRows 12 0x5d003e0226a017480aa044cc016405312098844c412e1805090)), (0x2b13843ba457540839902ab348a190856475a7246971182072530, (packedPaletteRows 10 0x268217408ba0254a02220550c098483c12260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x368743a7520a4b94508a51ba9254086798b73a5221113083420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9643158b736904b579204398a498b087546586477b21112062530, (packedPaletteRows 12 0xac044e009a840d40889405c480621070c028481c122e0485012)) [(0x1478b2673a0935876403a987392a89804a6246755652115012430, (packedPaletteRows 16 0xac200e021290074089a025cc02a481714088905c442e2117104b8813430260485012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x60849a8432605276584219a951a85a894096570131432521630, exclude, exclude, exclude, exclude, exclude, color 0x8453794aa98452658268064a93085647579147a101232621530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x08721739a48954874936820a1a5236a4081a46575632157012430,
    color 0x37254604156a754798186240961a40a9857a58798921332031540,
    color 0x869a5a343594085a728926708393a8104695a4655711212026430,
    color 0x126480858967394a9a4307325839a7570895279a65a4112012430,
    color 0x0a394a4537a68734472629186058a7609858219a5611532021430,
    color 0x1a57806a68903647894579a52a398478960942785632115012430,
    color 0x3495a0a983696845767215401473a05674868719a521232071630,
    color 0x820162907844569731536490654790568474a982a931182752130,
    color 0x82344018a593965867a90a87629563a79a0452695611432021430,
    color 0x06434819738a75a5768953a0372a92a068492a575611825024130,
    color 0x196820a5803a454978a723967a368859760524786534112012430,
    color 0x05463298737986a8952970548a375769048425a66511132042130,
    color 0x49a835826540196827a95037948a7450756935a87612213013240,
    color 0x23058647a76309a47825490182a375608476719a9411532821530,
    color 0xa97536814a8026438725479a63798560748289a69011532421530,
    color 0x4a07631983635a47651098a2795a8a80947925745821632421630,
    color 0x851742a96364055a41906847a385909687a698727421132032150,
    color 0x5460383948690a1869a7012449a53087546927457a21132562830,
    color 0x9a890587a354839637166073915362775a0486452612221015430,
    color 0x3958637241705419248a9068a754674086587694a612213053210,
    color 0x3227604a9760349a4895a728a96358526a9759865614131012430,
    color 0x2554786334747905a50a7968839a2684a9596823a912121016470,
    color 0x096517a8379734762594168043896560847a81428021532421530,
    color 0x796341460325691a095438709527a253786a67598701124a24103,
    color 0x25403994839457876a08725663978a86041742895612135012430,
    color 0x1a3769a3423647782594185086a19570846497a26501532821730]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2180 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2180] treecertify1090_2180 (by decide +kernel)

private def treecertify1090_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5743813b8290976b9764280561598a0981457456b623112072430, (packedPaletteRows 14 0x2b008f408aa021c90124055104a84254112a0495014a61053022d8094a40)) [(0x6a99571b8273089424750b67b7346438092651645b21531031270, (packedPaletteRows 13 0xdc00aa8055202a8415410aa04250126405704846104b02218090a40)), (0x01798a8662a350472465407676a9853409278b758a21931531260, (packedPaletteRows 14 0x274003500b90154502a2415110a8822c210e0909012b6105b020d8096a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x74824b39686705ab805688ba7460129547364a5113213043280, exclude, color 0x384b5686922045b56b40a7695a4710a892918a8121336031450, exclude, exclude, exclude, exclude, exclude, color 0x02873456943a7a531896079a866170829a4655a123124098130, color 0x67a7386538a5454912860a95829504278a46510021131276430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x16837724ab8035b99b43b3978976a49786a249855602112012430, (packedPaletteRows 15 0xe021a900d41039403c481e2049084082824112e029701256102b0215480ea02)) [(0x18247293a7990654654b750839b6706ba79b85765643112012430, (packedPaletteRows 17 0x3808bc0145402290114203a0445012a5009202288814408e0917012a61053022d4810a02)), (0x12487974b6a603a8a53b750939a67097468489565623115012430, (packedPaletteRows 18 0x2b04038082a4015040a8111300b9403490262407108b8605c212a048f012461053022d480ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x87630064285495b89057662418916048b9184a4231325951320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x025613a5b74498729784a90b8b51849a05774a855623123013420, (packedPaletteRows 12 0x3a8034c01a500d24069011c40ae109505018120c05254814a02)) [(0x025a1b9543b394a767b47a0b8751847a059947255632132012430, (packedPaletteRows 13 0x15a006a10450226404d120b8825c40a20903024180a5b08218092a40)), (0x09431a3767849a0587ab1b987832854a710b54875623159012430, (packedPaletteRows 13 0x178026a404d080a808d280b90154442a20490c028421405118414a40))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x316677895450879465a09a8604956a282891680421331231470, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0831795457849a6a973809a51560274a6724556223168012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1347805a62ba06b847298789b32b78654a09537a5623151013420, (packedPaletteRows 13 0x15840bc0235200e808f28099014c40aa1815048b8125c05298110a02)) [(0x02371b92ab9495788735809785218405a976583956421a3013420, (packedPaletteRows 18 0x2a9005420b9803ca012480d202b8a05c442e211710468812430060483014680953022d4816a02))] [exclude, exclude, color 0x1247879653a0847b83a0978b5302a578952a756432151012430, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6380589465072b9b51904963940785a635647a8212131436520, color 0x741a2809165386446a98537138a47056a645860012732532410, exclude, exclude, color 0x1598bb4a20687a287057ba2909b7846a4a75b56642115013420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa327b28a8a6435647105769865753467a98b58341601121048320, (packedPaletteRows 18 0x1f40158209c0456008e90074209a0424901e4045108b8812412160481014b8093b0809810aa02)) [(0x3928b5a9a872467461056748725654793a8b95341701121048320, (packedPaletteRows 17 0x7c003d001e081b00934209a084d0222601528089012c482e20450c0080a5c0499840ca02))] [exclude, color 0x1835732b94685465904879874351847924756a7203116062530, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x32a5b179ba745847a98a749b408379ba198b465021321041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x043675298a7a73b93894b560198359170465a2a95642112012430, (packedPaletteRows 16 0xac205d041a501524078903c441e210f102886044212a0917014b8095b082d8116c04)) [(0x1b78028aa2730b4645632a9779358685b4a7097b5643112012430, (packedPaletteRows 12 0xbe000e020700974804a105d02225007240688234050a0252c08))] [exclude, exclude, exclude, color 0xb851726434605a59b0798673a998b5724378b492311210375a0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x12548a5348467763b8b65596386084b3a7b2aa7032112012450, exclude, exclude, color 0x0a75183a6380b79432ba4b467a382957a01b756421551021340, color 0x0739341a8645b79892525607498680b2396b756121345021340, exclude, exclude, exclude, exclude, color 0x08a67894356879463450a62754274950837a9b9131221021860, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x064738a948b156a59b874092b7829305786b78655631224024310, (packedPaletteRows 14 0x2b04178026a1035021e500314038901c40860915024b8095340158416c08)) [(0x0941a816837b75657b485072b9629506837375465631224024310, (packedPaletteRows 19 0x56402aa0134806a104d042a6011280a8a054482a2215108a8821c40ae1817050b8225308298114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb9473a14351686918a04926897827063abab807301224624310, exclude, exclude, color 0x041483bb7391a73ba8970a259790538a37a5456251824024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1744b285790a8b298709673865267309548a5b435632151013420, (packedPaletteRows 20 0x1c105600aea00f40849402490262817120b8885c422e209510268424c121a088d024a8095308298114c04)) [(0x1b474765aa092889263807289ab0738b546958ba5632151013420, (packedPaletteRows 15 0x5f002b08038206a405d082e820d2807901245012204d0c0a8221c04a98414c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1280a6b330a84a79373269386bab896028b7a56449112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4815394a7b32061863970567571899065b8b8954ab21324024310, (packedPaletteRows 11 0x36081e900d42079405c808e209710278421412260297012)) [(0x73a84a1796353b04169b08562b79ab3a947859646901226527310, (packedPaletteRows 14 0x1320058087c0125400e8409300a901244222204b0c0b8422c12160897014)), (0x1b83703aa8497b456978359028953029a5b452b75642117012430, (packedPaletteRows 8 0x1c0455201a8405408892044809a240d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa635b824a850436863797175a974b85a2475698023116012430, exclude, color 0x713b30642884b948a075662b87a930788a714b0261321a71320, exclude, exclude, exclude, exclude, exclude, color 0xba9439156310ba496a756247b9308247725646a051326425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5374819581b6044a13879a6a53896a25026754b521324029310, (packedPaletteRows 11 0x3e4012841328078a03c481e210f10438424414060911012)) [(0x0647257394aa860574913549ba786a92450539621921181082670, (packedPaletteRows 11 0x56101a900d4203a0845010a6009202b8841c142e0907014)), (0x0538250aa49670351496974bb8946b92a70732b68921151672350, (packedPaletteRows 9 0x1548039403c8086240511068603412120893012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa6410783a505739985289a6748568971a046527132232064130, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0173a48984807a479896447969a532802561776521321021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x73a0985442539a5b1087658768a43075936541b261121068320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa08b2734742906ab45b69851a821480976536ab76823113513420, (packedPaletteRows 11 0x4e101701158047a4005041e501324089011444160917014)) [(0x0ba537249ab283967b6901824a7496570ab139675614521014320, (packedPaletteRows 9 0x15a003a8045022a4815202389044420e20850c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x20706a459335a0447ab97687399745a6b0456b9131221621530, exclude, exclude, exclude, exclude, color 0x4b26938673358913876824a77895b4605a76917051141042530, exclude, exclude, exclude, color 0x53b386542409b457b068697307149568a956290121732621530, color 0x87b40a33855281496057619b5a596038ba984a724132402b310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x526a14a45869023479086778524406793859b854b931121085320, (packedPaletteRows 8 0x7c0455201a500d202189054302a1093012)) [(0x13697427b048b645838569b8653ab4957609758b5623112012430, (packedPaletteRows 16 0xc200e02070097408aa023cc01a404114078903c441e2115104a84254112a0491014)), (0x07b5638b94960737682598a18b3189765b0948565623112012430, (packedPaletteRows 13 0x17a00ac041d081e820f40849205c8092280d10848605412120885012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4598587623409153b0876679857069b845b74a9321121047320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x796532876a8570648a043881394405136793a945a912212053680,
    color 0x8369705464841a97a293276079a830517a6484655a13212028430,
    color 0x26a89023734385a9974805674589239a05856a74a411126056320,
    color 0x379062572834086997436a97465580a7164a54828a11352142390,
    color 0x12467278a957a49689648538a524053781a953a75603129013420,
    color 0x023592a86878546a454609a697237459068786939a11121043520,
    color 0x962560344893a587410758a8967745830963a7941521121076320,
    color 0x94a88319a865014314976708276a902369a856547531224026310,
    color 0x03474819a93a0775839a68826a929758360638745611224024310,
    color 0x042835a4667a09a95827981a92591875460849655673113013420,
    color 0x19374534a408a6a57808398a2977960854a684755622113013420,
    color 0x9687438aa955230735a107567a569093478689741421121028350,
    color 0x8476432927310578691a085628935609a87a78149a51321064320,
    color 0x7428607a983a39464965801a93701a24879854965632116012430,
    color 0x489330578a6a21655869402a61907293865795a85611324024310,
    color 0x56196485602875437a3409a712480914657784969a21323031820,
    color 0x2a48479633092479310867a649563907845876341551121086320,
    color 0x654820138a77a98434970851927a359462087546a713221095430,
    color 0x24a167389a5834567954180a386977a4965456275602132012430,
    color 0x26897095a8743a85587364a0546053649a73a4259412112012380,
    color 0x2586501a7814a0656407916397834089756a89249712332432510,
    color 0xa374582a69830a394105679a874407936a8859341721121048320,
    color 0x4aa2587693456885936829913a71927a0452749a5603116012430,
    color 0x34732947a87605a856085929683609a8471952465612135012430,
    color 0x638025968a849737567a30197a5019746a5257465642112012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2192 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2192] treecertify1090_2192 (by decide +kernel)

private def treecertify1090_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xb9520781569086431939a08567254160a475b857a821363732190, (packedPaletteRows 9 0x17c00bd0026082f01094209a0414a0122408c10)) [(0x59483b6218761a39a7287960a62470718a4634657a12349038120, (packedPaletteRows 18 0x17800ba005c102e020300975009a405cc0224057140b8905c442e2101104b6105b042d8116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa1682475815b9a68309469b28735b0918a46560012324534120, exclude, exclude, color 0x36107a2a7908625895a9087671549865a19a484412363531270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723a896b3a68754a5802478915946687a95b95265604112012340, (packedPaletteRows 17 0xfc007c100e021f004548099801ca02a4047084082844121a049701236105b042d8110a02)) [(0x37669847b8a08645a1981a75275b45397601a59ba421221053680, (packedPaletteRows 16 0x3d001e040f0107802ba403d0826820d28069010450222411108b8424c14120496c20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x96387b93261364b83024789a1948719a658b656204712012340, exclude, color 0xa37962546a07675b908352ba746478a9b94a7541321210b3620, exclude, exclude, exclude, color 0x8164985637ba29627504859a16045986456a9ba331212024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327859847b10baa69b504298b544ba08571147566812339031720, (packedPaletteRows 13 0x158203c0215080a811120298a04c4096120908448123308298094a02)) [(0x93a65a2954b0848b75248ba7456179385a072385b813112072340, (packedPaletteRows 15 0x36802704138109c011d081a600d280690104502a20450901842330819820cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x8ba57233790874b58234a85a8443567075ab991192112043780, color 0x68347515a208724b8014616478409562ab647b5321253063810, color 0xa1637455890874a985a268946930a5847569342231212063710, exclude, exclude, color 0x085497b4656a698681097345732a80542984557112336034210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x647153987540768915539828674928165a4a3946b401223023170, (packedPaletteRows 13 0xda006c105600928403202a8813c2402088b012761053022d808aa02)) [(0x6734aab596708657823287b1574184035692963a8542112013670, (packedPaletteRows 13 0x17808aa804d20125009202a8a054482a211510408285c120d8112a02)), (0x3a55942078b085974ab93781b34143796502a3b46082112713580, (packedPaletteRows 14 0x2a9015410aa04550112600b28059014c482e0a170142809330819810ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x85391079485a27829a7b583434a976106714840061252623150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x795a82b9b615b03703469a49a76140a796b8b7426012153234150, (packedPaletteRows 14 0x2b400f8103a1054a02a404b1402884144122204b04888091b0415810ca02)) [(0x87a9532a654085b6243087a3964104836595634a4972112013570, (packedPaletteRows 19 0x47002301038048c013d202e840f408998034a0264813202684854122e0485012b6085b0229808ca02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x6299ab0438068584057b8a541064a59883b96ab312123463120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2106976045b085b68484913759a34384276907b6ab31251783250, (packedPaletteRows 11 0x16081701034203a024cc012501314098815c09220254c08)) [(0x234847199a5075b85a6a70897583450987a13165a931242023140, (packedPaletteRows 16 0x2c1016040e90174206a0844902e240d09068285c091a0296d0066105b0419810cc04)), (0x936574164a7085657aa049b682b342b5097431b7b731221023560, (packedPaletteRows 16 0x9e004e082b02118083a40450212500f108a8285405060250d0086104304198110c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x94664a7795086a51bb53782b342039456ab545a131221023670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28934b574b27a4654a837871966175980217636050313215042, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb634295a10869ab8314b67872a41407956a79638a602123743920, (packedPaletteRows 15 0x46022f00978025a40350216500920218821c24020a0302456102b04158110c04)) [(0x345ab15a40857a98148037927a4203486598953a6871221023570, (packedPaletteRows 16 0x3c045d40128415240b8a05c482e2213108b8825c40a6090301266103304198116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x58781ab308569a4945a862b67462971013a97ba301225963180, exclude, color 0x845187b408527562487631944b7356a0a5b76ba301212623510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01a448937b59b5674189a760325b42087a5b58a35631229023140, (packedPaletteRows 12 0xad005e009e900d4208a083ca02a480d120488844141a0497012)) [(0x29584013756075b9868479a613b743b987065983a761212023510, (packedPaletteRows 10 0xb04058104a804d0212600912048822440a21207084)), (0x645418737a8075ab892a9046831a436984797648b951212023510, (packedPaletteRows 9 0xd8202c08360216500b202384204112a0487014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x953427861a5081783a8520b7456a07385b4b279a6b13412042310, (packedPaletteRows 9 0x13a009c104e0427008b42039015c40aa0891012)) [(0xa254389b98718075ba6042b74560637548a82369b713512042310, (packedPaletteRows 11 0x56802b00454807a10350426500314038903424261091012)), (0x29b940717540861ab83789b5654851b374058734a431262023160, (packedPaletteRows 10 0x2f40058202c0825402690134209a025c90164051084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x956517ba437340a3740658b26972043a5977a3548416221021360, (packedPaletteRows 7 0x4e802f01138025a102d02062057048)) [(0x3ba4273895615056490648752496095a487897a54812621017320, (packedPaletteRows 12 0x3d001e080f0087802ba805d202e840f408ba024ca02a4813090)), (0x2b35107498a07648656a7889ab47a98b510a789b5641226023140, (packedPaletteRows 12 0x3d0016020b0083500ba100cc00e5007202188134241e048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b8a237ba97360789b4a81452976935b8a0189675612521014320, (packedPaletteRows 10 0x130115480ba0435010e480910868424c141a048d014)) [(0x74a593248361903a6058a72475808a69574b93715612621014320, (packedPaletteRows 13 0xfa00bc014d40129011280a9205480a6241311098845c408e0497012)), (0xa369056b48a75451b01869127362b593067938748641224023510, (packedPaletteRows 11 0x56402b0215808ac0256008e820f24069015c242e0a17012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b8416a79039395a67a0b575146906538b4485b95631212024310, (packedPaletteRows 11 0x16080b02174089a0244c022500f108684854211e090d012)) [(0x3195ab24a08757947453968a72442a185b06b198b981223053170, (packedPaletteRows 9 0x78021a104c901a4041140a89054441a204f090)), (0x298316a6405b392a4780bab518670a358b668a525641312024310, (packedPaletteRows 12 0xbc044d202682134087a0244a01e208f08478223c09120289012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x28091734658059a9457860a435a68561a47894654a13232726130,
    color 0xa67530148a6075925828497616874495870458637931212023510,
    color 0x3766a913a5408795a614803529420348679879a64851221023750,
    color 0x216650a357807594829328839143847a650a74867a41212063510,
    color 0x02657a484797604561398a389259387a460a94378512121063420,
    color 0x72184346a87939781a59689562740953a67685745602321014320,
    color 0x315470416a70858a9649785627634923a871089356a1225023140,
    color 0x2173854a3a975a69493056789649603451aa46186001272523170,
    color 0x125974a66580a679083147679549083762a83a294a32151083250,
    color 0xa676897a30875416138046923a4204385793971a8541221023760,
    color 0x2559a04686a07546a8749136687347298501389a9a31221073560,
    color 0x574a189378608592562047966a48960574363548a431212023510,
    color 0x5634709aa4607589a476382a73442389650639149811221023570,
    color 0x456987a439a085a6108347a269423408659583169671221023570,
    color 0x37a5902891766a37819570246a908a453967943a5642821014320,
    color 0x29950473a0854a8636a2978369458734690a46786711212083510,
    color 0x855429a396807536974810767a26960783459645a712321018320,
    color 0x283583461545807a699471a6673249a678346a58a102121073520,
    color 0x83a8057634795a562374a263594679451802a4894912612017830,
    color 0x1569a340574075486991a832a74243896508a5649071221823570,
    color 0x2a7548366545808904613783724304586a9a637897121210a3520,
    color 0x49631a367546a45718734a9234727a95360768598a01221029540,
    color 0x456931876085a29724609757a847084361a167a89831252023150,
    color 0x68139748aa90376590a472847a605483796794685621312024310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2240 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2240] treecertify1090_2240 (by decide +kernel)

private def treecertify1090_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2841095351754668ba7a6b48b6789a75681904659b31224027130, (packedPaletteRows 13 0x58082c021d202a808114078881c242a108b048a8223c04918414c10)) [(0x78656343b971a428ab920817a579b0ab78946465b901232126430, (packedPaletteRows 13 0x78807c10450216600b280688404410e180304818224c0499900ac08)), (0xa17b3a473615989246290846863746490a187465050123282a130, (packedPaletteRows 15 0x5604230103420b9803ca02e404714058602c12160896c8076105b042d8116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x8215687582471796405989374539506247ab10b102331436280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x98a1745a1b07383578043ab96259a28b051a74655631224024130, (packedPaletteRows 12 0x9e005e102704138048a0835022e4817140688434121d8416c04)) [(0x263b78aa5075493a9589a6739813a564918704651541212026430, (packedPaletteRows 18 0x308058202c083d401a900d40879805c902e4041140788444242a1091012b6105b042d8116c04)), (0x83b27456750769ba2994a0b319638019ba286465a632114014230, (packedPaletteRows 15 0x47001708118103a103c481e220f10878822c3016090b04498092b0815810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35584a1709864249796a281a7295a59b804657862133103a420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3648073b72614a8979ab208947859a696308aa765612312012340, (packedPaletteRows 11 0x5e200f04174806a1024c02e50170c0b8485c2106090f024)) [(0x2a7368b549836a0197ba0974381837589b751465b501224124630, (packedPaletteRows 11 0x16021aa00b480aa08550216500f20238a034481a2091024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x953448472a08561ba83209587564803946a947b112312092350, color 0x168357384659062a57348732738a9a576245676002114214530, exclude, exclude, exclude, color 0x273965341780a5783609483893760869a7465a6151224024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x251393a6a1509b4374ab3b674ab65a6b597104658571224026130, (packedPaletteRows 10 0x308058049a802d0826600324008a04c48262213108)) [(0x0b9889a36877a1391247297640a5867a014984655431232026130, (packedPaletteRows 8 0xba805d200684174106a022480a2240f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x026b7a56b3178047368a45b264658479a0847ba312312012360, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa53348676057187a2046982b6815803a6746578221314054320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a519464b338b6947ab90a4b248a296a803b7865613221021340, (packedPaletteRows 6 0x2b40178088a1034a01e404f012)) [(0x5604a38395b981577b1627468349b17946058465b601232724130, (packedPaletteRows 14 0x17400b808aa803502026013240a8a054482a2215108a8821c30061093050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb093b5573b93a81725627466849540679846585101232724130, exclude, exclude, color 0x067479939543ba846785032b57849072562b956131621021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b299a464877b8015b386792a71691658b4a04658a21313036420, (packedPaletteRows 10 0xf0213500ba085d020a600528058904c412a090f044)) [(0x7694895481b35806ab1087942956702735986b655631221021340, (packedPaletteRows 10 0x1f400f8804a401c9026405512088841c302a0497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x29676975341032bab459648b793984657bba156013721014320, exclude, color 0x0b7568832493b6a48a051a27b83745a08b1b756214521014320, exclude, exclude, exclude, exclude, color 0x83694847a160a7315049a582a739208167a9679531224024130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x04899347b375046398148796a276828653970ba55651221021340 (packedPaletteRows 11 0x56021284034104a043ca00e481120298840c242a0917012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, color 0x31749a4bb854797ab29478081b59a79156a9556052312012340, exclude, color 0x739a9514a0836b974418742b75236b795086556651221021340, color 0x8b4345170967a469610847ba92609238a7a8b27321321061340, color 0x36288a95b02897570ab695ab680627b5a8465a5112313936210, exclude, exclude, exclude, color 0x36848407a9b74ba268791b9786ab9674804659a112332032410, color 0x6b0287951894b831a397640756924567b846557021323436120, exclude, exclude, exclude, color 0x06983773504873a248796a165818736a5093556452112012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x73953a4462884a3598762048791a876169735a766502112012340,
    color 0x7139552a29750476287669401a4890a6958474658631231041230,
    color 0x196a45775293859427a33862693a780461a974655a02112086430,
    color 0x8477658658430972a22960755394601369458954a412132038170,
    color 0x8a7543946279653a582087947165813968a759866502112012340,
    color 0x2759548a41740a689782136097683950697235858a31241031240,
    color 0x793486a3a5883112a52907466589750149a78465a601232724130,
    color 0x385403786975632915724890a6798509471864656a11232024130,
    color 0x7a4153597635789a681084622639a587a20194658902134214730,
    color 0x54203a8a3549a7586287867091176938476a24657901235124a30,
    color 0x6a5408a735117839a967927640896209465184658531237024130,
    color 0x28157905738397a1a614a894937688465a0974656001232425130,
    color 0x3a8709a5681a458324297640786596047a1984659511232026130,
    color 0x25430a79887564a8696498305a3497083615a3659611212023740,
    color 0x2336954170a536895610879478259a79082359866541721021340,
    color 0x599564a2a8338796a36774389087a35127a964651601214054230,
    color 0x2568519938106384743687906a4a93064a291a454912727071380,
    color 0x3a18259831569034a287982a756a85640a1974659401232765130,
    color 0x2738094a341469386a65387084a7270812a4997a5912126067130,
    color 0x693583a7324906985720849717a5801798536a755642112012340,
    color 0x2678074a967218539a3948608419aa08649274659a12313034210,
    color 0x5aa9465371637439869378108263a2740891a4657801225125430,
    color 0xa745985130a53469a814879678469936a78503655621721021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2306 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2306] treecertify1090_2306 (by decide +kernel)

private def treecertify1090_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x76a8425389a097a4a379b23876918751528ba2655640116012430, (packedPaletteRows 14 0x2f02095006a4035082e820728048905c440e181709008285c04ad9014c08)) [(0x18ab74a375943798a8b30938a5957b6624a572565640118012430, (packedPaletteRows 14 0x701134086a021ca02e480f12028813421020a0d02428095b08258214c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4295a8314a079658267a85972a74738a5195665130842021340, exclude, exclude, color 0x1a74b6562705163573a60497b416018725957b5224313034260, exclude, exclude, color 0x07a49327498b6a1b9173a806b97a86b74926b56342161012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1439386b2a7298685707925a89257a79548758435640113013420 (packedPaletteRows 15 0x5e200701094806a105ca02640570c0b8485c21020a0d02436405b082d8216c08) [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, color 0x03186748795019285279856648753960a953465134212024310, color 0x192a82835b0a748b97a95297b87429a8b594256340115012430, color 0x1a3b8632692989b0792566825a94a56885ab356440113013420, color 0x38412aa59b8b7a9903b272875a7b348a4973556021149043120, exclude, exclude, color 0x74321867052298a8097a6a2567975a4365a8456341158043120, color 0x23a429876b76a98b50b4398695815b67318ba56140913013240, color 0x4ab9b5753a6745b760361982a525b94736745a7110226023410, color 0x73a0a73859847946805a9617251846574a53856229113013420, exclude, exclude, color 0x4a1a2178965784902583a65827826054ab45756337169042130, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a7b345920968578396382a72597386745942765564011a012430, (packedPaletteRows 13 0x15c001c0455402a8407300b9205c809a121108408285b082d820ac08)) [(0x12a67b59607b34384a8b32a6b598aa8b960427655634112012430, (packedPaletteRows 13 0x18401c043d400a900920208a03c481e220f1088848441422024ac08)), (0xa8916782b34608976b0b23957859ab46758427565651142042130, (packedPaletteRows 15 0x57000f08158200c085600a2840724068841c300e0917044981204050d8406c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x75356741a3824b86814303615aba598735b48657a6201210b7420, (packedPaletteRows 12 0x7d004d010e4045140689034420a181308408284c11260493014)) [(0x1b98237a72684365634502748948a36b785795b65650112012340, (packedPaletteRows 10 0x2b1015480ba105d04266013280288154240e1081050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1837a57ab8542939534894068bb59a8743675ab220114017320, exclude, exclude, exclude, color 0x4582697536938834106741aa853826a997a58621102270a7310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x860ab973168043b8702a98746570a9649a7b6a7213312912380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1947258826370b34654ba078397650856abb85725634112012430, (packedPaletteRows 12 0x1c045e008aa0134809a104d01124055110a84854141e0895012)) [(0x1ab23588763904ba65b92095792a30927a848a2b5634115012430, (packedPaletteRows 10 0x2f40038088a403d022e501324038903c4222180d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x1b98155a8b0492749074646ab1793ab8893a5ab324712028310, exclude, exclude, exclude, color 0x197623b5046b949a8a58368395846759b542656320112012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x73609021b675486245297830a547908576486935b821113543620, (packedPaletteRows 7 0x56021f0053500aa044c482a2115048)) [(0x63a7946546929587450387268152a1784657a839b520113013420, (packedPaletteRows 10 0x1b010d8029a801d202a601528029204c48262101050))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x73a0021398549a245b570254b80857649a573b8821113743a20, exclude, color 0x07498a87238b93b1a904792b7a64a098a489b56213321014320, color 0x73a948845109b7a45b371981b9a528746583aa5510223023410, exclude, exclude, exclude, color 0x76a3479863568a74523895015384a9648946aa0021112523670, exclude, color 0x7482b992a501a3b655a48a478234897b8b34756130521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa98b329246475343870274891746a736895b93865650112012340, (packedPaletteRows 11 0x46802b04158101c045600a6810d240b8813c21020a17012)) [(0x23768b34a07963b945940185659a457b8a31a576a310221821790, (packedPaletteRows 13 0x178202c041d080e810b4044940049022241311088844440a61209084))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x283962584577a4506789368a9b93268443675ab110217039210, color 0x26548aab0795379b39401863b594b758a33b55a810221321790, exclude, exclude, color 0x96402a86047a83b307941b748a0a6b48437657a112223839610, exclude, exclude, color 0x3876ab2a71359a468278019746b968759852656450b12012340, exclude, color 0xb93674645a3a74b0274894165b1a679539a7656250112012340, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x03a1258562aa3974794a8160957969780124869a6524135012430,
    color 0x1683548732a074a68453a783a93589a4576426755620112012430,
    color 0x247a1253a897469565039a7898a32831a75598646510124043120,
    color 0x89a53572468165798602487916798319756a79256540312012340,
    color 0x897942562377603535a8036749a15981492784655a20116814230,
    color 0x12a80633245097a798738a659537a87a650697525644112012430,
    color 0x3826063a547598a93870a293589a6976058247566511142042130,
    color 0x172596748836a598a30938273a579a89475247565640112012430,
    color 0x1a84036692730594a57472683a93857a860289a55647112012430,
    color 0x0635284589641807a9578a46254567a4960627a99713312012350,
    color 0x037a86439a5978344697108a187a5a46015542976522139012430,
    color 0x985a069a396467284570382a827393a7069658741721114043620,
    color 0x26086a9a245a7879385173908341998532a34756a710246546210,
    color 0x167389781549a3a9430a36283875685a71442a976520152042130,
    color 0x7a8995252374638aa846048369371a52691576456510214017230,
    color 0x7439826928503746673925973a539467851a84565610182012430,
    color 0x879329868427540339a72358a1356159a86425675604117012430,
    color 0x37742a963929854a4802658789573425691a5869561013a012430,
    color 0x6998873324a4a8413515a293a35677265802a5985604161012430,
    color 0x6445376570795383a97601489238629645358349a910221821570,
    color 0x29785a76903a48345998302765a3984567142765561a162012430,
    color 0x639383274079561867a1829379a68825497257465640151012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2308 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2308] treecertify1090_2308 (by decide +kernel)

private def treecertify1090_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x6a55064ba3830a727189187259948279865a04568923131016a30, (packedPaletteRows 13 0x17880aa805d200a8097280b8605c242e108502448092b082d8216c04)) [(0x530607bba29a6853714a19b26486b2ba450674659423131512a30, (packedPaletteRows 9 0xb8208a0404c02a480111086404308018210c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x926a5857a66057bb704b61a3418310249574245112337032860, color 0x62a7b9b94a4b8a392380467839106a72894659b027114816230, exclude, exclude, exclude, exclude, exclude, color 0x238b496a8334789579a96704650ba7163873aa8161242021340, color 0xb73849731b027689b18a749465a68394709a26a2413620213b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x684196537a9078a23829701545670136458b58465831242021390, (packedPaletteRows 14 0x1b04178029a80450206405314098905c409e049701246405b08258216c04)) [(0x834696b579a078b27a268015456a013b4971a7497931242021360, (packedPaletteRows 16 0x5c4046082300918023a401d082a809330059400c80a6280b084a8225405119016c10))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x023b5947988a5a18797201b778a0b9419574856342153013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1244b5783a0b4979a207b9529763890b74a659a35623115013420, (packedPaletteRows 15 0x56100700914802a04549012405712068814430221215048680953082d8210c04)) [(0x1a589746440759298b08325b72a3790b84ab43895623115013420, (packedPaletteRows 12 0xae000e012f00555006a405508266017202686034240e108ac20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x123649784035b89ab85979b8a7982640b586256342115012430, exclude, color 0x194a27370bab95a27b0596a2083b974a7569356423115013420, exclude, exclude, exclude, color 0x12829b3a0a34897b670389ba8990b78a689a256443112012430, exclude, color 0x9a20b565403898b6a59b67951284a790a496856383116012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x296582b483a10936a3b60789547683a9b86b98525614a12012340, (packedPaletteRows 12 0x2c4056082f00494809a103d0212500d20208880c12020297012)) [(0x2ba99507b1363879547b15a4804658364a737b890801262421350, (packedPaletteRows 17 0x15a006c2016080b0213500ba085d022a600f280a92054809a281312098824409060283012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1478a5b65822064bb97208359b73790a84684a7b5623115013420, (packedPaletteRows 11 0x5e080700955004a401d011e5015140a89054440a0917024)) [(0x316a057758bab984287384a746557361049943a1b901252421380, (packedPaletteRows 11 0x36800f10078402c1004c01a500d24069014c40aa0915044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a7b4395a84ab7631791075379b540a22456856632161012430, color 0x6893859573027688417494657350149854192a7201362421360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b88a07a936793827928450465360914a754761a931262421380, (packedPaletteRows 11 0x5e8017004f480b9805ca02e480b20288902c409a1813012)) [(0x07486598342b63259a273490394a580194654738192111b078520, (packedPaletteRows 15 0x5e102b008d5007a043d011a600b202b8a034481a20570c0a8425c142a0895014)), (0x71b55783489903ab692950a84650a435781a81b78b31242021390, (packedPaletteRows 9 0xfa007c40160406901520258902c4092090d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02b47015216984354a93b4a0465ab5697126a5988912363a32140, (packedPaletteRows 13 0x1a000c023d4026820f300b9405c902e404f12078883c40961215044)) [(0x0b982835b475a9346585a0436581649a087734b2a921112072b50, (packedPaletteRows 9 0x7420ba023c80922811090184224120e0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xab003a341386926b772a8605680ba7348479b9b471212624310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0864148a2359a27417259a707583870964154763652316a013420,
    color 0x12449a7825a60247a608723578a3790684aa53895693115013420,
    color 0x694852332a73487a64298a454561038975658a67a701112052340,
    color 0x2148075693183a94a7589584a046570a35691a675631262021340,
    color 0x0438a94947376589136287a025875a083243a7895611256024310,
    color 0x4785053a4a97432739621a8089530a7586993a875611242021340,
    color 0x184a2357840789983aa790632650254a678794525663119012430,
    color 0x2885043647a479837a3690a715a563a9056396585611242021340,
    color 0x085293634171748976a46a5023545726098a38798921613052410,
    color 0x2538534a48980a73697879614657a401938137a49601252124350,
    color 0x59340a6a3218074963928746465785961a0278516a11352082340,
    color 0x68290a438705899257a5732456a87925640347564a11213063810,
    color 0x3489a2a36407981624718092a9608a645939738a6552151013420,
    color 0x56280a5934660478a473378429813453671207957912219015680,
    color 0x642183a7384396754759182590978962417a58465602135012430,
    color 0x34680542375a073649a76a899858726a45075a825612131012430,
    color 0x304868a932625038450764a98a456904a3874395a912121516320,
    color 0x27854a93a42768a965685372935138054797438a5602116013420,
    color 0x238049aa7379849a876970855467461205aa86530612143532190,
    color 0xa478962343086987542a6057975059274a1497a85613136012430,
    color 0x76938158934a07827a2917464656354a8905a368a801252421370]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2312 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2312] treecertify1090_2312 (by decide +kernel)

private def treecertify1090_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x765b4b83b9208734a385936b8172512475ab82655640116012430, (packedPaletteRows 12 0x7c403e081a840728048904c1402089301428094b20298104c04)) [(0x14379a88562ba543a896329862539098246b5256564011a012430, (packedPaletteRows 17 0x178401c040e0112840f30079403c902e2813102b8605c142e090104476401b081d810ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1436829a2730a52987396278a59b753984a95a475640151013420, (packedPaletteRows 18 0x2b1003820bc0225202e808d30069015c41222057084782404112e049701438095b202d8406c08)) [(0x192648b83497522879a37b3952807b35948b58695640151013420, (packedPaletteRows 16 0x1c105e00aa820d28078a02440aa1215050782404112a0295012a6405308298114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x243976748ba959b3a1856187086b94a78b73965110223023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69a485ba390915b9a8521567824056973b8a658143223023410, exclude, color 0x124665798a2a7587a49286750a84376594a5656330121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x265b87aa2078b579463a8218b2a918436a7437565640115013420, (packedPaletteRows 14 0xb040d4803a08350226809720288904c4122205308408224c05158416c08)) [(0x785b948a608937397629851327a61a29487427565640115012430, (packedPaletteRows 12 0x3a1045022e6017240b9014c4226204509008222b080d8114c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x14723198462a52785673896570b958136958456032194043120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7982a708562928124694568a1459876a6a47356310173043120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a87284752903a64396563a998735b967a5426a75640112012430, (packedPaletteRows 10 0x7011340889404490224057104b84204112e0497014)) [(0x12470a3b39690b847835a853395ba8975a0659475642112012430, (packedPaletteRows 10 0x2f10038082a403d081e240d102a8484421260a0d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x123446a567253b7a965b9497ba0a9b54568379a730121016320, exclude, exclude, exclude, color 0x187b23744058938979a537953a09a758b594756a42112012430, exclude, color 0x4793568a7307846a84945958a26859372157656120321021340, exclude, exclude, color 0x1673238b80546496ba95338b5a067b58b548756742112012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa56327b473584a32314818a77a605648973b87659620121015420, (packedPaletteRows 9 0x15820ac02560096a00928089204412020897012)) [(0x10b6a49846a273b95897735a96565a37049437563920121516b20, (packedPaletteRows 14 0x2f40038208a403d0422500920228a054482a211510228604424221089012)), (0x458b27a7639384626a4b18b793a05648973b769aa920121015620, (packedPaletteRows 11 0x26200f08098025a802d2016821130079401c90224041044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x27834a56724196283ba5b794b850b973a54b87615610321014320, (packedPaletteRows 12 0x2c0425401a900f408b9011c4826210910268483421020895012)) [(0x27854b9635b1962735a49b94a650b934a76b84715610321014320, (packedPaletteRows 11 0x16200b010d4807a083d0222601128089205424020895012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x819486429a183ba7b65652473745806aa93b156230621014320, exclude, exclude, exclude, exclude, color 0x9480a7347b8253a7ba9506b59405679b1a36756231b21021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x084b6931925a0b39657b64b8549932856b0a26b95641321021340, (packedPaletteRows 10 0x2b00514207a0834422a204f090782814121e028f012)) [(0x9434ab77907853b39463591a5945103a67825b8a8b20112a12790, (packedPaletteRows 10 0x12820940409201c80aa281512028813424160485012)), (0x184971ab6035876a399b542754935a69278a28515640621021340, (packedPaletteRows 12 0x7a80450826820540879805ca00e208f102b8601c21020893012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x14276788a32a4597863a5659862075468a9934a86520113013420,
    color 0x1293a49765446a82a79327a7632087a3946437656550115013420,
    color 0x13657a4582603a976a72a498479369256a4874568920131015230,
    color 0x13470a92358859a92786a09a76270846a5965a835642113013420,
    color 0x1286075735089aa29496827a526894a6750347656543113013420,
    color 0x3769a942307a4881931873a83965a486972427656520161012430,
    color 0x1a8403a682730674a98676399378a59a870279485642112012430,
    color 0x1a03406653850297a853789467a896a4370347569722115416320,
    color 0x427a89365a903847974585198a62176498aa84795630115012430,
    color 0x7359357658196a0446097582741206897544a698a811223023610,
    color 0x26450977850134634883a67a568a984675034657981122302a410,
    color 0x183526a74a798583969a86795a3026594a7246755640118012430,
    color 0x89482376a7954a93731a358192a6705482697546a710221018430,
    color 0x37142a9784a698439a578920a1687869a414275a5603162012430,
    color 0x692898a3a254290785427a9557a04758691a74685613163013420,
    color 0x8549726937a2a748a93965a2356076a49516853a5610128013420,
    color 0x2a68839945a5237586416aa2748034579a8394a55610621014320,
    color 0x578371547059439a364867a293626095843694813410221621570,
    color 0x8a35498627458a2749a37065972097a4651437655612163013420,
    color 0x43357856960594a74807182896779803256926155614321021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2320 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2320] treecertify1090_2320 (by decide +kernel)

private def treecertify1090_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x8601345a937730845a247069b69750a5912784659721134826130, (packedPaletteRows 13 0x118808c0415042e810d404a9401c422a1815090b8245b202d820ac04)) [(0x0a963799b3178b468b248079b36a21728a095456562113402a130, (packedPaletteRows 10 0x2b801541069803c900e281710878242b2011820ac08)), (0x078b463a9316ba04922a9b68854a913a9b2503855621146023140, (packedPaletteRows 11 0x3f001ea00f4807a103d041e810f40438094320118110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09528ab4365609a879b38ab12581849a5b0379455642113013420, (packedPaletteRows 16 0xbc044d081e8213408898014a01a280f11088813c241a0a0d04868223c050d9016c10)) [(0x035a76943988079a2983a66128a184a6950b73455642117013420, (packedPaletteRows 14 0x2f004f5003a041d012a404f110b88114240a0a1701256405b04158116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5480b53476a9720816b689734a53b08936745ab112232085410, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46ba937b7208a57507253438a26134067b885b6a5621165043120, (packedPaletteRows 15 0x260213005350099804c5026221310898824440ae181709018424b04218112c04)) [(0x142a6352990825b50789a68967a38a06495756a35634121013420, (packedPaletteRows 10 0x70209480ba104c901e4051108b8123b04098114c04)), (0x46aa953b3208757908427a372a91370a689857635621165043120, (packedPaletteRows 15 0x26101301098044c0135201a8113300a9014440ae1817090184243042d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x58b8a37391a041854593a07b1274a2587647a5986701223423510, (packedPaletteRows 11 0x5e802284134108a045cc02e5001240b9015441260a13014)) [(0x1827a24697330b7445053b8672a98b059729b5675643191012430, (packedPaletteRows 14 0x702115006a4045082a6005280290154502a2215104a88134210e0917024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3586087673aa0598741865979b42a735690b59a34921121023a80, (packedPaletteRows 7 0x1e802f004b420b9010c240a0897012)) [(0x053b684163829a3474956ba08a7a4709831b39544a21125025360, (packedPaletteRows 10 0x169013410aa0234c006500d140988834420a0895024)), (0x09a7b6214b6785325726a8903596530a4b783ba54921131076b20, (packedPaletteRows 9 0x15a009a802d0826809524089015c5006120f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8160759357b9670846064a5284127086459ab835ba31223423710, (packedPaletteRows 6 0x27080348069013c40a6180b048)) [(0x1838a5767a94029529b03775326097348569358a562411a013420, (packedPaletteRows 13 0x38081c023520228411408694024902a2817110b8485c142e0293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x1a737598409626839a89875a836a4570b9a8756224151013420, color 0xa54856671872105460a981874997a6543579696231423023510, exclude, exclude, exclude, color 0x93894256507a316b876a576b76348950674b98a243121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a76a95818603b7254369743154658a730934573912212074810, (packedPaletteRows 12 0xad00354022840b280a92054809a210910468811424121097024)) [(0x0196a0b5a64059462b58617384b38964750b95248521332432910, (packedPaletteRows 10 0x1f01155001a044cc02a2815110788454412a204d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x6ab3b4267490146b0794a1298b728651897a39a031223173640, exclude, color 0x8956404a54b89a8b25a13756395a804626498b0021332632410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0329175634aa4889786a9017589498056a1a56935624123013420,
    color 0x318703976a8690544590681aa2941250798644638a51223423510,
    color 0x653a8a5381647a46a073511289529067854758499701223423610,
    color 0x693058a5aa89044507139682647290785643459a7a11223423510,
    color 0x34786793aa04525912a0599a276015947a6865a36524173013420,
    color 0x6374368178652a0945081547a974107586a8a5939521423023610,
    color 0x7506534a34164905469a068127820986754385978911223723510,
    color 0x783405965382a5614608a9a923882a49053937a55611426023410,
    color 0x945a4671376a2904605398368950738265a853277821141053240,
    color 0x749007a911549646831650a285726084a575a6396831223523410,
    color 0x0aa877623279a51691804652798643890573546a8943121014320,
    color 0x803847093a20649761573861745a325968a3053aa912291615270,
    color 0x7289247985a043a74a309628a739580497a6a4875613112012430,
    color 0x9068480831437a155476592035905637498a49732912212768410,
    color 0xa578364934224976673a851925a4190a857875965602113013420,
    color 0x3285247487690aa6041958798a260a593879748a5613521014320,
    color 0x90a9810822654965052a485346a387950464a8517412331631920,
    color 0x43a563892709468709a372256789480a5166a7985612153013420,
    color 0x742858529326a716014965465786734a05898a6759a3121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2336 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2336] treecertify1090_2336 (by decide +kernel)

private def treecertify1090_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x67b5186391447b8a34b84a712467502a983b6ab99730221026340, (packedPaletteRows 13 0xd8807a103d0116600b28018900c40820282c8056102b042d810ac04)) [(0xa57b384613896419b708219a86a932495ab874657b20131025430, (packedPaletteRows 16 0x5e00560816900b408b9805ca026480d090684244120a0885024080a1b20198108c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x49834b72561536b7278b995b6701379b56a9456230614014320, exclude, exclude, color 0x6a5627641788952b27956719a50518397aa589833021201a360, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x265a34b9382779b2b89725172890179b483437565640115013420 (packedPaletteRows 18 0x2f020d5006a4035081a810d404398044902a404710888605c1402029701256104304298114c04) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1a87964b29a98249b68a7826046897ba6345756320113013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x89347152157163a27b09b2845b48969b74545837b730212045310, (packedPaletteRows 10 0x2304134809a1054481e210d10468420c121a0481014)) [(0x9a433952789683b8760b27a4156478b6935726895610512012340, (packedPaletteRows 12 0x4d004e08270107500aa10550212500f20238813414060901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1956b47a86587655037984b79ab049a636724a922311301b250, exclude, color 0x428887b614a394b60a24bb5648093687a236856713712012340, exclude, color 0x84906a1a979b36ba3074a74b96a4609b326b956231712024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa5b389494b61583b4a2506a445608a3576962ab87610312812340, (packedPaletteRows 11 0x4e2016840541099405c9022240511088844c300a1203044)) [(0x329684ab463158ab575206a445608a3576967b287a10312812340, (packedPaletteRows 15 0x4e800f040b8102a404cc0265013240990144482221170c0b8485c2106088b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x83a29b7569158a65367a824456b6379552679b40103128a2310, exclude, exclude, exclude, color 0x937854761586a53059724456830a9746a294878210312a12350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428aab5b73619275a906476b54a32609548963255913421016370, (packedPaletteRows 17 0x9a007a101502226011280892044809e2415110a8825440ae1817090b84204140e0493012)) [(0x784304b3826189b59369b02958690a65b84a49585612321014320, (packedPaletteRows 12 0x7d003e201f040f8087c023e00ae8409280a90154408e108d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x796a2b4832518a3749586bb2856086345baa4b615610321014320 (packedPaletteRows 13 0xfa007c403e041f010f8047c014d402690094109a044d012a2041014) [reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x28490463a6b7ba7890678a17ab8743a609bab3945613212024310, (packedPaletteRows 10 0xb0405810ba104d0422808928018844c24260a03048)) [(0x184305a68795ba769467a02849a30a4768ba75385692121014320, (packedPaletteRows 16 0x1c100e0422a0174202a041d0112500f24049015c480e108f04838221c09260293012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x93b8a869b8a6404937172a98264b9a7843765b8110223023610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x471513656a4a7123899245788a6490958347a8766730212025310,
    color 0x1764925a2467638a27548a49a61081736595a7368530912012340,
    color 0x6495216a73789468583741815a4028456797345aa710223035610,
    color 0x72396819a4729485024a583658aa87965135a8376510164043120,
    color 0x29487239a76078378580694565481305697a19625614312012340,
    color 0x6009a584365867928727908353958749036347657a11212325410,
    color 0x2a3872a978589256739547a498503546a984179a6510321014320,
    color 0x284972851a3a6246963a7137659039467586a7158510421093420,
    color 0x0a495783680a9284280976679a57560493a34765a611212527410,
    color 0x0843a149589672592675a0a746559a083649a6486531212024310,
    color 0x367589a64a94832974028157a3479580671a96549710232125630,
    color 0x698123a7a24375954617a089a3756579a16426855604132012430,
    color 0xa485927576a3486975428a95546089347a6269877a10112012350,
    color 0x7197a54253a35819839841642978340795a483765602a21014320,
    color 0x47a89245283254656531a734a7606537849837a47a10121063820,
    color 0xa235489475468957983a5273659049138a7278366a10112023450,
    color 0x3a8949862754254aa720396975804875a91437655612163013420,
    color 0x4305735a8162a179876a406a84770436a8594a615628321014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2368 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2368] treecertify1090_2368 (by decide +kernel)

private def treecertify1090_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x13790a2b59484972298447b8a068435058a73ab95623151013240, (packedPaletteRows 12 0xbc400e080702074806a043ca022480d10898825c302e108d048)) [(0x43b6579289303745195380a27ba7b8970ba819b55621845012340, (packedPaletteRows 14 0x1310098086a800d081a600528068a034481a220d108688234409e0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x3840a324b908a979a3b98a467421768310a7256121665012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b4372a7349948561a898290a7a41697850312655651362012340 (packedPaletteRows 11 0x46042ea0174801a105d041a808730079404424260911012) [exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x784039342aa6865720268959a718a75093a5756213416013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1982063724a48653657ba75039b8707546a98ba25634112012430, (packedPaletteRows 6 0x701038042a804d201e5017012)) [(0x1a74029637437a69953825a0b96a4089321768795642515012340, (packedPaletteRows 10 0x70115420ba0455011a500724048905c422e0911012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x095423873790469b7139878365417956a0a2756824152012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3780765493694a28b8681370a5947108926752a95621543013240, (packedPaletteRows 8 0xac0425202a8113240b8900c1106048d012)) [(0x2ab47367982148058590786a634970862a9753a15615241013240, (packedPaletteRows 7 0x4d042a811730079405c901a0907012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2903524b87a94767880349168b955620b73b656141253013240, exclude, exclude, exclude, color 0x05a7278419623a898605a73b6885ab6027691b6312731015230, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2508a653769405938b15934aa8b737ba96840418b016221321650, (packedPaletteRows 11 0x16020b008b4205a043d0122600910238423c111e048f014)) [(0x5a947653704815683b805349729a629806357b861613221027b40, (packedPaletteRows 11 0x2e0212a015420aa083d022a808930099402448122111090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x254309375767b61693a549475b17b64980ab880016223423150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x3b689ab8527a345127195470953b6047295a84567a02131419230 (packedPaletteRows 14 0xf1015480ba105d04268117404698034a0222811120888444408a1815090) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, reject 0, exclude, exclude, color 0x0a87938a9262156179540356a868205a9373656442181013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x83502a82a479687419a794504163790876a236515613265013240,
    color 0x078439a2465708a1371928539762a8a5679402575634161012430,
    color 0x07a24983749a85a7591327a0658a3819067452595634182012430,
    color 0x7a820459387049a6a2793598a148567972860637561124a013240,
    color 0x4980a5223a665738978470295187a1278405aa685631439012430,
    color 0x08832544a967490397a6978a154a861397580a865623112012340,
    color 0x379423a89560a874657068a9a489128a075915636511243013240,
    color 0x09561a4372730646399567487a8513428597083aa812416025310,
    color 0x2450668540173939648a9576a6785978a3450471751322102a360,
    color 0x5aa2837392873906819a1579489684a46527a4566702131015230,
    color 0x36648752584907a15742a450389360a1974867198913212063750,
    color 0x8273456283413897697aa7959568a47905681a285601432012430,
    color 0xa97384585744360a6704526126397502639a86a99712831012a40,
    color 0xa873248497269327651450678396a612785a99a85605134014230,
    color 0x3760a855775416a2942046394619a59a3406787a9413212023510,
    color 0xa4537718693482895226914038695652497a84651702131056a30,
    color 0x9483774620785a81a61a7036a5894305a92786255623141013240]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2562 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2562] treecertify1090_2562 (by decide +kernel)

private def treecertify1090_2624 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x036258a8729704197b94673b48931a95820b31685612557013240, (packedPaletteRows 12 0xbc0125021a501720248841440aa1093050a82254092a0293012)) [(0x09b357aa74249b681274a83019847805a79239b15621553013240, (packedPaletteRows 9 0x158803a804d201a840d120884244111a048f012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x385a982a703a1681097456a538096a582786a56442131014230, exclude, color 0x13037a42a88476892569a9a8527831a0a749856249616013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4a62384783a0b2b56a90b7581673710654a89b565621428013420, (packedPaletteRows 10 0x1310178207a404d041e501311098484c142e0487014)) [(0x09a43ab287982bb41775803965a1739405a397815621428013420, (packedPaletteRows 9 0x178209a1024c02a500720268843c141a0917024)), (0x1693075439202b7948285967b6587a45960a56b35624113013420, (packedPaletteRows 9 0x3804ac011d40228093202a8814421220895012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x34907682837a4614b27390857926015497bb94a65621553013420, (packedPaletteRows 11 0x1e00a28105280b9015c40aa180f050882454111a048f012)) [(0x0b9a52467433082387862a486b7743856a0197345612551014320, (packedPaletteRows 11 0x56402aa017480ba103d0126600d280a88454409e0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1327086954b8276504938ab974547592086a89b55623171014230, (packedPaletteRows 9 0x3810bc0456008e900740829013c40a61811048)) [(0x0b7456aa9826032797426a12789381957a0849315631554014320, (packedPaletteRows 11 0x56202ea0154809a085d022e808f280790134121a0891012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x735754864626b2304a91a627b1507a96a953706920113413520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x26a0689b81a534727593a898b1757ab9380437568910216576210, (packedPaletteRows 11 0x160102a007420b94024809220570c0b8484c12160489012)) [(0x6a47465371a69a4803b1488273b298053675b69ab810221327640, (packedPaletteRows 8 0x7c802e00a68401410aa0455011e204b012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2a90ba9a586b73498717a34868734ba04376507110229423610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08438796a9a1b23628a056174986a943087a56795613212024310, (packedPaletteRows 9 0x178207a405d08125009202b8901c409e1817024)) [(0x01a8542a9708976229875ab5792389a7150617345643514014320, (packedPaletteRows 13 0x178082a080d020e80913006901444822210d10238425c120e048d012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x092386574296417a1a309773a28a984305656a786584121013420,
    color 0x1320aa368295897407962a6a52798457061459835674153013420,
    color 0x198037665a4489a784704a3594657a97058385295622113013240,
    color 0x2880726493a6a2759430a968a57a4638017937815611429013420,
    color 0x7a93025847209a28545892a2968498a65106387a5611463013420,
    color 0x74209284a869a326a093781365785172096689415631554014230,
    color 0x6830534379a679615179432a485429658a0a46788710221524630,
    color 0x168924a56708928504963a57a81201a9568a89456533214014230,
    color 0x03a371546a7785925a2960846579354961a876458a10232426130,
    color 0x67494387326305a1861597a8894a7529674289565602131014230,
    color 0x9a70263a9355a73875854920546608743912798a4614162012350,
    color 0x927804a4356072287963893982667359840a59675614151013420,
    color 0x57763953a49a8664863051928a52401895748a790510223123460,
    color 0xa354a0847936846978953432718298651706597a071022412a630,
    color 0x42639738596218a7816597297a837986540a58435604121013420,
    color 0x904873748a65237545a9288a92778539160695a75612314014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2624 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2624]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2624] treecertify1090_2624 (by decide +kernel)

private def treecertify1090_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x183a056b7934ba489307329879a852950766594a5642151012430, (packedPaletteRows 11 0x56400704038108a4054c02a240f108a8825c242e108f048)) [(0x198a05463b3674498337a8b0287b502587675a625642151012430, (packedPaletteRows 15 0x56402f08038201c084d401a90134102a045c901e4055140a89054422a2097044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x4b1a343753904b90267586745a9b67a4a576979201132526130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x052350ba468375748916a87941a879a30129382bb921156762350, (packedPaletteRows 7 0x6040ea01320238902442221089048)) [(0x07815943a58374945a2730b94b6b643201a63925a921165062170, (packedPaletteRows 9 0x178047a403d082e809130089012c302e0893024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x1867b03759624a694436b78343a950279b35220052151417960, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x96a7258b8087b5217910928723930947658453675634161013420 (packedPaletteRows 8 0x9c0135201a8115300a9205480ae1207084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x561098372693447a68460a9657475a39937a17a021552421360, exclude, color 0x56469b37037541a1768ab4399a6052b4b7a2574202131516230, exclude, color 0xa5b737096a54719789283b571893b4606241595261332068170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x370a69523409bab85860b2175269104675a69b738524113a13420, (packedPaletteRows 13 0x79007a403d041a4055120a884544096121308458284c0926028b012)) [(0x3a26a9b7350a84450b63828152614809765b964a9625113013420, (packedPaletteRows 6 0x2301078027a4055022a808f090))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x970338658245903682921567184760b584957a6427113013420, exclude, exclude, exclude, exclude, color 0x4587a4726086180ab719384a061a3b84154623a271332054670, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x89302b770a836a4923b789a1236178425b0427655654119012430 (packedPaletteRows 10 0x2304118088c014d201a8415408a8845c301e090d024) [reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x073528ba7492864a5b097425a1b06459b5a7356132173043120, color 0x45a78a7960125460798349154a0295a6364156a132213053270, exclude, color 0x85069a30756278a2958b698a6a5789b075416a9131232021730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x346828a073699a83a079345937a719a5862247566512154042130,
    color 0x49713483780465a68758304992657596217279a66a01123523140,
    color 0x740a2596a58a078693407139963230756a8357469a11224684510,
    color 0x1a743853509a27689a7086a27959046a875856735624113013420,
    color 0x7056358a60a69854483157827a12980756a364799411223a23610,
    color 0x6a01268703a59734530984a973285403917347564821126576120,
    color 0x04527697360a95a41a298489615465a791027465a831132052730,
    color 0x59430658404719651a78391626a83a28765406459713221028430,
    color 0x39823767665a8391541a8057a7259a98472427a65604131012430,
    color 0x824204aa634769673979a38078505974a869a6525613112012430,
    color 0x67a8246937520a2859835919278319a8647437565604115013420,
    color 0x296904537037a4577681a9a763884a295605a4824812131062570,
    color 0x473723a8965a9a54a5286721a6813607489687935604115013420,
    color 0x328a36929a47a1571769a5957267a465093439585604121013420,
    color 0x207868972956a129183a209a62860a35489357465643151013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2688 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2688] treecertify1090_2688 (by decide +kernel)

private def treecertify1090_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x19b38732940756a85407395889763208976654725642115012430, (packedPaletteRows 9 0x158201c044d082e501724069011c48121815024)) [(0x1798a638730654489307395aa926820a978b58425642115012430, (packedPaletteRows 13 0x3808bc013d401a900f40899401c90264057102684814210e0917012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x1202397a70534675aa6599ba51872a90a539756434616012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6530645398043a1845948765b86237419607a693a921125027180, (packedPaletteRows 8 0x7c014d0422480f202b88444302e0905044)) [(0x198246583742ab38a7b67328ab957b8a340437650920116516420, (packedPaletteRows 15 0x5e040700935006a401d082682134044901144816208f0c078242c11160497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x03675254949a28946a1075b1a87a8743019874935623185013420 (packedPaletteRows 12 0xbc045601268407408294034901a404f120b88454212e0915014) [reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, color 0x182a358a0865497537063a3b67087a656a57856424112012430, exclude, exclude, color 0x79096a645835a8643812837982a5904735746a9101226427510, color 0x27a82517a0385a6084669ba24095683bb369a56314521014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x37593218764a7946b50a321642507916854ab9568920113643720, (packedPaletteRows 10 0xf005741029404c48262213108b8485c14020897014)) [(0x4ba38637909742769032582157618a0b5968769b5625113013420, (packedPaletteRows 12 0x4c4026011300575006a404d042e8115280a92044808e204f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x5a366ab5264a94578392019a2817856493b4a8b020113913520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x14b789708953895a24935665394a36187405a6273620112a42890, (packedPaletteRows 10 0x7010f500b9405c9016404f120688454212a0895014)) [(0x203849257a381659749150b83616582a97343756a910284674210, (packedPaletteRows 12 0x2c105e021e82174080a021ca01648171088881342116090d044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x23078661a8275a8467095a27708a43654983156134521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1a802569330974976a7253a6a3795967a50286596544112012430,
    color 0x169a4753a076586a9740839298383a06957347655822114014620,
    color 0x1274727460645959a80687a85939460a8758a5296533112012430,
    color 0x0468343829a806543675921256771695480594a8a827113013420,
    color 0x65823255760a4867039871a9468708a6954347569a11223043510,
    color 0x18257698260aa972902a8776a890a974583347566543151013420,
    color 0x54286653749531987a06819737a98a29780156547a10234146230,
    color 0x3982673466a708a17917a859982a3859462429765604131012430,
    color 0x497a7273a05398328184629754658a34190934616a10252154370,
    color 0x3a2a5987662a948527832771625174058a6437655604113013420,
    color 0x59938637445a68640437a128419820a17567a859a710223123540,
    color 0x7438a2a94847912517305263895485736a9a57385602161013420,
    color 0x46395375a2042593702859a7813027a684168a738314169027450,
    color 0x1a7628a20589795698305a8a92707a93481357465643126013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_2816 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 2816] treecertify1090_2816 (by decide +kernel)

private def treecertify1090_3076 (α : Type) (reject color : Nat → α)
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
    color 0x48a237997625130439a570563a8a604a769a64826512915012430,
    color 0x4a703a27653519848a9609279874a35907a298756512641012340,
    color 0x384079a7986607242548635a9574128a9601a26956a1513013240,
    color 0x46a2169350987a8695723094987a153467835746a710212483510,
    color 0x34943984a178058a69705a245697a056938a25896521312012340,
    color 0x40895a35734347698961a3706862971281a496457610225125430,
    color 0x53495366a8708913a27827401a6457a4698438798910252124350,
    color 0x827023993653067448957685695a8a82960758495614131012430,
    color 0x389038665744851954749a309247a2587615a798a710223123540,
    color 0x154986361a7613294a429057a657975946a358468703212025310,
    color 0x5864830676391434a7758930a2758265781975a40a10224125630,
    color 0x3a78245968347a19a49156207823525798a629a85604131012430,
    color 0xa32684325706489857278095697a3057961857965614132012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3076 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 3076] treecertify1090_3076 (by decide +kernel)

private def treecertify1090_3080 (α : Type) (reject color : Nat → α)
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
    color 0x0863a54927a79364a14789301854710589a549266523a52012430,
    color 0x736203543a85174248095a6897aa84650738a4916512621013420,
    color 0x7862157455a4066948027439a614063975835a9698132120a3510,
    color 0x7353768a4948078a45027a56465a054316819a845621312012370,
    color 0x4380659546767483728a297380a218017294a6459a13215015430,
    color 0x8746a23459a13547a83527408998aa93876328755601612012340,
    color 0x9793478423a1350667a926872a88a627945a86595605431012430,
    color 0x8a603982a7559426647035484a7374680596437a9512121013620,
    color 0x963286017a94183a59748a25456a943578052a798501312742310,
    color 0x25a0694673098468374581379a282735690a38597914121025640,
    color 0xa7865423a974382a5736049559a197250386538a8304116916740,
    color 0xa4096243a87125695891658017a051a69437853a5632428013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3080 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 3080] treecertify1090_3080 (by decide +kernel)

private def treecertify1090_3088 (α : Type) (reject color : Nat → α)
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
    color 0x049927a23451a786658670a724954608379786346531521014320,
    color 0x5a204953767834897a4162362899a675048219677810531421530,
    color 0x24385392a17906759304589a762604985a78467956a1321014320,
    color 0x6987386a734340a182492597597184690857a5460510232126430,
    color 0x8a248739a5814507396a756927968a936526572a5601341012340,
    color 0x3578690a45649837928a278164563a19075789560510242126340,
    color 0x97aa53636490948764815662a7524708159438975710223123460,
    color 0x57449a8137693a38470648a2657253084978a3159761221021360,
    color 0x75394a85738a04a23625614a87605613789869376710242125340,
    color 0x86597173a38954a96346877258a237a96809a8155601221021340,
    color 0x3438a28478025974960937a5721971054a8694715612a53013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3088 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 3088] treecertify1090_3088 (by decide +kernel)

private def treecertify1090_3104 (α : Type) (reject color : Nat → α)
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
    color 0xa92015a6730679285463a88749a65728490485697913213045210,
    color 0x069a3485712873369480a67569a83a49057a74815621921014320,
    color 0x8463098a7139a06564587143725a42407685a7560513221a21930,
    color 0x49a35968634705295403672827586807465648a9a912113013420,
    color 0x95330262738094867a4875a1645a6179340827966415a92012350,
    color 0x7923427294361587a685628719a13605987486a95605314014320,
    color 0xa23789a45396589284637a3a86112506789678415601254014230,
    color 0x397051a7660345875986317263a2a5948304358aa814221029460,
    color 0x92539864a53761721478393761a6257903a483a5a901264054210,
    color 0x893a5489705873621740593976a7054268aa49865621231014230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3104 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 3104] treecertify1090_3104 (by decide +kernel)

private def treecertify1090_3200 (α : Type) (reject color : Nat → α)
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
    color 0x743a9671067a38a4095628a19548510397a92a875624312012340,
    color 0x030586a947a926a31746908124a958943a0576456712321814320,
    color 0xa3a79454785469635824908a916a7836175189265602312012340,
    color 0x563286a378a905a67390a46787607954183748924912312012560,
    color 0x47a15836427845935a79868496a32607985a85715601321021340,
    color 0x656207a37a83969407854193a82894650a37a8394512521017620,
    color 0x743306aa872585190957482784698457036645815612321014320,
    color 0x965644756973a473134850825a42a3568973789a7801221021640,
    color 0xa13984764a038746750a693957806845792984515021231621430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3200 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 3200] treecertify1090_3200 (by decide +kernel)

private def treecertify1090_3328 (α : Type) (reject color : Nat → α)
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
    color 0x5036a94677683537a94937a12891aa27519606458510224124630,
    color 0x3812a7964685039a5717968aa523985a412426855604137012430,
    color 0x789233a8663081a65958a62764545317980925a10410442152360,
    color 0x68523738637a09a8399a251956891a75648427565604112012430,
    color 0xa7534435862a17655836a096875072968412a6878910423123450,
    color 0x749076743a91a2862a689018a478093a674946a75631212024310,
    color 0x56349672605475489a83518236907213896398a4a810724123750,
    color 0xa389725782a62a79829730658290965a481437655614163013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_3328 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 3328] treecertify1090_3328 (by decide +kernel)

private def treecertify1090_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x34490563561790a8487a9638197287a6a29785606457a1221021430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6146 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6146] treecertify1090_6146 (by decide +kernel)

private def treecertify1090_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3481237a7695586049a6417a629a985359a71842785650132012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6148 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6148] treecertify1090_6148 (by decide +kernel)

private def treecertify1090_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x64953628528a7a4034895207a48546093175a6a3679871112092340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6152 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6152] treecertify1090_6152 (by decide +kernel)

private def treecertify1090_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4839a37892648579a7a9432861756361a0748524657560112012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6160 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6160] treecertify1090_6160 (by decide +kernel)

private def treecertify1090_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x936a361054a8405976409571aa285127089654789a3851223423610 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6176 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6176] treecertify1090_6176 (by decide +kernel)

private def treecertify1090_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x12347149578a5812673a9604298a56435a69878a765650312024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6208 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6208] treecertify1090_6208 (by decide +kernel)

private def treecertify1090_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x37844a166760973289592504875a8103895a76a6537591212024310 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6272 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6272] treecertify1090_6272 (by decide +kernel)

private def treecertify1090_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x285a36327886274146a610259a59434759608379384930171415820 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6400 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6400] treecertify1090_6400 (by decide +kernel)

private def treecertify1090_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x780453293a974a63a48509283a367886a940174276a651162012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_6656 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 6656] treecertify1090_6656 (by decide +kernel)

private def treecertify1090_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x250a83397887a6478a9936720a12531052a94862745564116012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090_7168 : Classical.choose (branch_form_goal 0 3 [524, 560, 1090, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 560, 1090, 7168] treecertify1090_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1090 : Classical.choose (branch_form_goal 0 4 [524, 560, 1090]) := by
  apply from_cover_form_goal 0 3 [524, 560, 1090] [1156, 1168, 1284, 1288, 1296, 1312, 2066, 2068, 2084, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3076, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 560, 1090] [1156, 1168, 1284, 1288, 1296, 1312, 2066, 2068, 2084, 2116, 2120, 2128, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2624, 2688, 2816, 3076, 3080, 3088, 3104, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 1156])).mp certify1090_1156 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 1168])).mp certify1090_1168 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 1284])).mp certify1090_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 1288])).mp certify1090_1288 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 1296])).mp certify1090_1296 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 1312])).mp certify1090_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2066])).mp certify1090_2066 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2068])).mp certify1090_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2084])).mp certify1090_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2116])).mp certify1090_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2120])).mp certify1090_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2128])).mp certify1090_2128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2180])).mp certify1090_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2192])).mp certify1090_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2240])).mp certify1090_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2306])).mp certify1090_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2308])).mp certify1090_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2312])).mp certify1090_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2320])).mp certify1090_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2336])).mp certify1090_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2368])).mp certify1090_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2562])).mp certify1090_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2624])).mp certify1090_2624 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2688])).mp certify1090_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 2816])).mp certify1090_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 3076])).mp certify1090_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 3080])).mp certify1090_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 3088])).mp certify1090_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 3104])).mp certify1090_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 3200])).mp certify1090_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 3328])).mp certify1090_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6146])).mp certify1090_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6148])).mp certify1090_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6152])).mp certify1090_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6160])).mp certify1090_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6176])).mp certify1090_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6208])).mp certify1090_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6272])).mp certify1090_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6400])).mp certify1090_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 6656])).mp certify1090_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 560, 1090, 7168])).mp certify1090_7168 ht

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H1_R1_H1_R1_H4_R1_H3_R1.H1 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 560] [1090])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 560, 1090])).mp certify1090 ht
