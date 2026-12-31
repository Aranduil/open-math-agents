import OMAReductions.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1

/-! Verify a bounded group of outside-star outside-star colorings. -/

open E19OutsideBoundedCoverage E19OutsideBoundedTree
open E19OutsideHybridTree (from_hybrid_multiple_tree)

private def packedPaletteRows : Nat → Nat → List (Nat × Nat)
  | 0, _ => []
  | n+1, bits => (bits &&& 8191, (bits >>> 13) &&& 15) :: packedPaletteRows n (bits >>> 17)

private def treecertify1042_1092 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 25,
    reject 25,
    shareMany (0x72998824ab374046561573ab8445178152b3b2975603616012340, (packedPaletteRows 24 0x8a805d200a811328099101c8082281112088824440ae1815090a8184b20258412c08a5801aa0214410a0224845230290914842)) [(0x1674374928ba60583a85933b769a1672a97b97565604815012430, (packedPaletteRows 20 0x1c100e00925009220490104500a1093048b821540c099004c0825805aa021440892044812a30290912842))] [exclude, reject 25, exclude, exclude, reject 25, exclude, color 0x8659b3824a38b573164076512b972678a475856014235012430, exclude, exclude, exclude, exclude, reject 25, reject 25, reject 25, reject 25, color 0x375490723624aa469896a98758a147982175856103612012340, reject 25, exclude, reject 25, exclude, reject 25, exclude, exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, exclude, exclude, color 0x01ab34492a870631b699b8a6498aa6b8789a156223641012340, reject 25, reject 25, reject 25, reject 25, exclude, reject 25, exclude, exclude, exclude, exclude, exclude, reject 25],
    shareMany (0x71b38043a829549539ab8209a3b387a5647a59276a10412712530, (packedPaletteRows 19 0x3e20068101300b884443022121108448245b4009900cc08458032a01940489086460322419090c842)) [(0x07398495b2587a486394762038871ab564716527ba10412612530, (packedPaletteRows 22 0x3400548099401c88264047120488454302a084d03036805b200d8116b0085014a5025221290894812a302d1208848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x095328794138593778b483b6567b522057456ab164201621430, color 0x3601721928baa476ba64453785a78b46795a886015202452130, exclude, color 0x39540475a83112a628736546948756477a81487010232625130, exclude, color 0x31905a37725a7967494086386ab35647ab9569821021261a530, exclude, exclude, exclude, exclude, exclude, color 0x03b15628347927085b187b99a64589537923665421547013240, exclude, color 0x29053937867a81638b8405998b765647b614940110232725130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    shareMany (0x31762704948ab065b59738a291a465729a76093b5613541012340, (packedPaletteRows 17 0x7880bc105d081a500d20278883c408a109504888185c09220290c80b60412a0154410884)) [(0x2659130a74a78056798a487951b4967a829601685631245012340, (packedPaletteRows 26 0xb40058802c041d4012901740839804c808e241710838825c121e0495014b6805b20158408c08b5805aa02d4416920b4885a41291216884))] [exclude, exclude, exclude, color 0x524086b716833578735ab0852456ab34677949a120142621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, color 0x2547901a378484a639a75649a752408627389a8163201621350, color 0x2a9b776bab76053192103489a58604596782965312651014230, exclude, exclude, exclude, exclude, exclude, color 0x7988946a43a2815732318796a597207586a1556021454014230, exclude, color 0x2a953089943a0658121a789436578746a578a56612431014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    shareMany (0x2784910473588a5465ab304862b39a65647a65929b10132621530, (packedPaletteRows 13 0x5c003a403d081e810330049010c4222091104286101b02016012a20)) [(0x0a293b8714683a07743a5293a81586b8a60674925614152021430, (packedPaletteRows 23 0x5e402ea015408b9804ca01e440d202b8905c442e209710238601c121a084503078121308158116a2075014250112410902)), (0x46213087475a376929a63a0937b591a9a568a9525614152021430, (packedPaletteRows 23 0x26082f01098026a4035021e501120208a05c420220870488821140c21a016c2085805a882d405094084904244212116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x58904b27856965413b54018783916a973a76b47210432132580, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    shareMany (0x2198364394650775a18ba096a8215905a233b4a65614526023410, (packedPaletteRows 17 0xf8202c013d0822500f22089015c442e121504878183c092e0292c2076043a80912416902)) [(0x31589a064b8707472b57b95a6271528ba90945865614323023410, (packedPaletteRows 13 0x7900aa805d20068415300891054502a211510298213c05298114a02)), (0x432896095a6b07b514813a9628a159b35a07a3465614526023410, (packedPaletteRows 14 0x1f0047480ba101d0222500f202b8905c0c260484c2076043a88254056904))] [exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, color 0x08323a46b60957a119738725b8a86520b768a56414253023410, reject 25, reject 25, reject 25, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3647208395607471b5259b8a874698608b16556112345023140, reject 25, reject 25, exclude, exclude, exclude, exclude, exclude, exclude, reject 25, reject 25, reject 25, reject 25, exclude, exclude, reject 25, reject 25, exclude, exclude, exclude, reject 25],
    shareMany (0x3a710657b568284792358740968a1365691b84650b10232421530, (packedPaletteRows 14 0xf1013820aa805520268411408b9404c882e181709078183c051d840ec08)) [(0x01984a3535a9270663874786199a578b298504655614231021430, (packedPaletteRows 18 0x2f008d42089804480aa2815120a88854411e1217084282434091e0296c80b6105b02115016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x89aa46041b93678731642087597b675284b7a0b120313832610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793a96a4352718262a71804586418798497b25975605136014230, (packedPaletteRows 16 0xbc013540269009408a94014882a404d102b82114092d9006c2036044aa02d4404a02)) [(0x463183968972a183974a50275825849b6197a9265605147012340, (packedPaletteRows 19 0x26201a8405408398054500e2407102a86044212a090f042b8125c052d9006c20b6045aa02d4410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 26, color 0x132754a43a204958796396a9b56aa9456a45b56206131012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    reject 25,
    shareSome 0x089953a7a34817494267a018b219828b7a964a8b5616323023410 (packedPaletteRows 13 0x1840bc0406012e810922099013440aa180f03048125b20155008a02) [exclude, exclude, reject 25, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, color 0x415a2398367756a8908a7798a62a79563856956014213023410, exclude, exclude, color 0x07324b5412a099843897b1597bb9852067b3556814213023410, color 0x08a59943a720126713a75a97383756ab6837a56414262023410, exclude, reject 25, reject 25, reject 25, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a2486478936b59a83204576279a83094587598a5636121014320 (packedPaletteRows 16 0x1c10552012404111068843440ae181704878214c0c099016c2076045aa029440aa02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, color 0x54a3079628a25692a08933465798a1757984387110262534160, color 0x253608ab79aa91b2b89543465775483a4a57b80110232435190, color 0x45a16a27b157b26a06745284b7974618b375665303125014320, reject 25, reject 25, exclude, reject 25, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x41b905a4372880766a4b3b824171584a2b5802915633656012340, (packedPaletteRows 11 0x3d0226501322068905c242a1091042a80a3b20258412c08)) [(0x19ab2389497aa4083764580461625790562877a65683251012340, (packedPaletteRows 13 0x3c001c202520268405300b9401c882a090f042b6805b20298414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x356297b6529438673b183949438b5a649b456a00112a2415630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0793428a273891051a6b87498a6b4a396b06b2375642161013240, (packedPaletteRows 12 0x4a803d081e81130c0b8485421220913042a80a2b4025900ac08)) [(0x83796098b32404577541a2582983642b890a52785611635012430, (packedPaletteRows 15 0x5e202e900742069804ca026404d12068825440ae1817090a8213c0c1e048ec08))] [reject 25, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 26, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x58747460359386629830ba751829a261473a9654b010125321680 (packedPaletteRows 13 0xb840ac0145201e6009220a9013c501e210f1029860234029840ec08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 26, reject 26, exclude, color 0x94a393775646a2b152769b8a522085741724a4b011303523160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x08274965481702a9b18ba692216b8985a60349a65633154014320 (packedPaletteRows 11 0x5e042a840d28079103c80922205108b8485c05159016c20) [reject 25, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 26, exclude, reject 26, color 0x15a3a794078728b90982a874b2980547b475956233151041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 25,
    reject 25,
    reject 25,
    reject 25,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x066352a12497387a497837583aa73948a05645469011202462130,
    color 0xa97887352473310565194126984a8972837932a85606541012340,
    reject 25,
    reject 25,
    color 0x67402a198246a563573380545384774896a96a580910212372610,
    color 0x2793649832a6571854a81759a98267508634a5315604621013420,
    color 0x40a30786372a548279175364346a869453a568939811202526170,
    color 0x27964a5398748631a5742978a8169192a608a2356503617012340,
    color 0x370263234780a691a84587a37a953a6987019a876541292012430,
    reject 25]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1092 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 1092]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 1092] treecertify1042_1092 (by decide +kernel)

private def treecertify1042_1216 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    reject 29,
    reject 29,
    reject 65,
    shareMany (0x1b423425997b0675b8768a3239185793a81a58b46802616013720, (packedPaletteRows 21 0x38023a043d0112600b220a90104501224091104884244122121504258182c09118408c08a5101a80892112848)) [(0x765423489b8a0671ab622a58834b5a36485918545b02717013620, (packedPaletteRows 22 0x1f100f8209c010d082a8087300b940248802280711038815c242e109504498210c09258412c089580224825090c842)), (0x75a42348968b067b91622b48839a51b698aa18549b02717013620, (packedPaletteRows 23 0x2f001f100f8203a802d081680873004910548082280711038821c40aa0848d0036042aa015440892044842a4095090c842))] [exclude, exclude, exclude, exclude, exclude, color 0x1872856974a0a61539427ba27534a5794b38165203561014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x09851723aa73562a78489454584a05713675469132109413720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb387a904859313749b224ab585a39075468a79b56212102518730, (packedPaletteRows 20 0xbe005e102f01074200a023ca012441311098820c122a0840d00660432c019500ca026488324219204c890)) [(0x23874b90a679153a7344a259534860654788b6749012102518730, (packedPaletteRows 22 0x1b1005802ba8055082e6011202b8a05c482e2217108b8823424060912d0065014a501922129089481522419090a842)), (0x275391a0867ab69a96754318938410654874856a8013202125630, (packedPaletteRows 21 0x5840aa103d020e4409202b8a00c40961217048b8222410aa0614d0056045ac01d5012a02a48852422d2056890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x508b46341a5975358b42a8779624706516a828021130327a140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6079a4581786129243a564ab1743460589789435b013202526310, (packedPaletteRows 13 0xd8083c023600aa810f280890154122d8110a80a5012a420d2056848)) [(0x80a17945363a72a2348564b981636405897a58734011202625310, (packedPaletteRows 24 0x8c405e0226a01740899804c5026221710898813c122da012c08a6025ac01d500aa0244a022422d2088902b4424a122d0896842)), (0x28479352a986170698b0454ab96a056483bb34855613a21014320, (packedPaletteRows 23 0x16200b01178026a1045020e600f28079103c80a61213084a8220c10aa0496c0855805aa00d404e94054843a121d088e842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x284a35797b8693392456447685a392579871a10011201527340, exclude, exclude, color 0x904613a43b72a96578448726a7902846b687480121303263910, exclude, exclude, exclude, exclude, exclude, color 0x801a945b6732ba4953564a5619605487b368509311202426310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x48a97239565b0619237ab0757264530584769b6a5613421014320, (packedPaletteRows 18 0x238009a001a103d02265013202b8813424060615014a6105302298090a8085105a44212090890)) [(0x3a4b59238476051897b790868ab46208697546975612531014230, (packedPaletteRows 21 0x17a003c401e080f01155001a10550112501720298a04c4222090303028125b0209600aa80249052422d1216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xb8356494805197637095a28a76a3b067844b856213621014320, reject 0, reject 0, reject 0, color 0x84b23309856b6b517214a8979654254387697970123510132b0, exclude, color 0x8237b0193a9a737b86948b2468a90758466a4b9126102421730, exclude, exclude, color 0x085b4835a7860321791975b93b45a748507ab56212431014230, exclude, color 0x438895b321606627b9085b7284564037899577a135621041320, color 0x65031b9a4599747527586a3b45b9a036247b60a121307423150, exclude, exclude, color 0x0948521bb694093a6b8a235647a38615b02698a112532036140, exclude, color 0x01548b276a6b36a26a5b182a454980ab577ba56313421014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47a68073993b163297ab5481a9b858427b9214575602631014230, (packedPaletteRows 19 0x26202f02098087a0445011a500d220290104442a0911024b6045aa0094410a0274883a422d204a890)) [(0x98a52034835767a674224a851759441568771a65b802313013620, (packedPaletteRows 22 0x278013a009c404e082702138028a040444121095024b6803308298116b00b54032882d4056920b4885a422d2048890)), (0x8577403656a919913b449a82354262873a6ab687b602131015790, (packedPaletteRows 17 0x11a008c10460226840b40479403c882a40411104848541092028ec2045401280892106902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x527688231739a0948370a6254651049a368397a8b615142042350, (packedPaletteRows 22 0x17401342069403480a2210f09018424c0c060496d00b6103b012d6010a80b5105a80ad2416910b4821240ad1216884)) [(0x1378a241bb32706583709a14465a05376b8587639624251081340, (packedPaletteRows 17 0x178801c0155011a440512028825c242a109504468185409116014a80a5105280a52212890)), (0x298b507343a978895a26395ba2b40b5796a148ab5614723013420, (packedPaletteRows 14 0x2f40058809a045ca00640411400888342422060902486023ac015404e920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x376275a948608615a3a90579875096a7284568a121231029630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x37970898a56825474695164a0514679a1a954a4212303613720, exclude, exclude, exclude, color 0x549837a13816735a2a9484653674892079a2310025161264350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3927ab964a65016ba1324075173a9075648469728514132027630, (packedPaletteRows 24 0xba804d08268097300b8a05c442e2117104b881542416090b04228184340098410c088580428821405094084904a44212110902)) [(0x8176b2083a446ab3581349567a4650658475974b9513212072830, (packedPaletteRows 19 0x16402300574201a0434a0164057120a8483c12020897030b81204051d8414c08b5804a80812800910))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x60385219854087837a0423564797a648a476129112532475130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4199a32a78507873289b0425764604593a7a84195616521041320, (packedPaletteRows 21 0x750039805c440e2051084a8215c0c1a048d014b6801b08258116c04b5801a882d4056940b4905a422d2096902)) [(0x4186aa0298b7939234b08a25764b34560893b81a5615621041320, (packedPaletteRows 20 0x7c202600aaa013420ba0234880e404f140a88454411e088f042b80a3b021d600ea2075013a481d208e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x09427ab546a84b74b0875389832750a93182759121531032a40, exclude, exclude, exclude, color 0x920a7348851168b9b6a5472608659734376a9614231015b4320, exclude, exclude, color 0x065285a4467819487339a76419705ab6a38796a213503125840, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b57a974879280a936b106a762935048a67294565614231021430, (packedPaletteRows 12 0xbe001e202a840d408ba0244a01e405314018482b08158096a80)) [(0x2951aa7b735680b9643809a53716b0485197b4655614232021430, (packedPaletteRows 16 0x2c2016082aa0174203a043ca02a2815120888854422a208f0906822440c158112a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x9a8406515772474853a6b6a53186074a51465b0313202126430, exclude, color 0xa73298796073568414a5929a349652487046558011231462730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3baa82966241738127a04586958764698577958a5605121014320, (packedPaletteRows 16 0x3e001e800f10078203c015d402e84174084a0254a00a2113048a6045aa02d4412a02)) [(0x9564767125a042b239518496a348638451a8a5977b01232038560, (packedPaletteRows 16 0x9e004e10070213808ba1055021a600922049015c482a2115048b8185c091d500ea20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a66b28a738143827399a7b645657309841389b7b912402145360, (packedPaletteRows 17 0x1c005c0255082a8115404698034a00a220b10428812c21060851030580a2aa02d440aa02)) [(0x0b83b2a88241547a4599471b4565390b71aa97386713202152340, (packedPaletteRows 15 0x7002ea00f420ba041c882a405109088420c1096028cc20660232a019440ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3802a76a8976546795842534495073a66754901122101438720, color 0x21853baa694856b46b98a45630a81b947983a9a013212052360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x19a3b8b9425067275a3576657247365a89bb96a5a803121061320 (packedPaletteRows 20 0x1c4045400a8413408898024a00e40511208884444092120908408225c10918414c0846025aa0114408a02) [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x48b652a12462957b586b895430645789a38959a013421061320, exclude, color 0x7593216684a2468a8a93475605a91873415399a103272075160, exclude, exclude, color 0x1a327ba9b70822394682b69284798ba6a4b3756406191041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3967554a4788a02590986a12764a0895647b84756411323023510, (packedPaletteRows 16 0x3c405e008a8413408aa023c882e405710248485421220917042281213022d8096a80)) [(0x04863b5a7548a09a717835a239634b6a520295345611628023410, (packedPaletteRows 17 0x95004a105cc01a500d220b8a05c442e211710278424410a6061302426045b012d5012a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248b702a695181a36908a57a9b634578096a36975653121014320, (packedPaletteRows 16 0xbd0016200b04058084a8025022e5011220b9011c412a0856c2086045b011d500ea20)) [(0x278a70468941b1239908754a576349b5086638a75653121014320, (packedPaletteRows 13 0x5880bc1016021e840f404a94054880e209703086044aa01d4416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x165b83a898439a7849b5347809734b2a42a97a72021310b1280, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2143906bb540675976a4a26b63a547193a840845a872312013760, (packedPaletteRows 16 0xbc40160806840340899801ca016441314098884c4222204f08458182c092d8116c04)) [(0x14a830599b5067728b629b85b832453ba7810a856572616013720, (packedPaletteRows 13 0x3c001c04254012840940439801c440e2053084b8245410a98414c08))] [exclude, exclude, exclude, color 0x0b73a2399726894714065a9368456970b885656125731041230, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa54910378b6724268b8639437563609a8b7673a90911202a23140, (packedPaletteRows 10 0x178015840ac08560216840b40489405c44062083102)) [(0x5a6b1038673324256847a3437560ab987467b6a8981120242a130, (packedPaletteRows 15 0x2e2017080b8105c022e00aa8101404b9805ca01e40431041881440c01a012c08))] [color 0x619023ab54841547274ab437567b15693879aa9019602562140, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x148a03277b582975a90ba684b5767a950483a8695623141041320, (packedPaletteRows 11 0xe402f080d40439013c241a108d044b821140c218416c08)) [(0xa567674883021926b01968437562490583795417b821351034260, (packedPaletteRows 14 0x2b8015900ac2056082b0215808ac02560096840f22099014c10ad8116c04))] [exclude, exclude, exclude, color 0x7869aa247182935613a437560542936831568b9021901385270, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x265083043913b246b5a784aba374b580b9a768a172186067320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x8569a737b0486235940297154367380194529745ba12132051860 (packedPaletteRows 17 0x118808c104600aaa00d220a8a034482a2215108a882544092120f04468185b082d8116c04) [exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, color 0x3890775641919384265b7ba9850348595476387622101516420, color 0x254a7769049514b2980b676a30654b91b96416a132372013470, color 0x95a064b737834ab496751476207594ba6ab4976122313035210, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x23b860b3a54067745684a5629164559b810137248972812013760 (packedPaletteRows 8 0xbd001d022a5017220b9015421260909014) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, color 0x9624368a5778564a81047b74262784355a39104103291512360, color 0x16208435079396a7784659573a857620ba42856a42131014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x319529738ba016a45b870a5165848a0356bba1475624827013420, (packedPaletteRows 11 0x1e040f004340489404c88264045120b8813c242e084f030)) [(0x0ba861a917b2547386b967a44563490872b592388b23101421360, (packedPaletteRows 7 0x56801aa00f42079102c80a61213030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x384a20b6a470159877b481b7a86684397a0193a85623621014320 (packedPaletteRows 9 0x1322049014c480a211509068425c1226060d024) [reject 0, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x4938472501716367098ba765306a4875a975656253121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0b892b3767306a548a59874276594675ab018a565619421041320 (packedPaletteRows 10 0x2e8107280289054442a120708448243c109a0613024) [reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x682405a3a96527975868397a36418409851265467a1320a124530,
    color 0x57291468a17860423593875a634578a43799a3257502141031260,
    color 0x584903787a627686a3565192645940a517832598a013402124360,
    color 0xa83420458a6016926a7891497a556934780137986573521014320,
    color 0x7045582aa693a66738247524a986980274a936740715101312650,
    color 0x233568a7498072893a04658742504593a689a4535617121014320,
    color 0x9a82a043674553647361582976865094a2747a890813201521430,
    color 0x87a9389a663028436027857562840593a76345a95612141041320,
    color 0x750763a3958a64372925488641730891457298434a12162081360,
    color 0xa8438676510581a9709a46579269460a7383a4986523721014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1216 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 1216]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 1216] treecertify1042_1216 (by decide +kernel)

private def treecertify1042_1284 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x3942b0938761b276a753a41a9641a79a3826a9535601246021340, (packedPaletteRows 25 0x118808a405d10268411280791004502e1811090b8245c112e084f03078122320158410c0885803aa0154410a0284904242212044848)) [(0x96ba7026238b1095474183879b38a96ba894a1875614232012430, (packedPaletteRows 22 0x2740138026a4035080e8115300a9102480822203048b8223c090d9016c4056102b02155008a2055012a50292054842))] [exclude, exclude, color 0x78a9415262a0674b9562a91a97853587b879456104536032410, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, reject 29, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, reject 29, reject 29, exclude, reject 29, reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, reject 29, reject 29, reject 29, reject 29, exclude, reject 29, exclude, exclude, reject 29, reject 29, exclude, reject 29],
    shareMany (0x498a3079392410b36b578726b3853ba67902ab575614152012430, (packedPaletteRows 16 0x4c202600a68413408a98054a02a440510218244320218816a0224883a42292052890)) [(0x0b3142983725a875448ab6a08595a318b07726ab5614132012430, (packedPaletteRows 21 0x17c009a043c808a220f102a860342426091504468183405158112b0075402280a5281291094815224210910842)), (0x28413a97367a45b3873959ab26b896a54676b5290710102612530, (packedPaletteRows 15 0x1700228409140a89054408e120b08448242410a6028ac4046045a80a1210a8c0))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x027586749b38340675b9b157449791b03a18265123696021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x063b84975912a323ab4358998a6454676a519a9110202425130, color 0x03b429879985a43a7b1a0287593bab0942a5156814b32012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x31a58802b7594579379a6ab892ba6294b8764b710613201412350, (packedPaletteRows 22 0xf40178803c012cc016440d20248a04442222055090284224122a0294c80a6205b021d5010a0254a02240950916844)) [(0x0b96b42a3a651839b8a35564958ba23846774836a610201412350, (packedPaletteRows 20 0x7c010d102e840f202489024421e204508418213b201d880ac0825803aa02d404e94024843a3029108a848)), (0x08b97451163a23798b98a5646a5b4385647a457b7910202625310, (packedPaletteRows 17 0x58401a404502126013280b9104c8086181504238125b2029810ea8045011a50290906842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x01872253673a36853a59564845a9a967a964196410201412350, exclude, exclude, reject 30, exclude, exclude, exclude, color 0x0b3186a82a3a781b47b367a1b4347685697839b210402642310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b69713469782963723b8847ba384975a4869465ab10202124630, (packedPaletteRows 21 0xb804ba205d0226441320218900c4406210b08458222c0916028ac8056102b020d600aa8055101a44151214884)) [(0x07487482623a96a735a4b1a058a3875294076b565615231012430, (packedPaletteRows 16 0x9a2034a022404914038902440a6181304818185b202d8116a80b4901a422d1212884))] [reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 30, reject 30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06587823439ab74193139a69ab68a9508746556214251012430, exclude, color 0x0ab452679626ba335437856a673925a4794ab9b110201312460, exclude, color 0x09384193676b4254b89b65187359547863643a6120802523490, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x378910244b538a76b947664971251841258a78515603256012340, (packedPaletteRows 22 0xf0407802ba103d0226501722099015c4802221510288605c0c2e0490c80861012c0295014a20a4905244292114890)) [(0x73bba23492488a934895704576695a41538a578b5606212012340, (packedPaletteRows 18 0x1f800f8088a205cc026501722008884c2426108d04818125b20058402c08358052a0294406902))] [reject 29, exclude, reject 29, exclude, exclude, color 0x14ab082a29696433589689a416459a257675156303251012340, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 30, reject 30, exclude, exclude, reject 30, exclude, exclude, color 0x1478a8334b9829231b09768b3691786b2564756602154014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x76b309428a82721a6885a436ab14564b3475648107212035710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42ab5907537989a4375166258aa6819a784783460613102412350, (packedPaletteRows 23 0x5e801304054808a205cc02e5017220b9014c4826221310898812c301a120d014b6405b0821405692024885a40891216884)) [(0x329655078759974a74816a2865b6a1a489748a260613102412350, (packedPaletteRows 22 0xf40078803c101e008a901740889402c50162113042a8185b202d8416b00b5405a88214056920b4885a40891216884))] [reject 29, reject 29, exclude, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 30, reject 30, exclude, exclude, reject 30, reject 30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x562091a7a59498b98608764a8487462a346576312021572a910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 29,
    reject 29,
    shareMany (0x91324807748b696589407b5132715482039ab5645615236032410, (packedPaletteRows 23 0x4f00270113802ba2014c02a40511408888444222204f084b8245c112a084d030a6105302296014a20b5015248292204908)) [(0x089941b64b3270a24793746868a747a9610b315956132b2023140, (packedPaletteRows 13 0x114808a2035022a44151207842540c15840ac0855105a4821210a902))] [reject 29, reject 29, reject 29, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 30, reject 30, reject 30, exclude, exclude, exclude, exclude, color 0x054b6a56a3935a9473156b972512467846ab797210203132450, exclude, exclude, color 0x394517886a64049a0895192a65a098672a74956715323023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    shareMany (0x978a71281630bab3a8724075625844057683a5685653161041320, (packedPaletteRows 19 0x4f002740138809c104e042701138049c013d022a6017220b89014240e0845030481213022d500ea02)) [(0x723b806894a172a1b23904753a576645078427b8565a131014230, (packedPaletteRows 13 0x17a008a405ca012405311068424c0c1a048d01436405b08255010a20))] [exclude, exclude, exclude, reject 29, reject 29, reject 29, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 29, reject 29, reject 29, reject 29, exclude, exclude, reject 29, reject 29, exclude, reject 29, exclude, reject 29],
    shareMany (0x4a58184b176309b8798a5670422ab740257689a65633151021340, (packedPaletteRows 15 0x27002f1009820aa4055100a8117280791034442620470c0b8485c210a090ac08)) [(0x073b15497862963132978a8746564986457194658a10202524130, (packedPaletteRows 12 0x7a045cc0265007220a88854240e061501436405b102d8406c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x042625385a89a76374413755a894a72368981b5160201312640, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa08620582591438796b3ba6443765b94635563497511202432180, (packedPaletteRows 16 0xae0056202b0815808ac025600a6841128098900c30221217084b8220c10a6060ec08)) [(0x042756863ab9ab3435428956b59a1148573ab9288910102312460, (packedPaletteRows 12 0x6a402cc01a500f202b8842c409a1805090982213201d880ec08))] [reject 29, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 30, exclude, color 0x0a92686237539a89347864375689147a7841a57110202642130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa8295033a163476895a298434376507684ab4a297511602492130 (packedPaletteRows 14 0x2b0815808bc01452022810d220b9012c4416204509018215b102d8416c08) [exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, exclude, exclude, color 0x149a9a648032834903786a27898047b97b64a56376121021430, exclude, color 0x24968b37a3854b4a874624a67b165783b563270510102321540, color 0x7b4547373a5a695395061b25692046786a9b11901132362b750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2796815b2936084853b0a596b7492a06798347655613145041320 (packedPaletteRows 15 0x17000b0405810bc043d201e841110888810c212e0915044982124092d9010c20) [reject 29, exclude, color 0x0627372b8054198b15247a87949267a0b97a156345891012340, exclude, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 30, exclude, color 0x8990276807531a525a647a278674a86046a9365135821014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 29,
    reject 29,
    reject 29,
    reject 29,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    share 0x594864395373761826ab7a38b18a792726b89654b010205125630 (packedPaletteRows 0 0x0),
    color 0x19a73252436738499843a460578157a75185a9866506212012340,
    reject 29,
    reject 29,
    share 0x964ab2524587589a473378968b746693b5a586a40310202162570 (packedPaletteRows 0 0x0),
    color 0xa93a28447253086289380965954a703a5747485a5616121014320,
    reject 29,
    reject 29,
    color 0x9869772a93a706253a804586a7529805197435a85614126014320,
    reject 29]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1284 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 1284]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 1284] treecertify1042_1284 (by decide +kernel)

private def treecertify1042_1312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x194790a337ba28ab4426b9676b789837965a3b675601212023410, (packedPaletteRows 23 0xe2007010d4088a02248802280709088425c0c12048ac8056202b0215600aa8095102a8095280a90854812a3015090a842)) [(0x19583086694a24a97425ba377a3563745b6a74355601212023410, (packedPaletteRows 22 0x710038086a404d0226809128089104480822817110788434242e0616c80b6045ac0255016a207501425021210e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1347a09498ab76a16b58369a297b25b49a59656401723023410, color 0x1a398407598362a724575a63a79558478723465021916023410, color 0x29461083896b58947b437167354263b8a384656101529023410, exclude, exclude, color 0x36259a785870498a690672174605697274a5846181323023510, color 0x2318607b472a785665458177a9430465288a44b132601531270, color 0x13742485641206587a5a67bb95749b72987b165031296023140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x16546893103792476374952486984715a89347b201253058160, exclude, exclude, color 0x2a74308938a8b717b87b9a9b610794a86b14956412323013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8326946a739814502b42095795437075468a75285a18132019630, (packedPaletteRows 23 0x46021a500d22069012444122043048a821140c2d9016c40b6045ac02d500ea02b4a05a442d210c902b4605a242d0908842)) [(0x8451497b5a63a3b073a20384b6a81086457798426b12162018530, (packedPaletteRows 20 0x2c08251012811330059403c80a6281311098844c410a1215044a8211b101d6012a02748452240d0904842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x396075a6459710488440875a587970562859a69121323a23140, exclude, color 0x529307643a9a084601a8598435680549a48568b12132a523610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x937a80434686791a46a63151b8659748b597808512403153960, exclude, exclude, color 0x301a62775b954a5994b3aab69308546745ba776213102412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4637889a25a410837b5a08924650a75368937b495612521014320, (packedPaletteRows 25 0x98046a400d1026810f30079101c80a2211110218215c092d9016c40b6045b01256010a02b4a05a422d208e902b4605a212d0914844)) [(0x0123b7354536a8b07699b8297468496b370b78915618621014320, (packedPaletteRows 27 0x5610129015440798024a00e4407202a8a03c440a21150c0484854122a089504226405302118094b00a5403a80a9211490434812a30151090848))] [color 0x08aa428997533972681067924843658097b7a56123451014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, color 0x4085a27626383514a969a364a90756489584a79113202182530, exclude, exclude, exclude, color 0x0a632b463b819807458747849b47936bba76497213261012380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x23543076798097a5468637685189265b9a1b8a5112523013970, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x315a7098248986737a5b85a14276560345a8796a5612421014320, (packedPaletteRows 22 0xf40079003c105e04022801110b8483421220917030681234052d9016c08b6025ac0115016a2094884a42252096884)) [(0x19567834384aa70924909a577a25640897562b575621313023410, (packedPaletteRows 24 0x1c400e022a8813408698034a00a440d20288a0444422211110248225b20298116c04b58042a02d4416910b4845a41211216884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x4637a2048537557bb572a36a9401984623a138b121405263170, exclude, color 0x3607a89195358a4a4295186829466ab2844652b013205169a30, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x076423a2579baa578a0619b17619b5406749656314232012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x179a73468b312b97425058676a4b5b8756393b515601242023140, (packedPaletteRows 19 0x46201a810730089405488264041110388444301a0917024b80a4b20258110a2035014244292116890)) [(0x139a36a4b45828b9426058677ba358b9a5398b5a5601212023410, (packedPaletteRows 21 0x38801c041d201e81152209901345002220d10868823440ae120f0484812232025810eb0035401a80a9220e902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6849501636427485a737598781b3574649b85ab103212026430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x042973498a389054a151a493b7849780a785165122375013240, exclude, color 0x3a79046a2b526682b5791974b54987ba2145756103631014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x894436983a510a54b2610785783ab206893257a95611625023410, (packedPaletteRows 21 0x118208c011d201e8109300491024809a280d108b81854092a028ec8046024ac0295006a0274885a4129120e884)) [(0x034674a8a571750689413785ba692b5487028b345611623023410, (packedPaletteRows 21 0x74809a0254a01a4417108988254302a121308498223c10a60284c04a5802aa025440ea02a4885241292046890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x68592062b15367843a5489bb9408b54291ab9a9112303435260, exclude, exclude, color 0x895a02823a138747a575446556b4709a64715b9013262462380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258403597a6756817b63aa6b10ba46753a74b56412123013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3b88a2049a51793465b469ba5b378075648a916b7411202682130, (packedPaletteRows 15 0x1e800b20078203c082d0202809328089104480aa204b048a82152c0254056908)) [(0x57a89104b363748296323945a4936086547687594212102571830, (packedPaletteRows 21 0xb808ba403d02028083300894044880621170c0b8485412260494c40b6045ac02d4416a02b4a05a442d2116902)), (0x217a4b8696b705148694a081354a90856476b84a5913232072630, (packedPaletteRows 16 0x2c801e02269003408a94054882e2817110b8845c4126120f04878213b02212810908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa734108b5783485b7342a4639a0857462b67552612102a61830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8351903498b2b467728574a69514079583664589b711202625310, (packedPaletteRows 16 0x8c041d200e881540879105442121095048a62003010d6012a20a5011a50292086902)) [(0x2966305885b39874ba9a9457b4140367a8b7813b1411202726390, (packedPaletteRows 17 0x58402c104d2026810940469403480aa22070c05824330201808ab0035102a5015208a902)), (0x70b6a19838b4853a83957b24756b59047a8a67499022101461320, (packedPaletteRows 16 0x1c803e080e900728069105c412a204708428245c11160616c40b60452c00d4412908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x209368448535765757487659947038167a896a0113202162350, exclude, exclude, exclude, color 0x9073535b2b8a46255747ab4540198376a84b7b4113202a21350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4293860aa85074b291783575a39934578a08a4955611626023410, (packedPaletteRows 21 0x98202a0415012e440720268a03c422a1213084b8185c0926028ac0836025ac0214416a0274885a422d2096902)) [(0x2b548907a360a58a51387676248578a46b039a676411423023510, (packedPaletteRows 23 0x5f000b04058042c015d202e880f4089980248826281311098844c410e2055090584233021d8096b0085011a442d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03a587684b2628139b5b8547760b459854736a9211203453610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2318406987317836b9540a576a9757359406bab95652621014320, (packedPaletteRows 14 0xb10178202c0444c026501122089012444261203042b6405b10298112a20)) [(0x0b463381239796a54859a06725764a79580648435612521041320, (packedPaletteRows 17 0x17c001a405d102e811540469013c5026220710478600c242a108f042981854092d5006a20))] [exclude, exclude, color 0x621506b7a93ab587b8927155814948379aa3289013802721350, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x07931763b896452b86846527ab258013974575a123104241360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1567884973604798439356472943668b359a2375ba02121051840, (packedPaletteRows 11 0xe2026900b408a9014440aa084d024b6204b02214410a02)) [(0x13a738a629b08b6a9b6b973aa4637275986472b55602141041230, (packedPaletteRows 13 0x38803a2044c01e500f22088884442222045044b80a4310118106a20)), (0x9568aa32b390174813b486a9b24956843ab354897402121016320, (packedPaletteRows 17 0x13c005a405d02168091220a8a054422a204d084b824240c19900ec4066043aa01d440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5073b79b458124832a4984a1465a380796b8975a6013202127340, (packedPaletteRows 17 0xba005c102e04170097480aa021c809e221510418604c24060883042981832a029440ca02)) [(0x4b96307a854324519b11582a56a80a6b954265487a12302836910, (packedPaletteRows 12 0x4c105d102e810d28099101c120e089102476403b10018086a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2763566b143a58a9597a6456108a395b94a5ba7013212092360, exclude, exclude, exclude, color 0x08a86217243685baa6b48465b50a37417314997312502451360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x98335246728b1a63a89791426750493a8761a7895605421014320 (packedPaletteRows 20 0xbc204e022e881140869401c880e4057140b8605c12020897042a8183b20058816c08b6022aa02d440aa02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x314a812942a36a967a258967063759849741865205651041320, color 0x19287a823b0a2393b99a267b24396ba8a43b856406161041320, exclude, exclude, color 0x7598b33624679a175243b415497580ba62b988a102312043710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x287433a9a56163b170574678a6564357a98a95875602121014320 (packedPaletteRows 21 0x5880bc10160222901144049804ca02e440920238814c30261217030b81204052d9016c0846025aa00d4406a02) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x197a05327b9a8a73849a528b75085b975b9a765432121014320, color 0x37b52482b79454965684b45601563b896a37878103212012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a9163a7ab390854427079562457a31209758b815651326023140, (packedPaletteRows 14 0x2310118208c043d202a8083280491034501a20530489821240c2d9008c08)) [(0x38a6b851543a0b4942729086913a50b69a8537325641512023410, (packedPaletteRows 12 0x8a0434c01a5017110b8843c409e084902476403b101d810ec04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0942467b35ab693b87a413549868b025a9a5756128631014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x756a9054a3b1587960948723486327b508ab83a48b42121013590, (packedPaletteRows 14 0x1f10038407c043e00a66013108388224212e084d03068121c0519900cc04)) [(0x7853109a4680214bb68325437655ab716402658a9b12472058130, (packedPaletteRows 13 0xf8807c01552022811140439400c40aa120d03096404b100d8112c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6b7074b83928798a327437563051ab692439aa9112602863170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09b5a742514326629b694343765396078ba7a3b98511202a37140 (packedPaletteRows 13 0x1c009a40250216600b220590154502a211709018220c10918810c08) [color 0x294047627845ab5aa08748a79316807239b2156311595032140, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x647a0337132542949a753873695967a45294848011602526130, exclude, color 0x0b36482690a57982796437569a41873075a92a8112352034160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a798285673b0a69440a92b4852054638a73a8745623151041320 (packedPaletteRows 13 0x3880bc0415202a810720288885c421e180f04868183b202d880ec08) [color 0x391a48730769525980b9461b74b6137a7985b56243125021340, exclude, exclude, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, reject 0, exclude, reject 0, reject 0, color 0x1a80a27670984653b398729673769a80385a656442121031420, exclude, color 0x147028b3287a35905478a57b458360ba679a5563b6161014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x48b930a689317b529a5016b8756982850b9a26b95632541013240 (packedPaletteRows 13 0x17a004c8026201304098081a203d020e2207108388134301a1083042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x19237a9b20596b3868029759b808a76b4a65b56842141041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x093b86a75b621743a3767b144565430a8b21a239b821501425360 (packedPaletteRows 8 0x9a404d01226011110888444409e108d030) [reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x087439728aa75a92680953261498607a953a856216715013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x089b63472b8309b85a59612475647685b90196b85612421014320 (packedPaletteRows 11 0x560422810f280a8881c301e120908438221c10aa0615014) [exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, color 0x04995385a8783a17049627a5743ba0583a87b56b12521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1a630582b8a936b8979451427653059876a974a15642621014320 (packedPaletteRows 12 0xbc1045102a810740408a004441e1207084882444109e0607024) [reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x073590224697648a58aa913483571628a19756454a13204152630,
    color 0x681a34793a82170542989a17a7369987a63753985601262023410,
    color 0x389407626577593a5a3a29176544078319663a188912402146350,
    color 0x8978549175426a08426367a17893a469758935746501212023410,
    color 0x50843756a9742695629a35a536193a017467631a0812402143750,
    color 0x8791058a49567143a1a9383654a70a68495597386821202425710,
    color 0x8a3709456536142696857192768709832a445879a413205127360,
    color 0x843a9a754916031854078a7628503a49875598a76523121014320,
    color 0x655037835048914383184687426a6742350196759a21271062580,
    color 0x894763854718065a7109a69462506a59387a35896523421014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 1312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 1312] treecertify1042_1312 (by decide +kernel)

private def treecertify1042_1344 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x1758a02423a5987498bab98337165a984b56495a5603212012430, (packedPaletteRows 18 0x704038024a103d011a405711098605c2426090d042b6405b020d5016a2074845a40a10908842)) [(0x817ba02325a473641587698a3b68a985716a47685604252012430, (packedPaletteRows 22 0x68113404b9805ca02e4417202a8814c211e091304448124b2025840ec08a5804aa0054412a02b4841a30250912842)), (0x4b85982a23680151b23975489a5b6346975a6b486503121014320, (packedPaletteRows 24 0x4d0026022e9013408ba022c809e221110888823c2426091504278183b201d840ec0875803aa01d440ca02749012421d2054848))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3269845495b5b8ab2a81971a6209b6158567960120343123540, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7958a246526b39ab35a40376a3b740754681679b6b10212412530, (packedPaletteRows 21 0x11a007c204d202684134089a0244c022501122089015c480e18090308640430229405090844814230210910842)) [(0x413952a8829aa73643930465b6a34085467784695910212612830, (packedPaletteRows 19 0x5e0206810f202b8843c40a21817048a8225410ad9016b0055402a80a9221490274605a241d0910842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x480155a694b62a93a237468765846075ab97308211203735140, color 0x9ba4883963a27135b751aab845075468145a950710232128930, exclude, exclude, color 0x34817a4b23960856a3745ab965b77456a9b7485011232062130, exclude, color 0x750a39b3527629b95a4631b76a0674584695b9a213102417530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3428b684a583107b652706279b50a754638946785613521014320, (packedPaletteRows 24 0x3c0155202e8409408a940448826404d108988154302a1203042b8121320258114c0495804aa02d405090894824a30251092844)) [(0x390a284b6537198b7565742689b784023964b8360715201612350, (packedPaletteRows 25 0x7a009a405d082a6015280a9102480a2241111028843c11060857024a6405302298084b00448452412920528c0a4425212290892842))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, color 0x0149742a35a239a357564a9526038497b839179618201612350, color 0x7a359316b4a4a76579046b49a50756482847995120132b21730, exclude, exclude, exclude, color 0x269385b7ba6973a3495744a16b3b91768613a10014202726340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x209508113866a7ba3756487b919a5b6776ab8ab315202729310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b27365a9a74062715914058a9485305487694875613621014320, (packedPaletteRows 24 0x8e004d202e8415408ba0234c026500512068844c300e109504838121320098116b0035401a882d2416910b4845a41291214884)) [(0x84765b29932b062b9351405879b4530584769a475613621014320, (packedPaletteRows 24 0x8e00468023101180869805480ae2217104a8814c3006060ec8076105302298094b00a540528829241491024845241291214884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x8b33a426295b6a512317038746b8b8547667856017451014230, exclude, exclude, color 0x2743803463b945a9765746981b41097836b1880175202621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x52069307a544698a876923465761943a70a9708121352723150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13a4b82797582b648a505b32732a8ab3476b83655604795013420, (packedPaletteRows 25 0x3c001d004e200704038101c040e00a6900d4206910248082221110428604c211e0915014a6404b08258104b00b5104a48252112902)) [(0x127ab64973b582b9a23058463a9b7462857926ab5605131014230, (packedPaletteRows 19 0xe080e8109404794004441a211104888215c0c2e0486c8076104302116010a2085014244112108902))] [color 0x270a308149b673965756495a4b1396a787639b6145202421350, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa64b324799a172a84068529a78039467859a756315125014320, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x280980359b638a19b65745b64aba938646a8b6a141202425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a83792357418519a897ba268ab0459a38a894b0623101514320, (packedPaletteRows 22 0x1302178042a4035022e808f300789034421e208f102b8422c0c2e0496c80b61003012d5016a2035015a4401208a890)) [(0xa3458167917b78658ab802a946503592a47279abb920141241380, (packedPaletteRows 18 0x2b80074803a102ca01a440b20288884c301a060d024b60232c02d501692064881a41192046884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3874650746a05ba2318967a8a2b436809b86765113525024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x856b729343695b3a7816348974b83085647ab9681010212472530, (packedPaletteRows 20 0x2c802d20168417300b9105480aa20490c078244c112a084d030080a3308198114a2075015248252116902)) [(0x2b647136578a037b938840a238a9408574669a789a12192041730, (packedPaletteRows 18 0xb004b4803a045d0106600b28049010c4216180b090a822341095840ac0855102a80ad2406910))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x560ba4272763b562734b81a879076845945ba82813102451630, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x528843973b12696b15406823b7186547a768969014132027530, exclude, color 0x3506571a832a5962a8963147980657488276978413102421530, color 0x35894a874b4b8597a291b81a570b4a8726ab960190353123450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014938976844a7a7924708b2a69287a306935a185613261021340, (packedPaletteRows 19 0x5e021a901740889804ca0264051108482414112a0616c2046045b012d6006a2055015a482d208a902)) [(0x035134866799a3a29b370524697b927406a87a565611425024310, (packedPaletteRows 21 0x17804aa101d01126003220890154482e2097084b82244109e0617014b60442c02d4406a0284904242212096902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x04b839177bab689368724657a730864b7864b59322141061320, color 0x0a2987387b34a29b76b8a4a627763b98403ab65119421041320, exclude, exclude, color 0x21495388b3b05378429492b87a3594b8a8b1356019521041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x067a37928b4131a8b4a07228456b45a307995b475623151014320, (packedPaletteRows 19 0x5e011a900d4202a0435011e601528099013c42221211084b8224c10ae028ec0895801a80a52410908)) [(0x0453889aa84161b272a07974926b7653084936475623151014320, (packedPaletteRows 24 0xbc0255201e810722099013448222211108b8824440aa10970449821340c2e028ac2056043b01256010a02b4885a42252096902))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x056b253846763a370a81374848a6307594ab6a9121242075610, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a54276b87a0958a67317a6594b8a608527492565612431041230, (packedPaletteRows 15 0x1f000f10078089a0455012e501122078845c3006121708488182b02215004a20)) [(0x2194b8aa3250a674a92b5016976546059b73a3655613421041320, (packedPaletteRows 17 0x58087a1044c01e44072027890444422210d10498243c0c219010c20760443010d5010a20))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x244aa33790857a9489046687940698531a35675115212062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12b6a793574a9bb298340685834a70a9267985265648131014230, (packedPaletteRows 18 0x708038202a403cc01a501722078903c40aa1801044a8215c0c2e048ac80360452a009440ea02)) [(0x16b259b723903587235b8264a45723786b54963b5608171041320, (packedPaletteRows 18 0x710158086a10350222440920298904c44262117090a8242410a99014c20460452a029440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1389b4389b76a42ba604a699a27b79382769365a08121021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x753852712833a468194968754650976a834a4637b010212452310, (packedPaletteRows 13 0xf8205a024480a62215102984804052d9016c2096025aa02d440aa02)) [(0x083b576a46157962b93264ba4561b093457397ab9a12102451360, (packedPaletteRows 16 0x8e0045202284114088a025cc02a5007202789054300a1215084382142a021440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x2a359a1769543697706a4456097348a56874a8a310212452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1a837952a3903589b2a7b5b2986645b7a3945a6b5602141041320, (packedPaletteRows 19 0xe202f01154086a021cc0224407202988114241a1081044781834091a0290c80b61023011d440ea02)) [(0x4197328a18607562a549488a594504a387638916b653721071320, (packedPaletteRows 17 0x9a004c0135082a500d12028845430261213030980a4b20098416c0896025aa00d4416a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7b523a868059643702b2475643807b56a986765112541041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x439285a67a58a194713798a284970598b2ab59370610243123540, (packedPaletteRows 16 0x4c405e008e900f40469405c80ae204d0c06848342122084301476405b022d5010a02)) [(0x37259b864538594862a91b1894b90637158a7b520610342123540, (packedPaletteRows 14 0xf01094207a045480ae209510268603424220845030981223202d808ea02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x073a964658859634875581a462951a4019546a7210213423680, exclude, color 0x03b61894476b4a635788916a7284a960a49739a210213732410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6340974a3578121a7525ba96b9a3720b645974567820131614230, (packedPaletteRows 16 0x6c402e041b01074202a024cc02a5017108988144302a109104888224410959008c08)) [(0x5b4093439572718295668b41a6318108a65b94567a10232624530, (packedPaletteRows 12 0xbe005d202a81034049980448822241310898815412118108c04))] [exclude, exclude, color 0x658a3917832a596b0b897b82193096b82a45679120315b23610, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2506048763b984329a578443756178b9563b97328a11602927140, (packedPaletteRows 16 0x2c085e0096900b4204a0434c02a2201104a8480c21260917042a81854052d8100c04)) [(0x5049704a73862428a8a3544365718596a37b65833b11202725140, (packedPaletteRows 10 0x2a900140499404c809e240f10218425c10a59012c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x654b293a980338b969a8b54375675804a16176450b11242a72130, (packedPaletteRows 15 0x37000b200b4803a105cc02e40510c088243c1122084703078123c05118406c08)) [(0x20563b99b508a79867903543657187a693bb67838a112a2372150, (packedPaletteRows 13 0x59004c045508128101404b9012442161809048b8210c09118408c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x137b0a92873b48b532085764ab8958630a48a67456251a1041320 (packedPaletteRows 17 0x38804a103502268089220b9014c411e180d0487822140c26049301476405b0811810ec04) [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, color 0x28047686aa365b79a41b538460a78b45347655a110232432610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1762a072398087398a587942b56499356704a9835642151014320 (packedPaletteRows 14 0x70803820bc041d081e810d30069401c88124055110a88454412e0911014) [exclude, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x13227a9650a93258a8036b65390928a54a95265846141041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a78671b3869242b6581697445634701ba85ab488513202421360 (packedPaletteRows 10 0x27081548079103c80a6181709098244c11160847024) [reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, color 0x4a9285936b01567a706ab59837a04659ba43765124521013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x09742a5a583176ba86b09782ab539b6405a43b985613521014320 (packedPaletteRows 11 0x460226810f30079403c808a2409102a8600c109a0607024) [reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, reject 0, exclude, exclude, reject 0, exclude, color 0x049968a3175a7284069724b6387a9065b367865213a21014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x36a517883b852947390a76427560436a7587a6b35612541041320 (packedPaletteRows 11 0x5e100a440311008820c40ae1813090b82404110a0613014) [exclude, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x48803525637794639579a6142769102519687645a410234182530,
    color 0x87723a4235a9181938645067a4685a74658689575602131014230,
    color 0x5336625297894a458737095a645071a36948a973a810212412350,
    color 0x564a82598737161726a9a529a7534865097a37486503121014320,
    color 0x690524742838a55635869797a563018794aa38977610212412350,
    color 0x977340a28a46526980a657a927586597034346576513121014320,
    color 0x576073865a949512486a7324813024538693a4954810217327510,
    color 0x98a5742561932178a045868742a603498577a4855636121014320,
    color 0x870393a47492142a870285519a7a8145076964786525313013420,
    color 0xa48073978176715320594698465639450874a6585623121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_1344 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 1344]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 1344] treecertify1042_1344 (by decide +kernel)

private def treecertify1042_2068 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xa1b683457238a048697a46b975723b54625788ba5610231012430, (packedPaletteRows 18 0x2704158081a103d020a5013220690104500e241709048425c0c26048ad0096403b08258112a80)) [(0x287a8905345a66179b439a04871946a36870571b5631252012340, (packedPaletteRows 23 0x56800b2005880bc104d402288114208a0424a02e440f20298884c412620490c038425c0c2e0494c8076045aa0114414920)), (0x0a7984596342a8107b1378178a294a57839a562b5632541012340, (packedPaletteRows 16 0xae005e082e840728099104c8092240510888245c0c2e0496c8076042ac0295014908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4a728b346792367b3ab1510678512a3a566a85601254b012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x215739386b0879917a58b76693ab748a6ba9656440232012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x164420a8b2536794889ba33576b799a2467a89655630218012430, (packedPaletteRows 16 0x1e000e0807004d408491024808228130847821440c159008c2075802aa01d404e902)) [(0x315940a6248367a8b874a3b72527562ba41a27465610838012430, (packedPaletteRows 17 0x13a0099804ca026441320208a03c301e089703068124b40159012c20b5105a80a52412902)), (0xa4194098bb732857415683356729667289478a465630215012430, (packedPaletteRows 18 0x2b8015900ac4056082e901328099103c808228170c0b8485c21060496c20b58012a0252412902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x70863a6941575378b67283b9a9a52b0649456a0125201421630, color 0x3179843642a7058b654baa79178bb8a78915756210235012430, color 0x0962384634a583a651873a0b6561b8024b897b71292140243a0, color 0x317a42912943637a78a641946595a7015a73985016252062340, color 0x89449635a356570828a3715ba87249a62a89465110623023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x314b945319b60878764a6b8172a95a7854b28a695610523023410, (packedPaletteRows 16 0xbd001e00a6900340889105c8082280910298484c212a0884c0855803a8821404a920)) [(0x312a50a437b9896946b7b96a273154ab3726945a5610726023410, (packedPaletteRows 19 0x1e00a288034207940045012109104848224410a60490d008610430221600aa2085014248212110902)), (0xb82396a4ba5406714958958a73a154b398225a945610326023410, (packedPaletteRows 19 0x47002f040f808bc010d081e8107280191004501a240d1106881542106060ec2026043a881d4050920))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x98135234b9a0275a6982a5b45667548376b95ab130412064310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3148a998a0676ba987b61892152b3784a2b6456410326023410, color 0x2587403a64309894a5179863986a5a68a817556113242023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4683bb4783ba0528479356a37b971531796b42475610568021430, (packedPaletteRows 14 0x1a810520208a054442e211109018424c122a0604c4086105302295004a20)) [(0x2386ab948b190546a74a83a756935a81684b54595610232021430, (packedPaletteRows 20 0x2c2016082701175003a403d082e600d28079103480822817120b8885c4222120f02476403b101d810ea80)), (0x2157a63493ab0b4863482bba16a875286745a46a5610231021430, (packedPaletteRows 16 0x7d004e2026900f28079103c8082280d10898604c2422108ac8096202b081d8112a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3927a1b941ab65075b362ba57a5634675289584270131061230, color 0x01a32875a65736a459384931b74b680b8646568217201421530, exclude, exclude, exclude, exclude, color 0x319285b728160b848567357b99b327791b465a7016235062130, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x21867b4385b90b96334657a918458738659938575610242021340, (packedPaletteRows 20 0x2c201608270043404b9803480822817120a8885c412e20550907842540c299012c40a6103aa0294414a02)) [(0x415736b48a36084a53b8a9a8452a6b23196921535610625021340, (packedPaletteRows 15 0x3e8013041380279803ca01e440f20208a044212e088ec8076203b08255016a20))] [exclude, exclude, exclude, exclude, exclude, exclude, color 0x03798294b625416074a7b7596a59b7455926b65132136012430, exclude, color 0x381b5068a7b269a8687a357919352a96b546579120231012830, exclude, color 0x16835029a27134b8295834567973159b94b878b570124041320, exclude, exclude, color 0xb984627826745087154568ba3634b57673b5865110232032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x785a80449a213467359879a51507918464729a6212303132450, color 0x03267a8678448963453a4279418209763519a59121603712840, color 0x2973056146aa97678549a824a5817569a593256310742021340, exclude, color 0x2597858b33649173865869146513768969437a0014202142350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0158434b9b3779608485a867b875229745b673945613216023410, (packedPaletteRows 16 0x1a400d02265011202a8881c421a2053090b824540c0a048ac80a6205302295014a02)) [(0x2386404b93b11b97845a83a9a91867264abba8945610623023410, (packedPaletteRows 15 0x16020b00554087a0234a01a4401140a8843c2122060f02476403b0215500aa02)), (0x072843a9a36b1b8094b69718b798a24687968ab4561a323023410, (packedPaletteRows 11 0x3d2006880f420182434108a048ac805620130211500aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0954778384162469275a5766934760583819556113282023140, exclude, exclude, exclude, color 0x3647809ab36987a2b8396271569b85a44a96b56110723023410, exclude, color 0x314278a782690371458a64369a54658a8512a56012953032140, exclude, exclude, exclude, exclude, exclude, exclude, color 0x038b784671290b2a97918a91386489ab9786456413262023410, exclude, exclude, exclude, exclude, exclude, color 0x0a358896b1290428a7519a35686395a49473556418262023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x249a87299b7401551a3814ab84b57b8a3673a7686530521014320, (packedPaletteRows 18 0xb10058202c04250116440f110b8824c30261213084b8222c0919900cc20660432a019440ea02)) [(0x473a8254398219687ab3067562197967a84b568a5601235012430, (packedPaletteRows 15 0x27002b40098804c0154c00a20971021821440c260496c80a6101b0225500ea20)), (0x194273b8a32978448359658a89a25054ba7b54a95602131012430, (packedPaletteRows 18 0x2b1003820bc013d10268095280290134440e210f0c068483c121e084d030a6043aa02d440ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4385a43765b21a2a4a51681765067485976a465103272023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x781602542839b493a49b363ab813a9696845aab85650212012430, (packedPaletteRows 15 0x3f001f200f8807c203e081f01094208a0434a0022817048b8222310058414c08)) [(0x398b842a2ab70945875143a73661ab317946a4675620515012430, (packedPaletteRows 18 0xf800f8209a404d081a8111300b91004502224111108884444122204509028425b20218410c08)), (0x813702942943b467537568457b618b9973681a635650212012340, (packedPaletteRows 15 0x46202f081744008a05440ae1817044a821240c260494d00a6405310298414c08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x135a028427986473b94bb9378917a7b548148ba95630212012430, (packedPaletteRows 13 0x38026a201d022a5001140686034121a088d04298122b2015880ac08)) [(0x13780489729a95a34b576b59281a7a428b1497585630215012430, (packedPaletteRows 16 0x1c011d202e8407408490104501a220d09078424c1226088d030a8125b20298816c08))] [exclude, exclude, exclude, color 0x27107a53990a38b183b7a68b5189a4754789b56431252012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x981737b386a270655b96a17a6389ba59865640a120231921530, color 0x673b407394201297ab345671a9655ba992a865b250134614230, color 0x0724749a51b389b42bab0944a59356078913256131572021340, exclude, color 0x6899307341808a4642576a1b62429a755a489b7120313623410, exclude, exclude, exclude, color 0x1249b726406958a3247589b841876b315368765370125014320, color 0x3b805924275a746895378a6293b146986847556110237012430, exclude, exclude, exclude, exclude, color 0x198a44735754089a639a8a86730786956495a56232161012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12ba075896784ab4276336758591368415bb45965630127021430, (packedPaletteRows 13 0x54082a0224882a4041140b8814c3026121308478215b40298412c08)) [(0x806724753443905a534b5376b158691a6781ab686720213812450, (packedPaletteRows 14 0x2f0115420ba043c881e404510828824c212e09090444821540c260492c40)), (0x76490a848ab83951b7a33576239ba412b79a1b765620216012430, (packedPaletteRows 13 0xf8086a8035202e881320208a01c241210890444812231011840ac08))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2a41718b99083a3874b7a7539b45a87989a5456031252021430, color 0x7324945b884b078a293a725761a6742b63b8a56110563023410, exclude, exclude, exclude, color 0x72a39a30452838475475a9186a87a13959a8765120194041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x738a0564a32a49783246b38715673478165927485610152021430, (packedPaletteRows 12 0x9c0134a022441320208a05c441a121703096405b10258410c08)) [(0x239708876aba493942534658a87251a5986539a76510124041320, (packedPaletteRows 16 0x2c405e102e880740489403c880228170c018425c122e0897042981833202d8412c08)), (0x2a16841785043693567a7938b8975975482498175630521021430, (packedPaletteRows 17 0x5c002c041600aa9015440aa0455011a500920208a05c4206121704898125b202d8816c20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x065a737a6298044238a79869815384657947656131252021430, color 0x57483386a695021a25845769387195a7a2748b7260134014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28985430379667a83387bab978756b494175256140651021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x248a0b3768549376a14b38759a3abba9746a79485610212012430, (packedPaletteRows 12 0x2c80162027080d4809a2034a002280d090b8424c121e0603024)) [(0x179702ba283543689a9837367563b819b56b46575650212012430, (packedPaletteRows 11 0xe08070049440aa103d01264041140486024112a0615024)), (0x27870a359b46b4573136a4365769a4ab795a5b865610212012430, (packedPaletteRows 11 0x46800b20058809a405d1022501122008a04c242e0903024))] [exclude, exclude, color 0x847a039424769b7a613baa2593569a6b4579b56120631012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56381679ab56078b39a87a9bb2a392b47a6437568a10215025610, (packedPaletteRows 9 0x980239102480822803108282224109e0605024)) [(0x5b74925023a90a387354ab57874a5173846483796910212812350, (packedPaletteRows 10 0x26a0174800a205d022e809312098884c42262095030)), (0xa4692b7ab293083458433569156977584969486b5610212012430, (packedPaletteRows 11 0x56202b0815808ac015d202e5001140b8483c2122060f024))] [exclude, exclude, exclude, exclude, color 0x2ba39630642970a37b8528a5648ab7933817409110962712360, exclude, exclude, color 0x3694091aab6784a18758621ab68467ab4b87956120323023410, color 0x0ab293473815876998a856b37b82240ba745b65161236021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b477598384b0a9946a36ba1132658a264ba91475610839012430, (packedPaletteRows 14 0xb40058802c013d400e901740808a03c481e220f10878824411260611024)) [(0x2697308483951b7a53690a67b8175756b9449a565641232012430, (packedPaletteRows 14 0xb2005880ac105e022a840d4087a0244a00e21110c088484421060855024))] [exclude, exclude, exclude, exclude, color 0x4a39029727bab971584983a57384a579b845a56130152012430, exclude, exclude, exclude, color 0x04785a9695a204a274b97863716a86479546756131252021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x859b17363505984b94754a76742b627463862497a610821021350, (packedPaletteRows 10 0x234011808ba102d020e500114018880c40ae0605024)) [(0x4068ba7435a6594732a513762796b58063495b128b12401321570, (packedPaletteRows 13 0x98089c015d402a880f22069015c482e2217104a86054122a0895042)), (0x572410a736b7684482b3697aa9b6508453686a529a12401321870, (packedPaletteRows 15 0x2e802f080b8207a103d02028091202b8a00c440620570c0384854122e0897042))] [exclude, exclude, exclude, exclude, exclude, color 0x409760a25a1974263845167796535869356928a123404135270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x189704341b20498a52676179b86577965b4492a65632531021430, (packedPaletteRows 15 0x56082f01038028a105d021e8093280a91004442e2101104684814122a0615024)) [(0x423809a386b6987873a29715527647539a6197a36510621041320, (packedPaletteRows 16 0x4d0056202f08098204c0115202e880114058845c302a120b048b8225c10a20611024))] [exclude, exclude, exclude, exclude, exclude, color 0x374aab6450264384b3793725738a56ba2b15765110a82021430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x05872482591307369a518291687986453649565142763032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x4315908267293a379476838a699687545862a7486510512012430,
    color 0x3427a04825836a71946a97a229638896a54914566510731012430,
    color 0x02884523993a594674761aa02836175794805a686511532012430,
    shareMany (0x2187b4753643894ab837163075a5693a85b9a5b15601262012430, (packedPaletteRows 8 0xbd0016400b100340849803c80922409102)) [(0x3129850944732457686473a28529ab88a597a5816501636012430, (packedPaletteRows 14 0x2f8017a00bc405e080f0117802ba400d08068113280b9104c80962115090))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x12a83094a7839476a47863a25959761849a924585630612012430,
    color 0x74836016a974a253883274283a5a3979546945766510192021430,
    color 0x438570273964a146873a69541a54789a73596a856520192012340,
    shareMany (0x249a158b94357609ba463168831a5b23845763486510526023410, (packedPaletteRows 7 0x56800b04058082c0145021e404f102)) [(0x2498a38197b4670945b65a81b1275785942ab3486510626023410, (packedPaletteRows 7 0x1e400b004750089101c440e2107104))] [exclude, exclude, exclude, exclude, color 0x87065b6961715023b954843978348569594a70a127232834610, exclude, exclude, color 0x0381917a9245546a89051267b88974027b86965413275023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x796483563981204a582374a0655a1980a84964566511232021430,
    color 0x2a49831687514087a397547a981a395946a56a896501232021430,
    color 0x243760759183a8296579a486a246505a7383a9876519142021340,
    color 0x4917835a296305a788736275a27646895343a5895610421041320,
    color 0x0315897a47932a568246805a96a37784a05a47896513212023410,
    color 0x682a18632a9594334582456775a161398a6936a85700124041320,
    color 0x247804527984a39866517396248a67413a5781955630a19012340,
    color 0x1469082a9274a3875416236787359594a687a6946530512012430,
    color 0x452a017634a739535698657a789a6283617967488910124024350,
    color 0x12a8747469035a89236845a7a682987951a59a676530124014320,
    color 0x43820879374a1a53691a347526a56276598697a85620141012340,
    color 0x267301a537298409aa8543685954694783649a255a10712862310,
    color 0x76a30189593684a572476a899a532276a95357464810218023710,
    color 0x4a980287239a794814366a57157367148a9a94585630212012430,
    color 0x6504910635a8974326744a75874352756385a9867910321821640,
    color 0x3925486a3170a6882497a0769783207945a487595611236021430,
    color 0x76932507529a0836734a58a349478a96198476458910212412630,
    color 0x2597089159364386782735678964530a196a68327014102421350,
    color 0x8aa9682752780759645324a7769a33109869435a4315612012870,
    color 0x1375429a382687594a1620758a739658a47a74515601632012430,
    color 0x79580a69362357485274387997831601583a63594012404126570,
    color 0x3a84231985065932846a98a552764495673a39186570621041320,
    color 0x7309a537541864a81493a8966a92748629794a755620131012430,
    color 0x670498298a1a467481938a67926587a2496a14755630231012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2068 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2068]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2068] treecertify1042_2068 (by decide +kernel)

private def treecertify1042_2084 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x71965a2382357340898365049b48795065478847b461212012630, (packedPaletteRows 22 0x2b200f810aa800d022a600d280991054502a2415110a88454412a204704858185b40299014c08b58052a02d2106890)) [(0x074659823b392a57681b419056478a93657082965612341013240, (packedPaletteRows 19 0x5e202e90154407a104488262413104a8605c242e1095044b68023202d8110b00a5405a44292114890))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x415907a426975468785993842a832787530ab60321616213540, exclude, exclude, exclude, color 0xa7480b327263985a6a1889a4b25b6778b03b95611326a012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04312986a378485466a9329058a2bb95206756295614138012430, (packedPaletteRows 15 0x5d0106440f20298843c40ae109704478215c051d9014b0075402a80a1204e890)) [(0x498b689a465123507ab522069414b0654875ba147a21313036520, (packedPaletteRows 16 0x9a204d0826811340489805ca022241111088844440aa060ed0086403ac019404e902)), (0xb34130a7245679a6b2b838742669ba89370796835621154014320, (packedPaletteRows 15 0x5e80032011810bc0115080228130c0884854212a028ac80a5804a80a92210902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b21308429a5935b67890674585247085876a75371126014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x69b40757b2341645aba54121a6075486781a58a221303637b20, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8973aa904589125362a566797438a06547845819b031202128530, (packedPaletteRows 17 0x134089a021c882a2215104a8810c30060909042b6805b10118116b0065015a50252116902)) [(0x91047a6b1b868523123587463a6790754686289a5b31502927130, (packedPaletteRows 18 0x134011840aa8054c02e5009220490154482a2201104b8605c212209050300680231011810ea02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, color 0x679180387936462a2ab9564a72410ab74a2b88b321109417360, exclude, exclude, exclude, exclude, exclude, color 0x530474538ba6287327b69ba6450687a4786aba9113202124350, exclude, exclude, color 0x085176b593b89ab29769a7463137850b538a7a9221132015860, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46a75806b9495426542766b8a10b95a18193b79132503213460, color 0x571860a4b466587853076a468145ba0883b2a39221132014560, color 0x95ab0198527654b8938a558b693076897a6b360132201321750, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b238758649715063a2a7459297a89438708a4965631125014320, (packedPaletteRows 20 0xbe005d402e90174406a105d022e808720278903c40aa12030489822340c2a0296b00450122442d210a902)) [(0x094133852476a80b276697858764123a970758965621145013240, (packedPaletteRows 19 0x4d10268413408b9105c480e2207108388154122a0857030680a5b40298116b0035015a442d2116902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, color 0x07348512a4b2893968670549b63456088924bb5162137071230, exclude, exclude, color 0x3849a025a3227869130765458a4956087589a46112137075230, exclude, exclude, exclude, color 0x3846a925a3b7794b0764595638250648462a55b121137076230, exclude, exclude, color 0x0979120533844286a896775a8285a974547366a213101475320, color 0x074383468b59a9758905667b41926b033597656221145013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x516b930a7a95243869576a79346374a0854764658b12201421530, (packedPaletteRows 11 0xd200e6017280b9105c808e2405048a8185405299010a80)) [(0xb105707985932a36475ab39ab694637685a94465a612201421530, (packedPaletteRows 16 0xbe005e802310178403c085e020690112800882443022120d08428241c0c0d8806a80)), (0x06837705b4182934a579b1a653a359b8ba9744659b12201421730, (packedPaletteRows 16 0x6e0035201a880d4206a0435010e600728088825c240a0911044880a431015810ea80))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x473200a73598809a5263976186981586572a5a6121434147230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x723a846536891b40769489035757805746884b95b521123013620, (packedPaletteRows 15 0x3e8027020f8022a4015082a601528069105480922203048980a532029880ca80)) [(0x3841706928ba95a86726bb0745a7165a70849b575621124014320, (packedPaletteRows 18 0xf8007a003c401e102f02078029a20450822810910298604c1226088d014b6405310215016a02)), (0x32a19548b89aab3659b630674568175960845ba88721124014320, (packedPaletteRows 16 0x3d001e200302078022a4015081a810f404598004442e120f084a8243c1126060aa02))] [exclude, exclude, exclude, exclude, reject 0, exclude, color 0x364a82079582a2547a5856b1445609468ab46801123031a3250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7493aab6837b1639295782636ba380654785297bb80115201a730, (packedPaletteRows 17 0x9c005c0125402290094404a102502225015104a8810c1202088503096404b02295008a02)) [(0x814462a3b23537548689b96573b9a075468ab8795901212012430, (packedPaletteRows 16 0x8c0456009a8403408b940248812404d120b8604c242e1081044980a2b1015500ca02)), (0x873a4b163987120452a89415974380574686a5895601232927a30, (packedPaletteRows 16 0xba8054c02a5017140b8905c422e209710218240c10920616c80b6205b022d5008a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3a85689a8231b9379b6a458793b5546726b7850021102712630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7b96b387a3281458a4b504624a369065487265a79521132016830, (packedPaletteRows 19 0x3f001f1009808ba405d102e8117404a9401c480220950c0a848542106090104458184b20215016a02)) [(0x436638177b85246b7a3a5b38589a30564879a8571701212025630, (packedPaletteRows 14 0x1340098104c042600ae840d22069014c40aa1213042080a5b20258112a80))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2478032569571034a796838625b5a76a694b09a75641192012430, (packedPaletteRows 12 0xbc0425082e8111280b8841c24060907030a80a5b402d9014c08)) [(0x026a15484216b739a3876982ba54a717908536b88931742032640, (packedPaletteRows 16 0xc2006042e880b40819800c4406205309078425c122e088d04298182b40198814c08)), (0x0957b2a8483283459a7b93705819b3a284a0967b5641215012430, (packedPaletteRows 12 0xbc800d021e5015220b8885c411a205104868211c0c29a016c08))] [exclude, exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x043a89b14758205ab797ab27b94528596036765121543023140, exclude, exclude, exclude, exclude, color 0x76025b73654548914648375813420768b1986a9132205123640, color 0x4391608678a845a24372a458574106537857a90231102516340, exclude, exclude, exclude, color 0x057243982433a9b64b57690719b7a15908a8556113242012340, exclude, exclude, exclude, exclude, color 0x07659a39716284ba879831424b697806a25a789421603123740, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036b85491aa720b254b4863754716782640937a86921153073250, (packedPaletteRows 12 0xac201d4022601720288904442061809090a8245411260856c08)) [(0x017a4508689631a5a67386b924695b92587839a77921203532160, (packedPaletteRows 15 0x25400690174044980245012240911048822440a6181704438185b402d8808c08)), (0x0561953a49a72082a78386b98471b682a97738b4b921153073250, (packedPaletteRows 15 0x56100302094805a102d0226601310898811c2412109504868225410998808c08))] [exclude, exclude, exclude, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x34802398210756b664795a79b89587b079b4256251134014230, exclude, exclude, exclude, exclude, color 0x58b90171762a296b6749a7468ba0548b831a509321203537160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x520b463291735188359943b7678a9075468a97241b81102472530, (packedPaletteRows 13 0xb8806c042e008e5017220a9012448122101104a8214c05299014c40)) [(0x42780b389b10a757859b2a7395368a586906975b5631162012430, (packedPaletteRows 15 0x2700131009840bc0826008aa00548089011c302a1083048b8185c0529880ec08)), (0x264b8b3a5818702932740675a78360a26987b6a55651134014230, (packedPaletteRows 15 0x17000f10058026a105ca026440f2028890244422204909018244c0c119012c08))] [exclude, exclude, exclude, reject 0, exclude, exclude, color 0x369a2a72497b96832b408ba1b83a27a99ab6256041136014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x739a062878794a8756432146930584678b96490251102415830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7a9b2476b65810437697a8509b4890854675349b3921123018620, (packedPaletteRows 11 0x46041f0055480aa2035082a808b20228905c2106090b042)) [(0x482305ab397ab839579649076b637a68b02179245621515012430, (packedPaletteRows 14 0x134009880bc2045202e881142029403c881a2107090682454112e0853014))] [reject 0, color 0x26478042389501574763956a9b7b6290958b656134231012430, exclude, exclude, exclude, exclude, exclude, color 0x072b398463874045178317ba5b5b6480947b665112253023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x84b41a896395301573620374963b4065478a98457b21162028530, (packedPaletteRows 11 0x462023010b42019805ca02e441520218844c122a0845030)) [(0xa7820b83379442825966092bb32579b7508157465614351013420, (packedPaletteRows 14 0x234015900ac4056042b01158027a10448822404d09038425c1226088d014)), (0x8134604b56792187b5aa57b397534065478b96854a31202826130, (packedPaletteRows 13 0x11808bc010d2026810140439403c881a220d108a8484c122e0855014))] [reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x81932a58295bb369043686b84956048749a65a6301212412530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x093825746776a04b4a357a36a318b83ba20142634921816018270, (packedPaletteRows 13 0x158089a804d102684134089a025c880a240b09088423c1216060b014)) [(0x0698b53a7b564088962a796b34b792784a0137424921515017260, (packedPaletteRows 14 0x2f20158106a8045081a811328099015c502e2097102586054240e0911030)), (0x07b735985a16308ab1668ab9842799817a0239b74912525025160, (packedPaletteRows 10 0x2f400f42039801c480e220710838823424261083042))] [reject 0, exclude, exclude, color 0x07266531a7749856b8384979487b0a4b834ba49112203523170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x39b723796516b92a36b457328b5430764586495a5201102417630, (packedPaletteRows 12 0x8c044d08228113404b94054882e405512088841440860909030)) [(0x61a3947895854034378b032934b79085467298b75721512012830, (packedPaletteRows 15 0x36801b100d8106c0436009e9003408998054a02a441520298825c24120617014)), (0x635a97835612407269a4051b7b136076458a58b9b781232028930, (packedPaletteRows 9 0x98106c011d0816440314048884c41060849030))] [reject 0, exclude, exclude, exclude, exclude, color 0x50684763424689981aa39b489457705637961b0112203523140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    color 0x95683072478a54a9628a90861273534a905a49586521316013420,
    color 0x3a05a18348613240925764795a948a30654789877561212928630,
    color 0x153a620743725489a41989a345784659a67892576502613013240,
    color 0x3755a940668239375298aa28947830654874672a8011102416530,
    color 0x74021942859639872a34656a48687146057839560a12103531240,
    color 0x97317a8965890452632450468a4315604786257a4621132019730,
    color 0x842340915a566742a789078473869a93705578a265113a2023140,
    color 0x364808a4563992071256345079a78540764589567a11232128630,
    color 0x325a8184123557a28472a607458a6344798947567906131061230,
    color 0x90168a735687823492695756a445649017837185a013202421360,
    color 0x2109549376a8a841335a8357473a90674588a6575961202726130,
    color 0x3597408948a52567146862359a35860394aa78490112101263450,
    color 0x6974953a7381a25a6782046538496056478528748411132029730,
    color 0x740538a1635a5420193472967a1a896065478249a681132728530,
    color 0xa96502366728108545483756594a7478960387927421193013250,
    color 0x8343207a76098539a536a9877518aa94570128645641512012430,
    color 0x27438a395a80934a379075869517a68075a1a9675641212012430,
    color 0x09782345642a17a0347988297a9a865a890a56785631142012340,
    color 0x03842845372a1960548979a6855387594a0627a456a1132012430,
    color 0x48a95063637487a25542578636591048961718a49a12307213450,
    color 0x4965a8317358051387207425164795704868a4979221132064830,
    color 0x89a43268691047263792507473a49075468476a89a51132015630,
    color 0x39748a5a39824312a84a697397856076458651794011202627130,
    color 0x0978a61327368362a48955471a3a745650478a949012201481630,
    color 0x286a3495a369094a1518740159a85750468954688712323023610,
    color 0x832197a479484860515635a73a769a9861265a275604135012430,
    color 0x2312749a3a495679a724706585631675298a96825601134014230,
    color 0x06452098a9587a435749a52679816643897a4672871210a261450,
    color 0x43a4963952152062a78904856a73906278a829575671135014230,
    color 0x7203a7293a1a94536598026798567648705a79565641132012430,
    color 0x79024a28731056a48538a967a41786a8570971535631242012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2084 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2084]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2084] treecertify1042_2084 (by decide +kernel)

private def treecertify1042_2096 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a174283ab759490364859b832798198427a08b75653215012430, (packedPaletteRows 16 0xae005e202a90154406a1055020a600d220689024302e108302416045b01296008a80)) [(0x03598842b2974a973716a1066789243658097b765612451014320, (packedPaletteRows 20 0x3a8055100e840528099014450222411110888154301a091504456402b02298096b00a54022420d2094884)), (0x72ba443568932982b613a106b59860869435739b5612451014320, (packedPaletteRows 16 0x7e003e801f200f8807c0406010a8111280a9012442221201044a6405302298094884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0745a987361805b5a66892a9b63b64a7909b556231a21014320, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3149b4938875aa754695b07675a2926a945b84615601231012430, (packedPaletteRows 14 0xf10078088a403488264041110886044240a1095042a60412a0092112902)) [(0x21bba3568a3729845436a0767859b6a2485849b15601231012430, (packedPaletteRows 15 0x1602268809420b9402488022207108986054241e090ec8055802280a5210a902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24a509378486797965b821876591a5866482a56301532012430, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x83027a7371a64b939684b686b987a80b7445606123201421a30, color 0x129848a275833564647907a9213a7982a795856403616012430, exclude, exclude, color 0x321b58595b83876946a0649672693a57962b57a102318023b10, color 0x1238474578abb29536084ab72546a37b657ba56302161014320, exclude, exclude, exclude, color 0x40539b37ab298586535647145aa301b79a67b60162102721350, color 0x7b2382453467973b638b0654957aa257a519656101246012340, color 0x47680693a9b4ba7336789a85468317ab739b251102412024360, exclude, exclude, exclude, color 0x866a58293518a775b956492b75392867a79b640041201712350, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x075634827b469a1072ab98a29b33945a67017a6b5621351013420, (packedPaletteRows 19 0x5e201e81093002910245012240910288481c21220290d0056404b01216006a80a5014241212054884)) [(0x0b597384263281a9478452a989b491057a8a41785621353013420, (packedPaletteRows 15 0x5f002b004d480ba203d082e808d28099104c809a180d09068423aa02d4056884)), (0x075b3486a27866174824ba2b9b3394058671485a5621351013420, (packedPaletteRows 16 0xbd003d081e8105280b9014c422a120708468215405299012c04a5801aa0252092884))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x04724b3273859a929814a878ba5104ab19a5456712353013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa30b9b2763a5283479a69465561970b418347970125624153a0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x156984837a9374a9832964653786952a5632870024101216340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a7961b086b52956a89a34795489b065748b57a87012102421630, (packedPaletteRows 18 0xf8007a003c201e020a8815408aa020cc0264049110188424240a084ec0885803280912114902)) [(0x4a65718039b8b325438697468b9a605674825b796012102421530, (packedPaletteRows 21 0x15c004c042600aa90154403a10550106600b28059105c5006210f09088245c110d8812c08a5014250292110902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3298144b379a25b3a86395a863075648a579886027101571230, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xa38260497455a696858166952840a7155748370123203132460, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x408155a387532649167b69839173620b587a72986012404723510, (packedPaletteRows 16 0x99105480962417110588114122a0853024380a5340258114b0055015242292092902)) [(0x80715ab37b5326451a968a739183620958b9a2674012404823510, (packedPaletteRows 20 0x8c0155402e901728099015450162415108a88234240a0913042380a5b4025810ec0455802a80ad2116902)), (0x042b578362a41606b399ab8792539746850a49b75631521014320, (packedPaletteRows 13 0x17a00ac010d1012810f300a9013c481e221309018214340156010902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x16935043272679a5b7564964b50ba5374a75b87232101a14360, exclude, color 0x80934753145a8452a62b6b17a36507486782540123102681530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x754a9013538264691518aa32678a45733927886012409723510, exclude, color 0x36ba09a1a89925645768493660483a592586448112302523a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81a3709442b9a037867829b72b4a6746839b0ba15631821014320, (packedPaletteRows 14 0x23010540839105c809a24150c0484854112e0844c8056202b0215808aa80)) [(0x05247789193838607ab6296526ab4b34a65808b96514721041320, (packedPaletteRows 19 0x5e0116a0034805a102d022a440920238a03c481e210f10418485c212e0887042980a1320298114a80)), (0x03278a85b4a98564349a619869b3a274059869675613521021430, (packedPaletteRows 17 0x178800c203cc01e5009220a88854412e1803090b8424412220845024a64013021d8088a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x542785418a563892398ba6b9a6276a415846570012303134520, exclude, exclude, color 0x284737589b3305629a09675928a03b79589b756141521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1b253a36391807a568572985269b4487b6a78a136504621041320, (packedPaletteRows 15 0x5f002e90174204a022c80aa2413110a8843c408e109301426403b10255014a02)) [(0x3178449b2835a04796b730877985b95468bb59615621231012430, (packedPaletteRows 22 0x2b0807808bc0155101a840528069104480aa280912008882440aa1815048a8225410a60481014a6405302295008a02)), (0x2a7b548338b90439781a79a57156a19a8b7697b55603212012430, (packedPaletteRows 13 0x15c00bd00162012a0093008910348092240910268215b20118810a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x9488721923503659a738a5627439a7587143865104521041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x428877363941037a6a654908ba510b5783656a826512142021340, (packedPaletteRows 12 0x394044881e240f11078815c122a049301496405b0125500ea02)) [(0x02bba8571735397ab693459a465a403967b739b49612102421350, (packedPaletteRows 18 0x22a005440aa0244c006500d22088a0344822221110488810c212a0490c8086204301155010a02)), (0x495133088b6526a537896574a4b0839174667b48b012102721350, (packedPaletteRows 15 0x4f001340098409a40151026810d20238901c40a21205042b6405310295006a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x05314483379597547486978a288601358629365212167021340, exclude, exclude, exclude, color 0x374a5b37a6b92091860878b560a957b3279a856112562023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xba350b42478a74956557995b790a32484172880132301213450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x142b38b6391a738a9825172689407a369b8984ab6504621041320, (packedPaletteRows 15 0x5e8007004f4404a025ca026404b11058483c121e084101426403b01255006a02)) [(0x170374a293b629a63878b4a429bb96083a758b370652101514320, (packedPaletteRows 18 0x2b01178044a803d201e81093009940344822220910448811430261217024b64023021d5014a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x9136a80b27539b7659564b287a042987ab93706351201712350, exclude, color 0x90a8127b783629b37849b3b9186507487896ba0132102641730, exclude, exclude, exclude, exclude, color 0x2679347361b5877b48a69456019b84374859b89105212052360, exclude, exclude, exclude, color 0xb40a98656932347583b3564709178536639a878114202529140, exclude, exclude, exclude, exclude, color 0x6ab5382234892a64056895ab4106985758ab4ab102313913420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0437a72bb478198456a4380935b972895a0b798a5621531012430, (packedPaletteRows 18 0x2b20178801a203508128095300691034482a2215108b8605c240a1083042681214050d9016c08)) [(0x2946783ba96447a03b19506531ba51059b64a8495653212012430, (packedPaletteRows 16 0x2c8016201ea013408798054a01a440f12078883c421e208f102882143401d8816c08)), (0x418827393962709549a460a8a358662405a89b415651231012430, (packedPaletteRows 14 0x2b010f44028845c409e180f04878223c109a028ed00b64043102d8116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x604597a38595372876946a72387098425a4568a123101624530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x688504936a52349a4b367b46a90791583428b49112502321860, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1208396b4554376a7389476b95a07823945739abb526101412360, (packedPaletteRows 12 0x1c2055080a81152207901044126120b042a81203402d8110c04)) [(0x0178658b3a26904a47279893245486a7b50b497159215a1018620, (packedPaletteRows 12 0xbc011d201a6011202689034408e1807090384224051d8806c08)), (0x6059b714162843783b95644a9513980564774589a031202725310, (packedPaletteRows 14 0x2f20058406c043600aea011220b8a05c442e2117104b8815b10298116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, color 0x5408079a25926737146547182a438697a673498132105615320, color 0x408b307a7624582341a846548196b3a76a8b75713b202126340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x84a76383674518b55076b52a20194876416a3b9023213712450, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x614a30275883a469376574b97a5409237867ab810b51201612350, (packedPaletteRows 14 0xb10118406c043600a2881740829404c8826241710838814412120488c08)) [(0x603319912548523b69886424756a7846039756395902171471320, (packedPaletteRows 16 0xac025d082a8097220b8905441221215084a8222410aa0495014a6405310298116c04)), (0x674b0525689a387a81756417a4680923147387a24b32105215360, (packedPaletteRows 14 0x2708038080a805ca02a441720298a04c30260913042a8124405118800c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x17385b9a720b3838595a5287489735ab97ba456024191041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x29b53768a83780a4b714b05261ba31057a949a255643712012430, (packedPaletteRows 13 0x17a00ac404d402690114409a104d020e6017202a8483412220891042)) [(0x36750736487a10a49a9489262985789567ab42a85621531012430, (packedPaletteRows 14 0xf1007808bc01252006880d4206a043c80822201104b8812421060851014)), (0x29b537864879a0593718405a813b61057a8697a85643212012430, (packedPaletteRows 13 0x17a002c8016202b08154409a104d020e6009280b9105c80921815048))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8769403b97820a425ba7938b2a814b7a980a38675612913013420, (packedPaletteRows 8 0x498034a01a4415202489024408e1203024)) [(0x0849357aa4256a19bb4762067b51b6490a797b245631532012430, (packedPaletteRows 9 0x115008a404510228411404389054241a090d042))] [reject 0, reject 0, exclude, color 0x1735803498a249a3b597257ab77195ab4972556023818012430, exclude, color 0x46570149874a528978b3b568b6056748298749b132132021430, exclude, color 0x048b6a97789958a7657b53162830674995a4b56121625023410, exclude, color 0x0a2750663b8b641a86b77859b581725b541a719421303523460, color 0x583a908436121739617a97a570348695a745806148202924310, color 0x26a748235a87945689437968402791681869a56031535012430, exclude, color 0x1867374a81553436a871645626ab37509a3685b024521021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0847736a9a52103a362b84284b635a46780693585621751014320, (packedPaletteRows 11 0x268022901328049013c481e21130c098484c21060857014)) [(0x469aa38727b81037532894b8456093457a6354685621751014320, (packedPaletteRows 16 0xbc0406012aa00d4806a1014a0264413202a8a054442a211510228485c12060841014)), (0xa283475695b2b2776b81063b798048a3657687b45612351013420, (packedPaletteRows 16 0xad004e202b0101804ac012540269005408498044a012240710898604c24261081044))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a43549975227a498610673a29a83057897a656612351013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6a1408673629b5445815a7957b17b045869ba5968012402327610, (packedPaletteRows 10 0x1f0085440aa104d022a809720238601c240e1085042)) [(0x4739a76584108372b6890bb892505493678637495621521014320, (packedPaletteRows 17 0x159004c04554006880f408a98044a00e4415140a89054442a2115104a8814c242e0903042))] [reject 0, reject 0, exclude, color 0x8210694534431579a8407965a728761557938a5013623726140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x794805256b108373769b8469475a43b96578b7495621521014320, (packedPaletteRows 12 0xac020d102a808722008883442022095084a8220c10aa0495014)) [(0x814703346ba09b76b87945297867b468390b36915621821014320, (packedPaletteRows 11 0x46100e9015440490154502a1813090a82454112a084f014)), (0x814b083769a39b86ba79a52a8967956a08bb46315621721014320, (packedPaletteRows 9 0x118023a40551012600728008881c211e0895042))] [reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x063267159498038749978a73822895476058656143251021430, exclude, exclude, exclude, color 0x098a462831769a75709492a834a87065a867356231421014320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3b7845842946536b934b729b2937a8561586706701201512340, color 0x8b4a52b63108378660897a850379a65b4a6b956321521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    color 0x290740863a148a3764751695378a986a574915645913202128430,
    color 0x4923780a62874a45965a709573128983a47a51475611325013420,
    color 0x853762095a429a4689a4703527a49186057371496511623013420,
    color 0x538032a7424549018857390376a8306574864895a711262162530,
    color 0x72a463019897836a5985275276409456738a13896514521041320,
    color 0x03247a3618954a797a5803261955948a0277a9466511523023410,
    color 0x03857394895a762a44786a712a189914078a54256512636021430,
    color 0x2196873935a173618a7345649458aa8649746a598001202425310,
    color 0x0a953287275a3146867897a1465483067a9864399a15202142350,
    color 0x372569488459108379a36a2a976483a6579a74596501621014320,
    color 0x420a9675835765984467419a6373780615a518a20812302123540,
    color 0x2063498663585a7a3545749a756809a137678a394711202128350,
    color 0x79854051a617127382367564846a903a85647a946931202425310,
    color 0x8945a03223a70a6791876861258197465a0376945642513013420,
    color 0x23067a98574381686a465497a65a81039575973a0411202527360,
    color 0x0159a6783a639854a395749485732709486a68418721201412350,
    color 0x7328045a49a33096586739876a721276a90a51975611245012340,
    color 0x7894435629a7a0198845a075a261270456a561846531238012430,
    color 0x27790524943a1083757a8648a95834a56973a8695661521014320,
    color 0x0849379895712a323a665474a19534068978a745a611202527310,
    color 0x7984307a36523849a74617468572a065984a13960815201521370,
    color 0x32a8672459108377a3250a497a6073465988a4596591621014320,
    color 0x0859209864a23627876a59a5854194a569187645a712303134620,
    color 0x27a29348358414506836a72a6a178a62748481595601635012430,
    color 0x4359a50774936271825a38956453086a9149a4830817202124350,
    color 0x23786589824a7a6a9473059a12519a43857471395601626013420,
    color 0x0849a748366251426595373a7597690581a9576a8014202127640,
    color 0x42843938971380596a208a2a54660a54739a53695671721014320,
    color 0x432086742aa89768679639957a2095481a7379545612153013420,
    color 0x650947836910837a9357844a725943a5670374695621521014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2096 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2096]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2096] treecertify1042_2096 (by decide +kernel)

private def treecertify1042_2114 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0837934b1b949607a84265678b172982784904856512136021430, (packedPaletteRows 18 0x2b0415420b9403c881e404712038845c3016120b030a812140529a006c20360452c0292214908)) [(0x4795a938734862472736512058b61a9056847841a815632021430, (packedPaletteRows 18 0x2f010f40899804c4826221710898824c409a181704808225b40258416b00a5105a48012206908)), (0x3401b26397948146987a1597b6b78a3065748a7b6415202582130, (packedPaletteRows 15 0x1e800b20078203c08250206404110458485c12160613024068032c021440c908))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x59874201439a5671b5134b9a9b87056847b5980316202672530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8a2593b1ab9305762ab86759678249630587a1794513621081320, (packedPaletteRows 19 0x55202a8815408b9402c88164047120b8605c21260888d0046103b02118088b00451022482d2100904)) [(0x281341ab6a2905769ba73b05756245079386a6a44673921051320, (packedPaletteRows 15 0x47000b04115008a404508228103110188154302e0290b0045104248212112904)), (0xb1847203889676933a2970a662754a95670489315615421041320, (packedPaletteRows 15 0x5f001340179003c105e022f0095404886054212a088702436804308218114a20))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x63997a30bb5aa5625786574a19104879364310471b202621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2476a73894b3ba46816ba0b974a896731a87617b5603212012340, (packedPaletteRows 16 0x2c40450812811328069014c30261097048b822440c0e048ac8056102b0211500aa20)) [(0x42aa9182317b09627265387594635749458a6b495605131041230, (packedPaletteRows 16 0x8c081d200a8095300a9403c882a40571028848440c1e0494c80b6101b02215010a20)), (0x20a3783495b86973137565b9a8a851b784596465b901202124730, (packedPaletteRows 15 0x16081a881328088a0544222204d0c0784234120606030246640530811810ea80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x50368549a732678729a161819a83a8496545687301202125430, color 0x394823a471505869a6589322674a72895aa9765101643023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x3794828437a351987485a63a63795694a746560021201512430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x027b6968583139a76a893857644561304987a7aba914102421360, (packedPaletteRows 14 0xb8017a002a20150816501722079014c4426204b0c058425b20298416c04)) [(0x6a098296b2351458596a3758144563480671b8470a13202142350, (packedPaletteRows 16 0xbc4036042aa015480aa2055022a809328099015c301e120f03076403b081d500ea20)), (0x01a97305a57b5378248a9784954566b98143a81ab912b02421350, (packedPaletteRows 16 0xc0215081a8087300890134410e20550c06842140c1a048d014664033080d500ca20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, color 0x7931630aa568473682b52087a45648b1768465b0121527213a0, color 0x5239a078368165a8495367a425190473a8a7670412102421350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1863746682ab47538b54a7945620a73548a489a023121051360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xab445236128905763ba787a5672b45074386998a8613621051320, (packedPaletteRows 18 0x2b4015808ac020d202e881740449401c8812404114028904c409e1208c8046104b02255016a20)) [(0x78aa4958482303762315b157627a53564789ab735601421014320, (packedPaletteRows 17 0x135008a104502266015280a9105480a6280512068844c40820892c80a6104b022d8092a80))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, color 0x3124a9386942675b8a528a6175a5b4801379656204516013420, color 0x397a8849563530929b570b34b13805674861576114262021530, exclude, color 0x427b3049b67569684784b68934a908371676a50112302123740, exclude, color 0x139a81554a20576832694176583464985a7949a202631081230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a5764383710896b68ab09296b7a3098b1a71657912342023140, (packedPaletteRows 11 0x2e8013100980859402c881a220d10488482b2015810ac04)) [(0x4677503a18498195b262367a39a47a097365b91b5612542023140, (packedPaletteRows 15 0x56011a9011440ba1035021e440f20208a0044406109104888224320298110a80)), (0x497a5638384101592b7b307679246106b57928b75612543023140, (packedPaletteRows 12 0xad005e0426a00d300a94014882a404d102b8484320298114c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0xb304a98664367a2b27389781548390a57469404112502723610, exclude, exclude, color 0x6841206597841729373581475808654927754a0213203935610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x385b4026293804769b3728b56819517954860a9b5641632012430, (packedPaletteRows 12 0x3c0445082a404910278483c0c060483014a6802b2029810ec04)) [(0x2698a53b3a2704767191065a93a2547509862b645641731012430, (packedPaletteRows 13 0xd408898044a0224055140a882544092109304886804320218116c04)), (0x4152a27838ab8b097930792ab985790365ab16ab5613454014320, (packedPaletteRows 12 0x4c8026202f01034401a041ca01a405510888223c0909a014c80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x6a0b739a7b956871985a251284293087a137b0a152606123750, exclude, exclude, exclude, color 0x0253609941b5316b45852637a917843a9647389712902627150, color 0x3068a87753152b659438628b5767109842ab64b121703a23150, exclude, exclude, exclude, exclude, color 0x9473025a8720376684826914798559387029a56131546012340, exclude, exclude, exclude, color 0x65a870637239697a74158482370965483253430121901825670, color 0x94a343a16165749a78952275188027945a65856012303823410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x016625474a920bb489aa81967359887965a203ab5921731087240, (packedPaletteRows 13 0x17820ac080d2006841722069011440921809090b8185c090d8116c04)) [(0x206560747589a615378a43b93b4959ab14765465b931202124730, (packedPaletteRows 14 0xb04114400a0234441a21110c0a8484c210e091104418183b40198110c04)), (0x4266730a3493575b746b546aa79161089543783b0a12102521360, (packedPaletteRows 13 0x98082a1055021e601120278814c302e1215048b80a5b08258110c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03675915445391374b9703564b78817064ab489221265062130, exclude, exclude, color 0x02bb4a646680587aa5b828a43b3218796078556131345023140, color 0x02695438a34341a66709243586589a30b4a4bb9112852028160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0796434780aa325928a5484375659384104a559112632026170, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x71962b42780376a527890651b8695345098678955631a21014320, (packedPaletteRows 16 0xac103e02129009280a9103480aa240510848481c212e091303038124b08218108c04)) [(0x8a52341437b076738560a98152b8a9b71a8264656901234124730, (packedPaletteRows 15 0x3e082aa0154209a025c500e21170c098422c12260893024080a2b2019810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0319ba7957a92b42a349015635a428456097b56125631041230, color 0x615338975798623b9658b319ba73a6b289465a0021201815630, exclude, color 0x1b542279a03783289a8577948b807539baa7b56934121041320, exclude, exclude, exclude, exclude, exclude, exclude, color 0x2869b3967873b47386067895467308491bb3aa4101242912360, exclude, color 0x01b4394688535b69890b217859a89b301565a56223414014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03a4489792437ba8b5783290a417ab48670ab6925613812012340, (packedPaletteRows 6 0x2b4017820b9103480a61813084)) [(0x04649823a2b7ba74753a6290548794635809719a5613812012340, (packedPaletteRows 9 0x158807a1034a01a4053140a8481c21220917044)), (0x0862487334a77659b549a290619712a162087a895631545012340, (packedPaletteRows 12 0xbc1045202288174208a0434881a405712048841c302e0617024))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a78469435687599523a260873987a58a069567112414024530, color 0x0783854a2393b64451671908367839508697b56241251012430, exclude, color 0x07a382582949b05b53849ba17a934ba89029a56314512012430, exclude, exclude, exclude, exclude, exclude, color 0x56ba313a528467294ba07b139517b970a546597041232125430, exclude, exclude, exclude, exclude, color 0x0848792537954a5693290641789636807565a56413712012340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x026773a58249370b4953898237ab815847960b895614612012430, (packedPaletteRows 9 0x7440698034a012441720278843c408e0903024)) [(0x0648829b79233706a1475273a996a15a74980b9a5634512012430, (packedPaletteRows 10 0x2b04115006a100d0112601522088a04444222111102)), (0x04978562289a68b43418a19057b9572b46058a475631231012430, (packedPaletteRows 9 0xf40499104c808e241110888813c211a090f044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x04715b83a749a458439780aa17371a802b28965123525021340, color 0x70a43589a437656217284696144ba0958398a81132102523a70, exclude, color 0x9868395362404757462845089546059817196a7212313013240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7380a353668474561724658b8996014523829501217074231b0, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba5234738a9179578667049893a6946570284685612531014230, (packedPaletteRows 11 0x56800aa017480ba204502268085300a91024809a1211048)) [(0x214890626487b5a2ab707591357467a2850968ab5631431014230, (packedPaletteRows 12 0x9c804d402e881330069404c500e2113102b8605c121e0895030))] [reject 0, reject 0, reject 0, exclude, exclude, color 0x3a65419ab7402858932906a5a37605674878597164132021430, exclude, exclude, exclude, color 0x6297041139aa7988b6b87627a6814076a946509312302823410, exclude, color 0x916b2932a6408aba9889184b5630478956b8656431521014320, color 0x73b3a68267a8ab15a43866b5475890324749701125101453260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7ab948b53a02761a38960a7b8b635257098649465641531014230, (packedPaletteRows 15 0x3e801f040f8082c025510068411408aa025ca02e404910828821421060605024)) [(0x9b1760a43549762b5688a17354798a3854b79783081240232a610, (packedPaletteRows 15 0x4e801b20138205c0435400a8417408191034411a20470c088485421160905030)), (0x625a1b74837a9ba5b8209876b79343840957b4659412312063510, (packedPaletteRows 9 0x18106c041e01165003120188444302a0615024))] [reject 0, reject 0, reject 0, color 0x27405ab736347174396804589a1b4985b3a939b015212528710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8b6a3994670375a3186108a72b94647a038b673a5621421014320, (packedPaletteRows 8 0x8c4046022e901744069014c30261213084)) [(0x398445254b03767813b19086a7b8560793854b765621521014320, (packedPaletteRows 11 0x56022690134409a104d021a809120248842440aa090f030)), (0x84a43525890376b9138109b67b96593b0a8546845621521014320, (packedPaletteRows 11 0x568023020f8084a4025022a601522069015c480e2053044))] [reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x293b1651958a316a79796a3876b9a7865b465a0031202572130, exclude, color 0x78a3928353b79924b5918b528a4093b57a17b56014521041320, exclude, color 0x4129ba82475628a9958613b5a68064925bb6256031431014230, exclude, exclude, color 0x4ba59720834ab582208b435746794b813a8b7931123520a7150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    color 0x1948570a3472689a385742a856a97562369a76925603141012340,
    color 0x05a7137249685967a34688902583a4265a0172896514139012430,
    color 0x37147894a635260752a87051866a835056847a159814232021430,
    color 0x2015a7398987834638725564645a9a64032979414017201621350,
    color 0x860293a463987546871a5879512749750a6247490412303123680,
    color 0x31a7804a6759026a92368a954184935456928a045621831014230,
    color 0x2308936464a3947558971a781316793587a464657a01202126430,
    color 0x0873150843955378a9264289654569a63148769a7612102421350,
    color 0x2174954883a50376a8273a7194625305a48697695661821014320,
    color 0x04a8239a3487920a87556792a7548291857a07956511343023140,
    color 0x1a479312389456267595781495864602457894858a02631071230,
    color 0x38a6426798727305145a3208a7a945607293865a6551941012340,
    color 0x274380959537a634a8637a8118a790651a8795646941202125430,
    color 0x20a487326445691867a751a963897a97018465649031205152430,
    color 0x560473a3792846329811895a895a79a4810764657601232125430,
    color 0x07a6248589431596419737802a9a2672a70855876533641012340,
    color 0x0a825374482674051689aa98757962456a8709526531631012430,
    color 0x86270358493638654a9507a665427a274805195a7a11249012860,
    color 0x0398a45749a265726a3850713a1981792605a6585621434014230,
    color 0x6a478061363745289579157a74539590a4863a890512402321870,
    color 0x7638346487249392a5185713a936810789a464655a01202127430,
    color 0x25144267398a74a6a13586a04987a951359729255603786012340,
    color 0x26a7705953416a8994753382769470581a32448a8912106361570,
    color 0x188a3926423775086395a7a125746a46593789385601421014320,
    color 0x247530a9471a8759986698529381a085436a7a475612312023410,
    color 0x25983016940a87734a55728964395a687591085449126320a6130,
    color 0x1994a572480375682798046a2a78645609837a365631521014320,
    color 0x82409a2547763914367092689718568753091a965631542012340,
    color 0x35803467a208794368529a87a279578425a109765614516012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2114 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2114]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2114] treecertify1042_2114 (by decide +kernel)

private def treecertify1042_2116 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x14774039b653962b28395867b52a73b7469a96435620151014320, (packedPaletteRows 17 0x3820bc04560092810f28029103c808222130c098245410a20290c20b5804288212414908)) [(0x310254798a8b6735b8395564965a88409677941a0412201621350, (packedPaletteRows 26 0xf40178203c0155202e841528029103c80922817120488434302a109304868215c0c2e0491014b68053082d810eb00a5103a481d2116902)), (0x603ab1094b4585373a7255642587b4b8367783a69712201621350, (packedPaletteRows 12 0x6c040d4002809528079010c40a21812d00a61022c0254410a02))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x213a585479386353b86a564b6472a8276781b40014201721350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x984502a7b7a541358756447b980348972b783b8321102912350, exclude, exclude, exclude, color 0x863a4301b599a728ba56495ab8035867ab58360114202425310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x67837064149825ab52369b3578951b78b7514456ab10212024630, (packedPaletteRows 14 0x1b10138087a101cc00e500111088824c122e0608c80a610430229500ea20)) [(0xb6a28709321a14575781304856a3b688526a74569510234742130, (packedPaletteRows 13 0xdc00bd005e202f04178103a403c4222109504896404b080d8110a80)), (0x01a73859b4983647698a35ba14253b89b0678465a812201421630, (packedPaletteRows 14 0x3800fa006c103cc02e500f20268901c3016120b030580a53201d8106a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x318a6986937b125496705b1845395648b94569b012231028630, exclude, color 0x590b0837315374675b1894364358867b45465a6212201421730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x967a82477496850b12b9840685b2a0835673b5965651124014320, (packedPaletteRows 16 0xad004e040f004d408a98054a0064407202786044120e0846c8036101aa00d4410a02)) [(0x08615a7353982357782949b845456ba0137327986714102421350, (packedPaletteRows 18 0x380138108a0445012a6015140a89054442e2095102b8425c0926028cc80661052a0254414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x83a730b278949352518765457a908a37b46a7a0112204546310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x258a03768a456b37369647a47a74a58334657a3110212024510, color 0x03a65839561783a97662974456170a587854a87219102421360, color 0x28047a3758953697a84608395a5b642a35746a3110218624710, color 0x67896153452a832857784a1456a4b76524351b0013602124380, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1823793b784a0a754356ab28a9b58618b7a2584b5604712012430, (packedPaletteRows 18 0x704038081c014d401a809330039402488262813120688214409a1097030680a4b0229500aa02)) [(0x3197a2366245b59741a37a39956b307a956879465604212012430, (packedPaletteRows 16 0x8c015d1006810340449104480a220570c0a8484410a19010c20860442a0214414a02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x2a581063437b38539275b867827ba6156857b56140124014320, exclude, exclude, exclude, exclude, exclude, color 0x3719847479ab396862b3a894870b8371295b865102646021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x576204826919824b49758896b14b382934756a8110235075410, exclude, color 0x963468a3543765297407678295b734852795ba5110421021360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2387b0759753169b4286581ba31b88b4653b46375610929023410, (packedPaletteRows 14 0x2710058082c0125082a81092200888544222109504868184320295008a02)) [(0x013823b4a845950647b7b635b965a2a7b60657ab5614213023410, (packedPaletteRows 18 0x2b100f8101a404d10068111300a94044881a405314038814c301e12130422812432025810ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x58b67643a7b4a5214806745b43985678a258b98230131016230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x28670437418179b4b9a9836936b869878b17656310242023140, exclude, exclude, exclude, exclude, color 0x0937a13a482096759276a751b6a637902a65756414312023410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12383476a743795b48a7902895b962a95b2376a35650141012340, (packedPaletteRows 11 0x5620070417808ba0444a0022215090a8423c121a0850c20)) [(0x137a24b59348793b4983705876b85618695126a55620147012340, (packedPaletteRows 13 0x178082a801d012650152200888144226120d042b6805320298414c08)), (0x21960a7b438a963b87b94a8671b4a987386a935a5610242012340, (packedPaletteRows 14 0xb2005880bc0425200688034081a0234880222130c098212b20158408c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x0319a83459a6478537247893a2765380b7955a9142201521430, color 0x890537a263b38457a51bab84314267a74245667021108412530, exclude, exclude, color 0x03b794b487a2a892956703894857863b79a7b56131242023140, color 0x869163727b6843a49870492b3a9297286b456a4021134017830, exclude, exclude, color 0x394878657184b793126592851b32a2694745627020138615430, exclude, exclude, color 0x462835a6534782aa790147652476a769833b1b7180251013850, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb497625a34b98397a2805486286b1183657938765610124014320, (packedPaletteRows 10 0x2f0217802aa1034c00e5001110a818540929900ec08)) [(0x839a245772b8469a67b03658952a1183957ba9855610126013420, (packedPaletteRows 13 0xf8808c045e008e90094403a045c808a24011104860241091a016c80)), (0xa892635bb8473a759740582647691132657725a85610148012340, (packedPaletteRows 17 0x15880ac0826022e90114206980345002220d10238605c242e108704298184c09119016c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, color 0x749a245b9264a63b8a85076b296738143a67556130125014320, exclude, exclude, exclude, exclude, color 0x142a358293696253ab05476b49a774587a49b56670131014230, color 0x291734a3869b39747b076b84a88b7a39a9b8665160242021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7a8234692373b8649704985a98b75a67683a1561102a2012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b393982a776a2182b7054866145b496ba787ab95640138014230, (packedPaletteRows 13 0x17c002c01552006440712008881c422a120f04888210c090d8406c08)) [(0x178b82573293a6279530548649ab8649a87a396b5640121014320, (packedPaletteRows 15 0xe082b004f4807a203d021a8091300b910548082221110298601c212d8414c08)), (0xa25639459bb70a12a87406858b62503856774ba65631124014320, (packedPaletteRows 15 0x560423010f8022a40450206440f20238a01c480e20530c048484c21220912d00))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x965b43a34279673a12406851a9752567a765b56021134014230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x48a01987a27387325a649836a59376a83574669120214054710, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x278934a4678a03b3217406851a526038567673955651124014320, (packedPaletteRows 18 0xb10178207a205d081e811328099103480ae2415090a8424412220857030b8124b20218410c08)) [(0x1a9682427b78b92b38704586b7496354697987635630121014320, (packedPaletteRows 15 0x5700070415500aa4055102a8415408aa0224a0264041110888444410e1096c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0365848a770429a7973612a895a25980734a965114523023410, color 0x569b38759479396a340384731876215b8646578120214062530, exclude, exclude, exclude, exclude, color 0x1238892749a38a7204786a9647743695476a356650121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2b35047648328a9767843738b99a31429b5a98545610217012430, (packedPaletteRows 9 0x15802ba805d101a8415202088844121a0603024)) [(0x37844752b2a696b519b7305836a932964a7685a7561021b012430, (packedPaletteRows 15 0x1e802f10095007a4044a0224409140489004441220530c0b8485412260843024)), (0x964b34a7ba52739483965058372b6a729161796b5610215012430, (packedPaletteRows 15 0x460827020d4808a101cc012440920208881c421e1817090b8423c12220495014))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x827429339a495a6618a505874ab772967a96856140218012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb7893457284b429a62a02678a762b1986759a6b75610313013420, (packedPaletteRows 6 0xf2017810aa044480822209042)) [(0x9a634b2884573892b270256825ba71963577853b5610414014320, (packedPaletteRows 14 0x2740138809c084e021f00554803a2055011a440d202088844212e0617024)), (0x28a8073b1b43754865a9a65834b1a5a86b343756b610212023710, (packedPaletteRows 11 0x4e041e8811408a940348812404111078604c24260613014))] [reject 0, reject 0, reject 0, reject 0, color 0x0372167898659a3495a9378749680a245364784215213026510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x485876a436139425ba3038549b457b51786621b8a910723026140, (packedPaletteRows 10 0x1f20054208a043cc016404f12008885c210a0497014)) [(0x691553703786a5472a904865795642a1467a2641ba10323423150, (packedPaletteRows 6 0x228813404191044301e0911042))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x19a904637325162481789457267a943658679862301410a7320, exclude, color 0x3a929384a78462645a086578795a56798a46565110231021430, color 0x79a867269548a14b6980b7ab58a9ab894375629012214047610, color 0x2387349b57b634586a098624656978359835256110742021340, exclude, exclude, color 0x452a3658389b53911b9a6964a5374680a9b836801224102a350, exclude, exclude, color 0x4560169685aa734278a952948797358685749ba12012a071320, exclude, exclude, exclude, exclude, exclude, color 0x67358359267a496182a45175944736892894559010312423610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x793846a267b329198b3048368b4a76b98572a4765650151014230, (packedPaletteRows 14 0xf4003820aa404d022a5005202b8a004441220950c0a8485421220917042)) [(0x78284963a7a6321a93202846b9278346957946a75650151014320, (packedPaletteRows 11 0xe082f01114808a105d020e8089300088824422a0913042))] [reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x289b436b86a874a65905a97587b9796a8b465a9130232052630, exclude, exclude, exclude, color 0x09839476167052a575a96a93622b3a903867956141247023140, exclude, exclude, color 0x2930a47b66831a367843934657879ab6568b4ab110252082130, exclude, exclude, exclude, exclude, exclude, color 0x1620b4b69933a587a728b891577b85169836b56230414014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x238840726537994a4165aa93876587496859a7566510123013420,
    color 0x2a675830aa74485959387014863819756479761a6410232921530,
    color 0x8415604937a86354935275642a81730a9877918aa012204721350,
    color 0x5244a10351a29a637980675437896964758a98257882131061230,
    color 0x23863647571897a4416a9058a7a95387a56844568a10212025630,
    color 0x95416a9223a98265723a8405863867a8657a78496501134014230,
    color 0x731a9a4856a32734628470861a4568957344319895102520213a0,
    color 0x176349252398a306825170765a481086435986356547129014320,
    color 0x0397348a48162a07259567a8a74368695709a1686511242023140,
    color 0x1347235889648aa72390a73898a6347a25956a476520151014230,
    color 0x1678024a85367a594a853a972694286356a783985620141012340,
    color 0x640407138a962365278589463564798a357a39587911202524160,
    color 0x862675a33493874a98634057a1895271658597460710124521630,
    color 0x138a62249307a692a534058657691850a17a96456573124014320,
    color 0x172809a5635a743845678a46798214929189a3765630216012340,
    color 0x2386016498a5a9836743a4576945635948a59a347a10212025310,
    color 0x26a4718249a38492853530796a75393a52635647071021896a410,
    color 0x1745032a89578474936a8425928572693876a2755630161012340,
    color 0x590a748634345682a59610579653742a73827918a810321721450,
    color 0xa62785894a1725512890476a435a6794265924686530131014230,
    color 0x944a05388319251732a79786a5596a8687519546a610232024130,
    color 0x368402172a7994534395869a8754678356457698a810212062310,
    color 0x8a9762382964340773514789a519647a586146585601252012430,
    color 0x03a924565294769a4538507696a73418673673a43a10212712450,
    color 0x267408453665a452731459789a837897563a39683710121029640,
    color 0x823934265a5a094378207645a54977953a89a7836814121071320,
    color 0x4a023a2468784589716a1874981561973a6675935630292012340,
    color 0x6a024525a789644971817a96918377196a8a89715630232012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2116 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2116]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2116] treecertify1042_2116 (by decide +kernel)

private def treecertify1042_2120 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x24ba97a633a7658b1538b07486982b703a583b9a5641126014320, (packedPaletteRows 17 0x5c002c10060423004940819103c501e240f108788134301a0843024b80a2a88152414910)) [(0x549742309375637b872611862b98b065847a6841b012503185420, (packedPaletteRows 17 0x158024a4025100a600f202a88134300e1215042a6804b08296014a20b5011a480d2206902))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x48763025b9894171239806754a6950b85976375318124046320, exclude, color 0x54914708782a3643826a3a78710657486a745b0212103531420, exclude, exclude, exclude, exclude, color 0x024a138767b098b32a982a6a966ab34047b9a56312148041320, exclude, color 0x0a7913b4396680a8432928ab5a1659b09b18556412638021430, exclude, color 0x7008219563a560942b896474839b843035647a312a217478510, exclude, exclude, color 0xa0283a6395914192768725a9870758463549a76412103583420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4651bba033a62918723a856481903859467a89439016202425310, (packedPaletteRows 17 0xf820ba803d0806441714078905c442e2117104b88154109da00eb00b5103a80a9208e902)) [(0x0799714a8a45b3682b56350746538b790a663a978512241021340, (packedPaletteRows 18 0x1b00435007a403d020a4417140188154300e109704228122c0529a012c20860232880d4048920)), (0xa03877094375b58a158365274652843b7a669ba39642101214350, (packedPaletteRows 18 0x2b8015a001c105d1002809128069015c501e210f102284234108a0496d00b6103a80ad2400904))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x06347479b48b32ab68564a591ba04937891a798316202721360, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01698387a3b65a476473a4791279b25064398ba98912301421670, (packedPaletteRows 15 0x562016880540499405c80962807108586054242a108b042b6402b01215010a20)) [(0x07935a04145828795237897b36b65684971a54658613202124a30, (packedPaletteRows 15 0x6012aa00f408398054501a208309068423411260614c8096105b01295016a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x026477a64a585b7a38168247b51504367ab6a59321102312680, color 0x894390846177b697646172b2740a358294a61b0123801238970, exclude, exclude, color 0xb93808916b336477a36a74887a7406a8b9465a0212201421b30, exclude, exclude, exclude, exclude, color 0x0743a3668972893b848a0b996779a81036356b6114212027340, exclude, color 0x8b462732809ab6a874908ab569b9a03716356a7114212062340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x394677892953875a1268308465ba2438679a54695601125014320, (packedPaletteRows 17 0x78022a404d08268103220a9013c441e210f10248424410860488c8026103aa029440ea02)) [(0x784a33549a266a95b231a09b4629716b39a4596b5601125014320, (packedPaletteRows 19 0x3f001f400f8807c103e041f00515008a4045102284114088a025c882a404510838811aa0214406a02)), (0x175438292a31b6a89287306754ab13479b8698b35807126061320, (packedPaletteRows 12 0x4d004d082a810930049402480a221170c098185320158414a80))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6317387989b9547a78255645ba2438974981304102201621350, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x32785187519a7358a942392545604a23978b839a6a02141041350, (packedPaletteRows 15 0x5e00a24417202a8905c409e18010447821540c19900cc20660232a019440ca02)) [(0x71a48693298a04a584397376ab5b17468a595b875603212012430, (packedPaletteRows 21 0xfa002c405e011aa0034201a0434c012500920268a034422e208d10238485c2102089304288185c092e028aa02)), (0x917a82873291035854a318a74567a43b985b35976b01242042310, (packedPaletteRows 14 0x27400b820a9805480ae204f08408225c1099900cc20660232a019440aa02))] [exclude, exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9475673b3518098a287a3075165805a974668a95ba12213023410, (packedPaletteRows 17 0x9c009d004e0412a0094804a2014881e210d1026821540c0a0491014b6405b01115008a02)) [(0x0157497b68b989544a237056b8a2364a078a98675612215023410, (packedPaletteRows 16 0xac010d2012840340869405480a2280711098844c411a1807090a8215b200d8088a02)), (0x8459a0347391a165582367a9165207849a5675a4b912283023410, (packedPaletteRows 15 0x2700231011802aa20250826600f2806901045002220f0c0b6405b012d500ea02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3879042a2854a6b719483b26a77b540a768b96845651132012430, (packedPaletteRows 14 0xf8007880bc08450226601328019100450022217090a8210c09258414c04)) [(0x1986b23824a94508394a580a36a69071456897695653212012430, (packedPaletteRows 16 0xbc800e082ea01730069401c882e2817120b8885c422e208f102482153202d840ec04)), (0x147902a6243bb65989b73307a6758a81b704964a5653212012430, (packedPaletteRows 12 0x1c105601128811420998044882e0851030a8125340258410c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x38490b9193865681b4413b5ba8250647985a4a0162203523910, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4716379823b4950882aa025718b0845a719b974a5652313013420, (packedPaletteRows 11 0x56042f004f4807a0434c00a500d20298605c10a20616c80)) [(0x2387479aa948058717294058b2680a536976593a5631124014320, (packedPaletteRows 11 0x16200e881740869015c4212205509018125b402d9014c04)), (0x218b0734392846a764293851759a09548b6841655651a23013420, (packedPaletteRows 13 0x158047a040d012e6017280b9010450022215084981854091da016c80))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x278172549360967a68840576590485199584356331127014320, exclude, exclude, color 0x78239654851078bb90765a935340792b2674565141326023410, exclude, exclude, exclude, exclude, exclude, exclude, color 0x78a02964923635839487a2a7306a57818374a56151524014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9856a874243a0712683409657920436897aba9585631125014320, (packedPaletteRows 15 0x4e082f00454808a0454c006440d202a89054422e204704218123b40098416c04)) [(0xab46205797398512683786b548b0934867a854975631125014320, (packedPaletteRows 18 0x2b8015900ac103e042b0045500ba205d082e80832206901144226120104438210c09020284c20))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x308727564a295597ba85b619686903276a917b0121305136a80, exclude, color 0x072a253bba48b91a67054b593941a0589487b4a138127087320, exclude, exclude, exclude, color 0x1537a733984059b2584ba465098b7a35a7b93b5282191017320, exclude, color 0x4728b4526a718b7206754b5a57304198654989a339126016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09a424b4236b8512683a9b8578a38509a7483a795651126014320, (packedPaletteRows 20 0xbc40060426a0134207a041d012e5003220490134500a210d0c0a8485c210e088d042a8180c091d9014c20)) [(0x872a3a93b66907ba3120974626b1046a39b47b9a5641127014320, (packedPaletteRows 13 0x11c008c4046082302118048c013d082650071026821132015840ac04)), (0x872b399b68630aa3b1209b562a8104a3b984a3685641126014320, (packedPaletteRows 16 0x7e0046081ea00f4807a203d081e810f404994054882e40530c0a818132015840ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8967023525baba897953a30678a874980651a8b65613212012430, (packedPaletteRows 8 0x7a104d021a500910438482421120889024)) [(0x02b582a738b949b76381497025a7319a0b8794585641132012430, (packedPaletteRows 11 0x5e800e900d420898034882e404d120888424301a060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x63278537516a84b5368741a3b87bb6a52745609102201421530, exclude, exclude, color 0x291573883b958ba7b536a594653a6718a6b2368001162a12350, exclude, color 0xa934357452bba1749220675b7974396869ab556012315013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0a925984283476ba433a05186bba608991b6556143261012430, exclude, color 0x27a4836798a6469b439b1a84651789a6a7b93b8031202127340, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x954a046926381857b2aa0b546438372405935b847b12261013860, (packedPaletteRows 9 0x138808c024e00968107202a8480c10a20495014)) [(0x4725a73868299407b42039b8186809546a7397485612513013420, (packedPaletteRows 14 0x2b20155006a403d022a600d280b91054502e2415110a88454409a1217024)), (0x0643253a879bb57a714380599a8147930baa97b85621125013420, (packedPaletteRows 11 0x56009aa00d4806a2035021a80892804901144222108f030))] [reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x874134b776a9026190a376a90a458796a3b6456152253023410, exclude, color 0x061560923565478a854a87679b87a1929472689312304243150, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x089b436a3764757492b1796aa7829a04863b64135a12201321470, (packedPaletteRows 4 0x8a104ca0264057042)) [(0x4729105b3763459685a83764ab807934825b53975812201421960, (packedPaletteRows 10 0x13004d4407a103d0202808d14018880c40a21217042)), (0x08a8756445398ab3a21673b414926b0348a943a65912217027810, (packedPaletteRows 11 0x56802f04018107a801d102e4413202b8903c409a120d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x9026648b585743194547168a725609725879170123308132540, exclude, color 0x869637525807938103485248a07943625a369411251710a2680, exclude, exclude, color 0x34967a8a30796298b3b4087b809b73a678a4b65112214024310, exclude, exclude, exclude, exclude, exclude, exclude, color 0x35a96abb8097839180b6a648067a23b99763a15212271076380, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x839a28125307387485ab97a6465a3497510567196701242142380, (packedPaletteRows 11 0x4604170047420aa024ca0264417110184854112e0617014)) [(0x927b32b7851374817a4a592b465035ba896548a96802101415320, (packedPaletteRows 11 0x4e80271015810ba4015080e600f20238901c40ae1811030)), (0x9437862384790a12683b8a75a7b0ba46379649785651125014320, (packedPaletteRows 14 0x2710138200c0215201281032203901444222209709068215c0c060481014))] [reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7a9b3834602176a917480928790856472974ab1164132028630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x032a79184453475a286935609a8a794a0787a8696513126021430,
    color 0x2a3610459a679713371a856449750839467793a68618202425310,
    color 0x742a93082473979851a064a25a61a6950788375a6521154014320,
    color 0x3a82653971648705574a6097a8498905a84264566a12231021530,
    color 0x7a2163482597937a345a68026746597361a6a3955801142012340,
    color 0x54778634a28305943921860754614906378836579a21125016320,
    color 0x284195247a38307656a397284566093481a93784a801152612350,
    color 0x084a367578394906a24378155a99253a760297486511628023410,
    color 0x47297896394a86a3512564892651037598a8a5376501124014320,
    color 0x184a329629739a066538470859a150867451a7a85643212012430,
    color 0x043aa52729546703263849757a83894a5709756a5611126014320,
    color 0x389a27496aa603125830854672a4038957a947686551126014320,
    color 0x02972a946a6587753148a92647513875a90a89635631142012340,
    color 0x291590a34826765363578872a4576a47816a48790631102412350,
    color 0x04a732a468928567496379503852179405a7a5845613218012430,
    color 0x57a061098a944a8392a0875678326347089347569312215625a10,
    color 0x09a836454a5278127499703a56274a89065837a56521163013420,
    color 0x685307a19725867268445381a398076345a346579a11202423710,
    color 0x2a75343849a7959658159a174651497a63887a636001202124350,
    color 0x3568908aa4638a595342607158413269410a39767912245021680,
    color 0x79950248243a4a796157330578a861a50461a4955683212012430,
    color 0xa9972538724346053814768a82a6174a892142975603515012430,
    color 0x35a7849149a8910582a083676472065189a7396a5612243023140,
    color 0x59633508372475927a48a165a6907864a19769a14018202126750,
    color 0x64278a5629135731782984a6796430786a5a56988a02101514320,
    color 0x3840798456a9621524a0a3967a26945a08793a845621153013420,
    color 0xa5973483427a09247850927668a4098a513389645612517013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2120 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2120]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2120] treecertify1042_2120 (by decide +kernel)

private def treecertify1042_2180 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x489657baba853049362450a641ab4811506872b89012323137540, (packedPaletteRows 12 0x8e003d401e600d28069013c42161817090a8242c1099840ec08)) [(0x509b4a576a837415836a9486912a8499b085a1567021303132540, (packedPaletteRows 13 0x17a002a045cc01a5017220b901545022240909048183b10198408a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x2803a58a3b13ab767b5a7634854678764b4659b015202162a30, exclude, color 0x420753b8469a1433971632556b97057648a4b67121602952430, exclude, exclude, exclude, exclude, exclude, exclude, color 0x45962a87610816517824a378b6b453076553b8031224a73a140, exclude, color 0x2745983b978034a48709b4a584a7ab095836576113212052340, color 0x4683654287a153746b5ba41a5b84ba035615890721302132740, color 0x350782b52409b18724a67956915856079896570412313836240, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59aa610962bb738a38625234877b50876458b7694921103531620, (packedPaletteRows 14 0x1700534809a103d02268083300a9104480ae281704446205308214408a02)) [(0x0872339165778253a4356490821b996b085b58745621164041320, (packedPaletteRows 20 0xac105e00a2a0154208a0414a02a4417202a8901c410e204f04878225c10aa0613024a62023082d4406a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4285736214894051678504279a057648a56979a612313083510, color 0x1a48a389279302b63707654697b74a98784ab96423121018320, exclude, exclude, color 0xb58a91b6a73720b2368502719a07a84b851797a921353031820, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x6009847724305386252419741b58b64015ba4a7921383531620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x846b32173a61903857918a766a794056748759469401252852130, (packedPaletteRows 16 0xbd004602230047480b9805ca02e441720238480c10aa0615014b6205b082d8106a20)) [(0x56083137b96a6293978b2325495ab076548729842841102451630, (packedPaletteRows 19 0x2e802b080b802ba4055101a840330089400c420220950c0b84854111e0847030981253080d4414a02)), (0x5321aa08495985732987362a7369a07564887924b041102461530, (packedPaletteRows 13 0xb8205c015540066015104a8814c111a0604c40b610330219440ca02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4233756768098456948959a173a49783582a665102715032410, color 0x543186569a728a68322598471a05764892685ba301142041630, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3098428761a463a5b465a483a865717085675b619012203532140, (packedPaletteRows 14 0xf0057420aa0414c022441120228842430120917030b8124b10258116a02)) [(0x0b32474a4a81895ba5b690543782491b08a8519a5612235032140, (packedPaletteRows 14 0x2f800f500ba043cc01e280d11078823c4086180d09068184c091a028ec08)), (0x0b32474a41718956a5669054378249a60378519a5612235032140, (packedPaletteRows 15 0x5f001ea017480ba205d082e811740489013c501e2043044a8184c091d8116a02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x80a978a443765394a4267972486501892675950112303632140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb4759a6239b124813ab0675474a35654978254979a02131016230, (packedPaletteRows 17 0x17c008c105e042f01178028a102cc0164411120a88854412a204101436104302254410a02)) [(0x79b54239a68149312780675443867674598896b2b802131016230, (packedPaletteRows 16 0x5d003e00aa9013408298054a016440b202a860542422084101456102b02294408a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x2814873756934346956749854609687556b97a9103212082310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x217b30696a39384b4957b08173a5b877450698765641252021430, (packedPaletteRows 15 0x16100b04158083a804d1006810d28038844c301a121304898211b10258416c08)) [(0x2738901568a074a5496731867235a76b94850a825641532021430, (packedPaletteRows 17 0x5c007a024cc01a501122098a04c4426211710498815c112e0497014b6805b102d8414c08)), (0x273a308b4b50724869a85189a28517ab4a57091b5641532021430, (packedPaletteRows 11 0x3d201a840d22038901c4226084d03068125c050d8406c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09562749a2b183063b8495878276a783b90b34a95614125014320, (packedPaletteRows 11 0x5e00a69013408a94034808a2417102a8480c1206088ac40)) [(0x9b4a10397840a24626532897589a365784045b698b31152021630, (packedPaletteRows 14 0x2ea00f480ba205d082e811740419803ca02a404310878601c241d8808c08)), (0x964a735b379152068b2409a5b73a90a48962a4675612135014230, (packedPaletteRows 16 0x9e005e0227004d4206a043cc00a404f12078883c411212030481822440c21a008c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x872aa632b80373a206745b7981140978647ba9b413126016320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7423169848a3056b9832043553b94057648a468bb851172021630, (packedPaletteRows 14 0x1f800d8207c043e00a6501520218845440a618130908824140c098804c20)) [(0x8a991627a0a27965372b0a647289b450387374565631156041320, (packedPaletteRows 18 0x2308118108c0155082a810940429404c8826405711018841424120897030b80a2310258408c08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x368a58a9207657423b4793a15b3a49659a574560211b7041230, exclude, exclude, color 0x8374aa4b04987b6970b949384b2b63a865371561212a7032140, color 0xb92a447308578a922308514359058746598a2853711420b1730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3a65467126418407875a2503a69a50856477489aba21123083420, (packedPaletteRows 6 0xf005540469012c24060911030)) [(0x0b63148a84b3750a98347a539b7b94a9820298545621125021430, (packedPaletteRows 13 0x15810ba204d082e8083300694034881a4043108386044240e0915030)), (0xa986471927a34a08b3672108696a7085647781695921323031420, (packedPaletteRows 13 0x15820ac08560092a013480ba104d01126011220b8902440ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x14b53713b6a0689873942958b9ab92576829556024138021430, exclude, color 0x831a902765235749576a493b1808564756749a7621103431520, exclude, color 0xa39560147834568527748a319608574657a4880221103631520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04a86529b6526a4832717396748a9590348934818912501315260, (packedPaletteRows 12 0xad0025201e810d300a94054882a404d108b8605c241e0905042)) [(0x094875ab6391680ab78a72b4542378b453023a9b3912531012870, (packedPaletteRows 12 0xac083d401a90134409a044d0112500520268480c10aa0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x08357546987263427aa893159a81470a954659a131202128730, color 0x06b750985646a2192858647748a9784aa314729112205475160, exclude, color 0x0b5764335b75109a1986594a5b69ba40136a249221742076150, color 0x4753084ab885a976276149863b30715861752b9126302123540, color 0x0457509763834946167986493a8749a3a328139212501815260, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x47871649b8363938967230659b3a5065847a9b875a21142021830, (packedPaletteRows 13 0x98084c013d201e8103300a9010c422e1817090682404111a0845030)) [(0x75a316979383b76b798294b5b483906584748ba68021102421630, (packedPaletteRows 13 0x15a007c043e0096900b4080a020cc02a500d22018840441120845030)), (0x7218340696369b56378b3a72a98170758464257a8051102421530, (packedPaletteRows 13 0x17810ac044d202a811328038a05c440e211309068242410ae0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x24743b886a94ba73696b098391a609684a897561a1232021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x93a2379a9784668504a534736a5807467861965101212482930, exclude, color 0x5460884924672936379586853908574694578a9131202721430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x92451364836879b2978a34b68ba940765487495b5a01102621730, (packedPaletteRows 16 0x9c0846021f0045440ba100cc02e4417120a8880c420e18150903824540c2e0495014)) [(0x29a5145b337496b639568391436ab086547796ba8401202172530, (packedPaletteRows 13 0x15a00bc102d20268113404a94054881e404314018840c40ae0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x36183892207ab743b947b38a9813b82a9b68456021194041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0xa503206894674215437827a11965a6943a885a799821307136420,
    color 0xa8394125a4807629a587605458294064938476386531127071320,
    color 0x4388706164325937562a8a945313a9807564826a9a71102521730,
    color 0x4321536a6847059aa74852a85698716a897896425601132021430,
    color 0x28079a9557631468a6348687a14659a0754478390513202142360,
    color 0xa728309435714389678515439843a065748469755921162062730,
    color 0x0a27674997a4190535428a173a158536a90895276514632032410,
    color 0x9a84a3767952583721820465563a90657486479a8511132026730,
    color 0x4273108a3670893479a45627a3a5367954a80a925681152021430,
    color 0x207a16378464958382594a76a3946560748654927031102821530,
    color 0xa078768a59321432495154685962a69087a846974021303136720,
    color 0x845a282a39031516783370456394a065748a41985971262062130,
    color 0x93a470153670824a279861a89585a3997a0621a55641732021430,
    color 0x4863107a8a407239294859287a56aa594707a9485631152021430,
    color 0x0a9315386847954a85a32976a746357064846a728421102621530,
    color 0x466392a5258a831597337498a831658074689a747001212462530,
    color 0x7938a049626784836476125a5486a0a53984a7199512301231760,
    color 0x7948519a5a640753278204861479808654782a796a31132021530,
    color 0x8a45a357319607245932804176264987605486499712231061530,
    color 0x0a483915a69874a1269785427187667054875a629012303243a10,
    color 0x9a6842392473406579835796137a856074885a19a601212582430,
    color 0xa82440783570635495657368751296498a0936a78a12213012450,
    color 0x0a261043a78982683498275a4962a78a456347569753101561320,
    color 0x671a379a2384278523979a54a38592985604256a5601164041230,
    color 0x65183a3950924a27a85809739a873740865a29655641162021430,
    color 0x736431974074a8385978093215983a80947498525621152021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2180 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2180]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2180] treecertify1042_2180 (by decide +kernel)

private def treecertify1042_2192 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x69b23a0781538269745821565a79b058b6a39465b012301431820, (packedPaletteRows 15 0x37001f040d808aa804d082a6015120a8881c1212084f03078125b081d8112a20)) [(0x41298a678ba703b9397b2608258940798364bb685631421041320, (packedPaletteRows 18 0x13400350039104c80aa2815120a88854422a208f0c078243c109a0614c40a6102b02298096a20)), (0x4127806987aa08b939ab2b7625b84973ab6806475631921041320, (packedPaletteRows 12 0x4e0056101304098041a801c881a4055048a8215308158116a20))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03757036169485487aab98952392b8571646568213204192730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x215a938464376395ba657564879544a92379361a0401201721350, (packedPaletteRows 18 0xb40058202c045d082a6015280b9105c481e180d08488243c10ae0617024b6205b02214410a02)) [(0x827413a97951537aa3875564b654994b6176a3240402102612350, (packedPaletteRows 17 0x11a008c204602230057408494054882e2103048a8184c09260296c40b6103b022d4414a02)), (0x4127883aa760796539842b9a256746a38b79351a5601421041320, (packedPaletteRows 11 0x1c881e4051110888444409a048d014b6202b02254406a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x4829713a9587379342056256743569a71368556601421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x475072861989a4763914a507b63a3047b2686a526012315235410, (packedPaletteRows 14 0x13004f408aa021c8826281508498244c11220855014a6205b0825440ea02)) [(0x52896a47178640894795680136509354187b34277012532132460, (packedPaletteRows 16 0xbc015540266013202a8a054482a2215104a88134302e0854c40a6105301294414a02)), (0x8a516598945048273924760a765430a6957b79462012132731480, (packedPaletteRows 18 0x2b8011820bc0155202a8807420aa040ca02e404b11058815c109a0616c40b6101b01194414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x013a424869749765385b0795678782540a6872935612513032410, (packedPaletteRows 15 0x5680069003408a98034a02a4057110288424108e0617014a62053022d8088a02)) [(0x09874425b18835073466751679a25689470579a6a912313032410, (packedPaletteRows 14 0x2e90134409a105ca01a2209102b8605c21220911042b6204302298088a02)), (0x0169827aab443907346765b5a86542968708974a6712313032410, (packedPaletteRows 15 0x5e020690034085a0214c026501322028842c410a204b084b8242c11158116a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x417399a62883aa54789256749083567a8351956021421041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x875041b76ba05348765a3178948563b046b870a212312632410, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x647788b9a34329158249a72465703a6b59459634b012101576320, (packedPaletteRows 11 0x5012a500f20288881442022091102a8603b01294410a02)) [(0x907b542a6533941a8237b524657a630b5745b76a8012101476320, (packedPaletteRows 17 0x13a009c104e02270093802aa0234a02e4409120488154210a0907042a80a43080d8090a02))] [exclude, exclude, exclude, color 0x4686239a43176318477895640b95836493b48b9205121015320, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x037897899a2265a3574a968545023896835a66a141207457310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x017463a53579b60424867a8978392892467a0b1a5a21431021630, (packedPaletteRows 10 0x1b201344068814c302210910449821140c198812c04)) [(0x21490957486387ab87b436b571389b0947568a645653212012430, (packedPaletteRows 11 0x16402f00834201a024ca022440114008885308298114c04)), (0x01464783a6b293b5837a576bb259838b07a259175651241021340, (packedPaletteRows 13 0x1840bc0455201a440912048841c21220614d0096202308118116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0946537b5832806287b47a649185763ba886756131242021340, exclude, exclude, exclude, exclude, exclude, exclude, color 0x46a749b529036b23a9a85861a73091a86b1655b031242821340, exclude, color 0x579602889aa4893796430a864531a740b925748132412012360, exclude, exclude, exclude, color 0x16347596ba8378934569a25a86ab72896546598023101512430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x784b03a4698913571675644b52820b934a73928ba652101712350, (packedPaletteRows 14 0x23800f8087c010540228405404b98034a00e404d0c068424c1229a000c04)) [(0x295ba0b763886a171895647418b084593673a5494931202625310, (packedPaletteRows 15 0x16101f010f4080a0254c02e5017202a89054442a21151043881441081a00ac08))] [exclude, exclude, color 0x7ab13208969624583a626493086547396b94859021751371820, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x625b0b9a96a157461a597a14086547394952654812702872610, exclude, exclude, exclude, exclude, exclude, exclude, color 0x079658b74a8294b78a923641169057aba479bb9512148016720, color 0x67701836385949645b7a4352209657b84957685123201421930, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x720a0948b31457853175646458a18a43b979b428ba32102712350, (packedPaletteRows 13 0xd8087c0135022a5011220990104411a090704288183310198400c04)) [(0x062919b87487b27432a80927b593957a08ba5b835631451041320, (packedPaletteRows 18 0x2b00435006a4035101a840d4086a024ca026404510818811c21120909044a8213c0c298814c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x6719098734638a15517876252508974649a78a0142303532410, exclude, exclude, exclude, color 0x4836b2a4a0257354b76b71a31978b4a37816b56021585031420, color 0xa835b25840169647b95392780b72459a9825a65141636032410, color 0x1083296a7937539a58424765a35940676a53886402161451320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1263b0797340782a38b2a94645a6ba3b65789a535642151014320, (packedPaletteRows 12 0xbc800e10070405408b98034a01a405711088810411260613014)) [(0x1283905aa340782638a2648b756ba638b50b96435642151014320, (packedPaletteRows 14 0x70803820bc014d400a811330089014c5026241311078844c412a108d014)), (0x01b795843b6439052863773aa9368819640648b75621525021430, (packedPaletteRows 14 0x2f40158084a200d0226601722098904c442a2113102486044212a090f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x50b7839118a29347a246b765456307ab5819a3786814202521340, (packedPaletteRows 11 0x5e80170041500aa1044c026405111088841c211e0607024)) [(0x136974b5857a069427483085ba748a0956795a685623121021430, (packedPaletteRows 10 0x720158407a8045200e880d280788154302e0905024)), (0x06532a783bab7a459831619a456a4509378857317b16202412360, (packedPaletteRows 9 0x59009c104d08164417140b8245c11220843014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x348946a9a76a708895076751208964a5a548956121323023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x02a537b4b38198068b27869276568457390436975614521014320, (packedPaletteRows 13 0x15a002a404d021a8087300a94054882a4047120b8605c2106084f030)) [(0x023815a679557806a97b489368a4679a350647298912312034710, (packedPaletteRows 10 0xa880940439105c4406210908458242c10aa0617014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x294837583b074baa24b0739a85708a42b54a856151231021430, color 0x04675241a3a650b28996553b188954b084572b9312312083410, exclude, exclude, exclude, color 0x0547563896875624179932b636087954a459179212301813520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0937626a48759389807a482679a380466578356121421041320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a45287368785a73296b91926a739405b87178435614521014320, (packedPaletteRows 9 0x154209a041d011a501711068601c21220917030)) [(0x0675b89a28935793a8210ba246849b3a0588734a5614521014320, (packedPaletteRows 12 0xbc8056020a900d4206a023cc01e4417140b8845c408e1803030)), (0x027438abb83807159a269b97b4a4957a380a385b5612451014320, (packedPaletteRows 11 0x56008ea00540879103c808e240d1104842441206060d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x0ab5827386607236a51987246a9358768743956414521014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b6819385437097563b9782745689367540a47385621521041320, (packedPaletteRows 11 0x5600ae9017440ba045d011a500d20288820c40aa0853030)) [(0xa163b93750546849873876246577830695497b135621521041320, (packedPaletteRows 13 0x15a000c2056082b0115804ac0124881a4057140b89044442e2117104))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x52780465476978a58964637863a840153a625a9112432032170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0xa852379ba14731a95741854704789356479a5b9301202452310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x07154850146789983763a16a94229675a48a38264612503235710,
    color 0x0a34869785a278043942a9865a7367264958a49a6511231021430,
    color 0x216734396a5457833a985564a85729846279761a8001201421350,
    color 0x978672092a331458563a78614560368174a4a839a015202142350,
    color 0x4179832a3676a9758236952586470589346a93185601421041320,
    color 0x086249474797a1063a8a86329a89832a47057a696511236032410,
    color 0xa096528123841718a395749754a73409856869a54031202752310,
    color 0x4a39108567827539984270a68a946726930a856a5631241021340,
    color 0x748620196a8019835349a8347568a5617905973aa312652072140,
    color 0xa57568096238743694201574259491a5087817459012363a31820,
    color 0xa792034639654a351a957487a2124089376639a70811205452310,
    color 0x739830948460486529538a544a712273a60651a35611275021340,
    color 0x048398374897950a27a65a692483a917280651a35611245021340,
    color 0x043721a8479869033645376a59779368a5095a74a812612052410,
    color 0x174332967a2803a96850a78547a608457399a7865624151014320,
    color 0x6497057a6735643895259481a492901587a4a182a012303231760,
    color 0x3a25434986945a82396574a6518108932a6971837801204621350,
    color 0x26470982548347a6a3957651985128506a1496457a12303138420,
    color 0x92a813893767a36284a72206475a8658497653795601451041320,
    color 0x79472a3884904a736351490786930657198a53965612152012340,
    color 0x7556a02334723845a860958495a49176038974866812312019750,
    color 0x2765403a98397538a920578259aa3487056794635614121014320,
    color 0x0569983854832956273749247569360478587365a012101471320,
    color 0x107438695a579893875564495a23840a627869140a21201621350,
    color 0x4910683970387a6435a95778a298a736490a73965621421041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2192 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2192]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2192] treecertify1042_2192 (by decide +kernel)

private def treecertify1042_2240 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x52437801b749b66318a764ab4985a08ab6375165a021302532140, (packedPaletteRows 13 0xb8202a404d101a841728088a03c4412091304498212308258114c04)) [(0x69825a031b8b6853274397688b793075629b44657024101451230, (packedPaletteRows 18 0x1b040d808aa804d20268415300a8a054482a2215108a8821c242e084b03036105302218094a20)), (0x3952704172a86a48195a4987b9a84108759a26875621353032140, (packedPaletteRows 15 0x1e082b02178087a405d0212440d20208a004442e2117048b6102b022d8096a20))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x543796172468a4978528796869433869a5165a0021302532140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x7239548ba52067641751268938915ba983589a245601736032410, (packedPaletteRows 15 0x3e0212a0054082a0224c0224055090b8425c112e049701446105b0211440aa02)) [(0x2988aab9457067671451368939215749825b53845601726023410, (packedPaletteRows 16 0x2c01554026880740889105c80aa2815120a8881c422a20570428610430211440aa02)), (0x2756848a9b40478435117986a3165b67895397565601232032410, (packedPaletteRows 13 0x158089a403d081e810d280488154122e0897024b80a53082d4410a02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0ba24179967458634157805ba1689342076358675621235032410, (packedPaletteRows 17 0x17c007c085d40269017440ba0445011a4403110984844212a090904288125308258088a02)) [(0x1b63b8a1246679529a30765492b49301a687a9b4a843127071320, (packedPaletteRows 18 0x1704018108a805d2016841740489802c880e4051140589044409a090d04258122b012d440aa02))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x423a5b8b46384975161058361b89564289ba556021693032410, exclude, exclude, exclude, exclude, exclude, color 0x093b64255a0382a5a586b46b26874190ba89389112193036250, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3246b15446aba99a157756827a50596742aa97b65601323023410, (packedPaletteRows 14 0x2301174408a040cc026440310888240411260608c207604430121440ea02)) [(0x1b548a73982029273956b8794b880945ba734b875623151014320, (packedPaletteRows 15 0x5f00070415500ba1054c0125001140a88454409a120d030680a2b021d4414a02))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x4196284748036836b9a619571b7b95483b57456201273032410, exclude, color 0x43a796ba95870b2a0766217520596b7a9765a56131b23023410, exclude, color 0x32b9165786a94945b86b782795074b962887b56401323023410, exclude, exclude, exclude, color 0x42277a1a7b064654abb611ab259548729346756301536032410, exclude, exclude, exclude, color 0x39846425a3728b657635b78605214978417b897102513034260, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x80796264617150a3b495b83497873489650ba5975012232834610, (packedPaletteRows 13 0x11802aa104c882e204909018245c10aa060f024780a5b022d808aa02)) [(0x4178525ab865903a99a84ba8b470b469852794ba6012313234510, (packedPaletteRows 14 0x690034080a025ca022440f202988814420a204b042080a33021d808aa02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x36456521bab908a90784229368508639984b5a0412131834520, exclude, exclude, color 0x4277a356a8918406745956a730467598a89465982312101a320, exclude, exclude, exclude, color 0xb2493ab885017b067545784a306547987a38448623121016320, exclude, exclude, exclude, color 0x73082456710a87469853a58684a7b5605b467b0112232634710, exclude, color 0x188a36259a0b970674527b68306975a8a598779523121016320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x014a958643975a689273708529a488273a019b195631245023140, (packedPaletteRows 11 0x35082a441710228243c109a060d024b6802308298116c04)) [(0x0734671a357a4084219193a5928b528954ba0b475651623023410, (packedPaletteRows 15 0x55101e840f4087a0234c022440d140689034421a2093048a821440c2d8414c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x315a0428740674ab789a1b28152439b85075456681236032410, exclude, exclude, exclude, color 0x593062954ba374a172568a96b2ba074693647102b1101735420, exclude, exclude, exclude, exclude, exclude, color 0x098562969343452727158458b77a60459368bb8132401731620, color 0x08869734427634a127085b47393568a02494a19a21131028670, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4053b618a8b2646a998a6117238734095828ba575021306723410, (packedPaletteRows 14 0x270209802ba801ca02e2817120b8885c421e208f08428213c091e028ac08)) [(0x83bb501994625468a7538117268a4073692493870621605723410, (packedPaletteRows 19 0x1f002300934803a0455012e601728049012c4816204f090a84254110a084f030a80a5b40298116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0916b18963a8457805132b954753b08985b7656241326023410, color 0x0879523a54453127ab9639b2867095a33457919b21181087520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08371794a6a025698b9a37a2168485972a0378545641253023410, (packedPaletteRows 16 0xbc08560222900522018900c440e205709068223410ae0609024b80a5b082d8116c04)) [(0x043b7126785095b166985712897a8924630378545641235032410, (packedPaletteRows 14 0x2b008f5004a1055010a5013220b9013c412a1095044a8125405298406c08)), (0x013b8794aa802569179638629a7485962a0378545641253023410, (packedPaletteRows 16 0xaa200d022e5005220b90144420e204f090682454109e0609024780a5b082d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x1b543297a397a8784a2978a2a0478b598495756023151014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81493a5b745b6867814056a923715a930579ba745621326023410, (packedPaletteRows 12 0x4d000604230111802ba201cc01e5001110b8245411260855024)) [(0x01a7783494b670b4a653915782ba5467b20235945651823023410, (packedPaletteRows 16 0xad005e0826900d4401a100d02265015202b8903c421e2047090984234121a0857030)), (0x01677834b499a0a421539157827b549a780235a45651823023410, (packedPaletteRows 14 0x2b04174809a200d021a600d280691034809e2047090b8424412260855030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07182564ba969a934618734a49b36b07489a4b78592112a087620, (packedPaletteRows 8 0xc0856008e8085120b8481c210e088d042)) [(0x413993716ab890a5b46b0a377b50735942828a465621526023410, (packedPaletteRows 15 0x56082f020d4808a200d080e405114098904c4426211310268483c122a0497014)), (0x38b40761a5994b6518418a6b7954098b625297585621323023410, (packedPaletteRows 10 0x2f40079008a4054a01a441720208a0044412108f048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x04858a6459093716874921a476518a4064597b9221169078520, exclude, exclude, exclude, exclude, color 0x07864639a72936b12758459b35a04679b463919821131078620, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b053a18796a04419107586785b24508976589678b21323723410, (packedPaletteRows 12 0x3c804e041b0117500ba4055101a8117404491034122a088b042)) [(0x4869a3927431702a69086bb7246086593743a4785652151014320, (packedPaletteRows 13 0x17808aa80452022810f280690154502a2215108a8823c242e0905030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x05929a7a8b473284b587a37958784052914568a13120a125430, exclude, exclude, exclude, color 0x0486a036a77b65275863b69193785a4151472a9124302123460, exclude, exclude, exclude, exclude, color 0xa073134bb7441b107585b89a24508976984a576821323923410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03827a694b60a5871198732716848a2576093b5a5641253032410, (packedPaletteRows 12 0xac101d101a5011202b8a03c409a121704848224c10aa0609024)) [(0x09738a2844a0b57911927837198685793a0a28575641352032410, (packedPaletteRows 15 0x5e082b00454809a205d081a8097220b89034411a108904448215c0c1a048d014)), (0x03b38976a69525b4119038921674823b0a7a76b45641525023410, (packedPaletteRows 12 0xbd0056009e900740889803ca0222811108888124211a0895042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0342b6277858571698b23b86a8674032b762456141535032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x012843573a66409871a79856a59182a86794079a5641323023410,
    color 0x0238589734a97014a956a198721a5987a20a74385641523023410,
    color 0x93864025879047a71842a86936575964830427965611532032410,
    color 0xa9214853478067891a40a537a1575409823235945661826023410,
    color 0x348960958a475a47a0789552178a92450862a8646511323023410,
    color 0x1786472aa596293788a46542a5830498567953675603121014320,
    color 0x0928a34535a86764721470857986a251870a6a955611393023140,
    color 0x4235381a984740a598063112a750964582aa78565661923023410,
    shareSome 0x013b845746807964ba71635296746725980358949821253032410 (packedPaletteRows 5 0x15810ba200d08068117404) [exclude, exclude, exclude, exclude, color 0x9a5b7587a379a2128654629b70614589a8b5954021303136720, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    color 0x013484487a702591a3a19782a757925a480678395691523023410,
    color 0x02879341394a56746a848a69698545089272a6785611323023140,
    color 0x3865073a49774884a19a913726590756a282a8495611523023410,
    color 0x031578963a4a404719a376621a5497568a0879465621523023410,
    color 0x78540923a6282678592a718a94740579a38317656513461014320,
    color 0x0673894541302178aa82759a2754793a860349676552161014320,
    color 0x28a57667484034985098a173a95403a89759a7465611232032410,
    color 0x57652a69347930748a340865869750314589a85aa812212016370,
    color 0x287493a5a58190813924587a3947a764859672455602131014230,
    color 0x2974063934697557a84a5872573681a54304a5288312612016470,
    color 0xa29315463644508971a7956a1972793a84674a865601325023410,
    color 0x846570523944a92a6098a7237a8a8135046978455612319013420,
    color 0x64279aa8313071a8608279892764075983a954875632151014320,
    color 0x6310a8346089829a7793819715628749a60a57645641253023410,
    color 0x7380969a827a1264509138a537938546097679345641252023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2240 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2240]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2240] treecertify1042_2240 (by decide +kernel)

private def treecertify1042_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0xab9560994132367837a183a47b84906a874b94658721201421630, (packedPaletteRows 16 0xac205602030097500ba405d100e840b300594034480a090504456401b1015810ac04)) [(0x0a749b873411680a836687b9b46a2251384a05ab3921237027160, (packedPaletteRows 11 0x57002f011350049802480a628131089882342416084ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0xb3170b87960974b4564a7a687220684a396a858123231421b70, exclude, exclude, exclude, exclude, exclude, color 0x06757b635a45ba1946a847524a937082abb4939121265027160, color 0x83a5793924ba408483204a6465016853a963996152512012340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07652546b3a279a397b19872b74a89480516b4658b21303134620, (packedPaletteRows 13 0x1c00aa103d011644051089882343006121704818185409198810c04)) [(0x4198a06763729b684b22581993a7550749a36b960621301531420, (packedPaletteRows 12 0x4c2054c0224055120a8882c411e120b08458124308298116c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x596237a4476382416082583b911784b2694657b012135059430, exclude, exclude, exclude, exclude, color 0x846094a83b254536a225768a8940a6589198ab9121303531420, exclude, color 0x64909476368398758571218527a07891644655a221303134620, color 0x4a7248806396954795048a67540839571636557131212062340, color 0xa4749138264539622576816a876085a94148a89021303531420, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0163798a5744830982654b9317372652567909765641521021430, (packedPaletteRows 14 0x2b1017810aa4045082a5013202b88854302a12150844821440c220497014)) [(0x0ba263735942874693ab579b16871951a70254595641236021430, (packedPaletteRows 13 0x15a000c0835402e90174408a0454a0264415202888414121e0613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x43686b891a76a8313729273689a87b7165b72a0021404924130, exclude, exclude, color 0x798975462a2ba09ab4a061735647085629b6161132531035270, color 0x2868a43b919b8ba37910746a3164785a4945694061232021830, exclude, exclude, exclude, color 0x032ba57b785a6438a719085b763228106787b56641235021430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x5b108952687736043958204a56649a8061b494659a21323431820, (packedPaletteRows 13 0xf8405c025d402e900f440ba1055011e281508478243c111e0855024)) [(0x0a87795b61a38604257361987a549634a57904659a21321031620, (packedPaletteRows 12 0xbc405d202a8811280891024808a240f108b8605c242e1087048)), (0x8127304a4584b6839645bb57136525086b72a7650a31201b21430, (packedPaletteRows 14 0xb40118208c085520268407300a9404c882624150c048222410a60613024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x367547a2834178068b509876a4b9590a65274b895612531014230, (packedPaletteRows 11 0x1e0212a0054806a044d010a500f20298425412060851024)) [(0x02349851597674b87848902558713a357409b465b612312032410, (packedPaletteRows 15 0x56011a881540499801c881a2813108a88234302a108d04868223c0c2a0491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x06354784a128796786b92a3b81b68023a74659a112304234610, color 0x402786987a314528a67545a64865201a7989770132103536240, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa016863347827962879b9a137894b95106a484565731202421630, (packedPaletteRows 11 0x56802b1015820bc085602222817110b8482410ae0617014)) [(0x894726973a807519ba3a0465345866240b879b625615831014230, (packedPaletteRows 15 0x46082b02055007a401d020a6009280490114482a220f090b8210c0c1a0495014)), (0x371898587a9206a2943b0a1669578051647b94655641232021430, (packedPaletteRows 12 0x3c4056082f02078087a1035022a4413140b8884424221095024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6b01652874876ab3844785238b354012695b474102137231680, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0679b9a2b3807617b869b58a53a198a709436465a612312532710, (packedPaletteRows 12 0xd00060417010d4088a023ca0124057140b88444410a1213030)) [(0x65ba8a79238604a3781079a4142592084b7954657512313032810, (packedPaletteRows 12 0xbd0036081b020d8086c022d082e6013280b9102480aa0485014)), (0x98086ba253708615a37709abba519a37084964655b12312932810, (packedPaletteRows 8 0x6a80450812404d120688414240e0915044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x249478126023b8563276aa8b593956a874b6456031851041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2583a9483a7743a61648797613a963857419a4656001202152430,
    color 0x320585781649a4657986447821497a57098366910612302132540,
    color 0x79248831a37637a8a94524962567480a965373695601521041320,
    color 0x047266885293a9563a5587496154879801426941a412303137250,
    color 0x237155a83148a969873769549a4765094a718465a401232062130,
    color 0x014237893a6296a8678948a012a5367782940a655641931021430,
    color 0x81a5079a6833264795693a5874389609548a74655721201421630,
    color 0x504929827138766734aa865986a397a6094814659031202142730,
    color 0x58389a27916084945a36a7513762a204a17694657901235162430,
    color 0x7489074659320a34923a638a15a3695a579404575611262021430,
    color 0x2a150946357908a4a7483786a598684759260465563123a021430,
    color 0x6072a5315a8249639588a4975389798604a254650731201421630,
    color 0x0794657a981204286a48a97573185154a68704575631262021430,
    color 0x34926589a0a8978734a78069a56322097856a4565611231021430,
    color 0x37897a2164058974a3918056968a70a96825752665214a1041230,
    color 0x137437697a12a9546258489067a56974a56914585601232021430,
    color 0x25a74066483967a573698389249588037941a5830912102412760,
    color 0x8974378975128a436235a568a3196154680974a55601292021430,
    color 0x267805a8375904829435769834876a539476049a6912131015280,
    color 0x1983726387589a4239a9401827654a54893766475601521041320,
    color 0x2697014953478653a87605897856985497062465a912313032410,
    color 0x738a7926a14908a6853589173952625047a164656701238152430,
    color 0x7406913a6405283592a897569783aa87526406575621431041230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2306] treecertify1042_2306 (by decide +kernel)

private def treecertify1042_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x71a6a43349a03256953782197649718b6172a8795620545021340, (packedPaletteRows 15 0x5d011a6013220a8a054482a211510238425c1126049701486405310298414c08)) [(0x1a6953738b66a2897b954b4978895a7284b654650520101421630, (packedPaletteRows 12 0x1c403e082a900f420aa021ca02e22070c0384824108a0485014)), (0x3248b8765741a349716baab28598a655927464560620101512430, (packedPaletteRows 15 0x1e200f04078103c045d400a810d28089105c50262117102a8483c0c2a028ec80))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b248a62b5315307362609857a9b808697aa8b565613125014320, (packedPaletteRows 17 0x138807c044e00ae88174207a045d01126009280490144481e210304818225410919004c08)) [(0x4678ab2395618972938054867349bb246a72a9655610135014230, (packedPaletteRows 16 0x2c0155401a8115300890154502a2215108b8420c1206089303098125c051d9010c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7682ba8b038196a3b19789578a5932ba34756a9120256067310, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x12469ab890237a78523b726aa9765367845437565650141041320, (packedPaletteRows 17 0x17810ac0415200a811330069104c50262413110988144240e1097030b80a5b10218408c08)) [(0x792a1b66709538358b228759846a2b437a6437565610145041320, (packedPaletteRows 15 0x3e081f01135009a401d0826811340439105480862105090b8425c112e0294c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x24306863b29b9a23a09281ab75957a4b4375656751146041320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa0941677b315293823768b64914563b67988539a6910202824310, (packedPaletteRows 12 0xad003e202b04158108c012d1006281711058603c24160897030)) [(0x35ab2b862377495b8675308654978164397b73464910212012380, (packedPaletteRows 9 0x15a008a102d012a600d280a9105480a62103024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3528a5418b0b195a469086276889a6b5a69b2651243a3023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x29585793086277146964358419a784593746556130212043710, color 0x3751816a089a3647859065bab71594282a48556427126021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x357a463123904728258859649b415684397a6479b710212056310, (packedPaletteRows 9 0x118109c041e00a6810b40479403c882a2055042)) [(0xa535869123604728b744679897415684395784392910212056310, (packedPaletteRows 13 0x7a00ac4056102b0215808ac014d02226007220b89044422e0617024)), (0x95a527446380463239a7a8941849768a57383659b210212018540, (packedPaletteRows 8 0x7c082d200e441520228903c241a048d014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2545828a31036929348b5b74513754297b935a9110278078310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x478929697b210361378a0762b56480487b9384b65623151014320, (packedPaletteRows 13 0x98804c085e021e8107202a8881442261815090b824540c1a0495014)) [(0x271842a34a6b978a1970182697568689137a57365630942012340, (packedPaletteRows 13 0x138082c0125401a808728019015c50122409108b8605c122e0895042)), (0x38247464759103916b2a0b27b8a96076834693875625151014320, (packedPaletteRows 13 0x15810bc044520228417408798054441e2115090b8244c0c260495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2015a9b8357849963a1348abb8631654389437567910202462510, (packedPaletteRows 11 0x5e022aa01740889404c882a2815108a8812c302e090d014)) [(0x853a2697b03758a4378b73961947698641a4b8196510212042830, (packedPaletteRows 11 0x2d0816810b40439402480aa241711078425c0c260497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75274605632943a2896752645838a96163987a8110247091340, exclude, exclude, exclude, color 0x248567364378ba341594676485ab567863918b7010721521340, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x205738981a5687a3569a3a95784659341763a8794710202162350,
    color 0x4769aa617822049389273894a2587396857538766501154041320,
    color 0x031874548a92490725a5a637967a5765a40a93786513212023410,
    color 0x3a928299a81642856736075417348054728425897451136061230,
    color 0x683a32898761967341a9557943a25487924684650520101412630,
    color 0x90283a425767651a345a42874197858196367a838a10102392540,
    color 0x40159473528364827436a5795981a3967a1768a5a710202621340,
    color 0x13456975a03a82698377896a8a735a28745427565620141041230,
    color 0x859a07534a7219a673219406851983750a7a76455662134014230,
    color 0x793a23852a993748856176157a465a541984859a0610202412370,
    color 0x250854a6a3576089937439788193a97435634765a710212624510,
    color 0x48922a6732498a675a30a78135796846729a17425610631014230,
    color 0x269567a73085397a961834a551387485a3734756a910212024610,
    color 0x48795374a039768572aa18569254a2a15376a1385610246021340,
    color 0x3489693a65728673978214381572a595781696450510204124630,
    color 0x0786234a2956358174839497856543479615a9179510202162380,
    color 0x23743a98942175066173463aa598346a987986745602181012430,
    color 0x084325982463461a3546985757968a73561768399510202172340,
    color 0x4889972326720a273a8604857a5360a4867a45675615131014230,
    color 0x048a67435526143652aa387448953286915796389510207127640,
    color 0x682a98a3709256729a3a7625954173718494358a5610146041320,
    color 0x172734a890815365984a49578946a756931915a75630262012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2308] treecertify1042_2308 (by decide +kernel)

private def treecertify1042_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x045b7a86431829353987428075927176b802aa565631145021340, (packedPaletteRows 13 0xf5004a0434a02e440f10268484412220847024b6405b102d840ec04)) [(0x48790371948a325b28964b26577b6306b78596a75651142021340, (packedPaletteRows 18 0x2b08178108a805510228113300194004500222150c0184254122a089703038125320298414c04)), (0x820b386a45145b789234b594ba74a1b7039586520731102a21340, (packedPaletteRows 12 0xac40460826841322038a04c482a108d0426640331019840cc04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x75b567b901793863414985b648248375909a4a8132261042360, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a5978484373710a2b918b9ab7942935870698a5563142a024310, (packedPaletteRows 10 0x2b800542069013c441a2043090b8241c10860604c04)) [(0x085b70aa7316923b3b42a69746513754a9b523b79b61102421360, (packedPaletteRows 15 0x47000300915008a4045102284114088a023cc016404d0c04824140c159012c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x02946874a637501bab79494b6175b4a056149ba152323036520, color 0x89a769b32a0582b80674518954306198498a7ab31212b016320, exclude, color 0x73408639a9174b6a8b3a157226048b79954b648121203523610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x93818696707b59a456220758b92734018964b8365621145041320, (packedPaletteRows 13 0x158209c084e008e90074403a1054882a241503078125310158414c04)) [(0x503697a1a38245b7958745b345680b247a92a7b9a921103431250, (packedPaletteRows 13 0x178200a8045011a600d22069013c24061087042880a431019840cc04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x49387664295a875248759a67108574363854656021139031420, exclude, color 0x1297a683a79a769b905a445634096b5763a455b052121471320, exclude, exclude, exclude, exclude, color 0x50b3728a12489795ab98ab1547901685ab9470a241303153420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0a67978148a326b9b89347506242a2ab068892675631149021340, (packedPaletteRows 13 0x17820aa10250206501722038a04c440e180f09018421c109e060f014)) [(0x06b4348958128764a2b374907675a896051176535631252021340, (packedPaletteRows 14 0x2f40158209a4055081a8117300994054882e40551209860240c220491014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x593396185aa836475a79542465a794388274907201102421350, exclude, color 0x489b3b4a2094698b6a079126a570984ba126b56123831021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08579ba6319a532b13528076b9876a35089348794921512087310, (packedPaletteRows 9 0x158406a403d011a5013120686014242a0915042)) [(0x0ab76b343251547a2493806a8697634b051941a3591252a016720, (packedPaletteRows 12 0xbd0045021e808d300b9104c809a204909078420c120e060f024)), (0x0657374831b453b61952807698a76b9503ab43a2a921512027310, (packedPaletteRows 9 0x178026a8025101a811128048604421120909044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x02b76a93547530153b86464a36a5b470a463b49112721076520, exclude, color 0x072683639583289a57ba31ab35b08a29a4857b9912217075810, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b562901253734a317b6b5944653a74b69085b790701212462310, (packedPaletteRows 13 0x13a008c0155082e810740459104480aa241110278603c1222084d030)) [(0x518bb392a87379a873409a4546574503a98935846701212452310, (packedPaletteRows 11 0x16202ea0034801a1054882e2817120b8885c412e204f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x83394571783158734b0962760967b528a426956621514024310, color 0x019887a42036237474ab847aa367185098a67563b1262021340, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x0a846b79126384734655796b465198057243b529b521103931260 (packedPaletteRows 9 0x11a00aa8055101e8415408aa0244a0224411202) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x452846b9198549a357564896306127896318a76012234032150, color 0x7893785640657854046876b9254098633654ba9112217032510, color 0x825407693743746b764b94650958761295b68a0112303832140, exclude, exclude, exclude, color 0x0783693594714a35870394b82649a0859367ab9a12217082a10, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2143986762858349839a7a4545660793a4895427a701612052310,
    color 0x6a34508845251869a793971671a2095678a98a430712203632510,
    color 0x1867425294387a523976085449603548967a7895953a121061320,
    color 0x23a707aa4517328685934906824651985306a89a5661142021340,
    color 0x019a675973824a86254850a9489736a5081a86935631272021340,
    color 0x78062682913458a5749597184569430a716687390a31202142350,
    color 0x2a378147878093961a36a4974653097a648853a45901212462310,
    color 0x05837a534899270629473a78164658673506a1985611242021340,
    color 0x098a3769481286036527472a69713597a80a73895641142021340,
    color 0x096a7a4967827803523538464698249567034765a811213024710,
    color 0x763023912878a9a37846a7454568410a369596849501212462370,
    color 0x98a6835247340965794409832580792a685347655a11213072610,
    color 0x27836a93414a387a594569714653597168a985a76001202152340,
    color 0x207845683723518a546a797341687063a5482596a912a01412570,
    color 0x149a3868751237a962a34780a9495693871a98765601242021340,
    color 0x9337249825469807781635944651678345aa58735401212062390,
    color 0x25683a7a374864058960748543970986143943575912125013620,
    color 0x7635287621894a8a39658a9745613a9785097a35a901212052360,
    color 0x344761a62798049a714089a389a20a89567a38715612263032140,
    color 0x326a81375809347586929064a560867953a9735a5641172021340,
    color 0x986a389460a973348791087a4567310a869a71525621642021340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2312] treecertify1042_2312 (by decide +kernel)

private def treecertify1042_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x18ab43a731607254a2b462573b5766471a9589b85650632021430, (packedPaletteRows 15 0x47000701095008a40450822810f280488104112a0612c80a6204b08258108c04)) [(0x825ba17318502457639a49671a7364768a9517685640a32021430, (packedPaletteRows 16 0x8c1046020e9005420b9805ca01a441514098482421020896c80b6201b08158116c04))] [exclude, exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4385b6261b03579b498767198ba279548b94665170213032410, exclude, exclude, exclude, exclude, color 0x2930ab4371786398a3649b764b9ab7609aa6b56171242021340, exclude, exclude, color 0x3851409137a8587243745257b9605784b2456ab026131621830, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8247a866239056373a2b854a5711374596a973585610128014320, (packedPaletteRows 13 0x138022a0454c02a2813102684804112e061701446405b10258116c04)) [(0xa0393951746768054566378ba422567893059a83b021241721540, (packedPaletteRows 13 0x15880ac2046022b008348039804ca00e210f04878212320218806c08)), (0x75693246835018921b7a48437562548a36b89364b420171015270, (packedPaletteRows 9 0xf880694044808e240d0900822540c298814c08))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x46b8197270734635492a56728b5b85649a7936585610123031420, (packedPaletteRows 16 0x4c0115201a811130089100c42062095090b84204110e0617024b80a53102d8404c08)) [(0x127a93bb58462938b767846587a03a8675b498535620151041320, (packedPaletteRows 15 0x4d400a840540899801c8812405312098844c412e180f090082223102d8414c04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x137947b6a89769b387a435670b2a368968a9ba9220131081270, exclude, exclude, exclude, color 0x357165a1092782839489697a3529567a6a28456440738021430, exclude, exclude, color 0x849a732696a6a57857137a15068537494569873110242042610, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x13a269383240782628a657a9b5649985a36498a35640151014320, (packedPaletteRows 13 0x15a001c200e082f0117408b88434409e1213084b82404110a060f014)) [(0x7ba84373452197868549a2769365a0684756a4955620131012430, (packedPaletteRows 12 0x1c203e021f0057500ba405d10228413408a9403480820891030)), (0x847b39a97a20176413b95a36256736b5947ba6285620151012430, (packedPaletteRows 14 0x2340118808c1046020ea00730079103c80a6120d08408225c10aa0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x360828592b379046ab36757846517a3589bb57938a10212912360, (packedPaletteRows 10 0x1e8815220b90154482e205309078245c10960603024)) [(0x37b928782939704a1a356a7845605a368b96ba935410212612370, (packedPaletteRows 7 0x46201b004f420b98044a0260903024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x617a5335a4769b935a576465a47963202367198021421024350, exclude, exclude, exclude, exclude, color 0x372168813a0a29424a63967a588a76926947556470131021430, exclude, exclude, color 0x9a43593807629214588a9765687124a55a648b6120313073490, color 0x274b8a7508a6943567a186a5198467a597a5456310232021430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x23a4627985317806793048b97458049736a435895615621014320, (packedPaletteRows 14 0x2b40058802c044d202e810d300a94054882a404d10898485c1206084f030)) [(0x5608a8212393b96797b785b67182703b489436758910215b52310, (packedPaletteRows 11 0x2600aaa00d4806a0254c0124055140989054422a2089102))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0738363a647b86a9a982987698407a36418a356124721014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x8943326623707517ba9a8629a46b465a8397b9835610421014320, (packedPaletteRows 10 0x2340118208c044d20125017104b8420411060617014)) [(0x869a326729407513a78a6927b464935a867b58935610421014320, (packedPaletteRows 11 0x4620230109804bc013d200e6017202b88104112e0843030)), (0x2467ba475ba0731325898bab8253465987a8ab365610721014320, (packedPaletteRows 14 0xb10118024a4025020e808d30069403488224057140b8825412020883030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x327a1869b08b2a8732aa2b427566ba37498b98735610691041320, (packedPaletteRows 7 0x1e801301094081881342102088d024)) [(0x35b7286438574ba63876ab7a4b3046189531853a9b10212052870, (packedPaletteRows 9 0x154205a0424a02a4417202a8902424020895024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x3164389a793a8692864257647045863a4937a56021521041320, exclude, exclude, exclude, color 0x235a7b089726a782561a6b9197085634437658b110232634710, color 0x325173780489569374a38826537862519846756410269021430, exclude, exclude, color 0x763189b89733845287942756043698759ab3556250141041320, color 0x38969b079327b34a172427566a573b84a8314562106a1041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x431576a2946a384789498786a250278a9567a8966510213032410,
    color 0x13a7963a7528738624948a5297403486957948566520151041320,
    color 0x9574a35138680175359760724a29672604a896896821431024530,
    color 0x6527834a5430319798a9853467571a59864285144a10762062130,
    color 0x7a6523498029838316a569347566159a478489619a10272075130,
    color 0x312939186709526573a0724a59887403695a45135628641041320,
    color 0x192835663a7072947a654892957a8275a96a49855640131021430,
    color 0x725a28781a30394645391928465a9634875368a76810412092310,
    color 0x5a849234957a87433652a73798601678549625a97610812012430,
    color 0x059a697824383a37265791297a643a06795a14895614621014320,
    color 0x64058543692a34572893744a918718650a9289a5a910612326540,
    color 0x758a53126906374237aa56247650389a457693785618421041320,
    color 0x9385372a619478125a67864172a9608567a296452410231059830,
    color 0x674978215233a508a498327598a62356478835975601461041320,
    color 0x367328982750957a4a963947456a7163458654a35410212012390,
    color 0x635a28437a9860544639577856a0417895a45897a910212712460,
    color 0x67833499a26175183a27492498649a07856a17635605821014320,
    color 0x24975a43679635a65394783578a0296487363a748a10121021650,
    color 0x936a7371a0465848563a5219782812947a67541a5620835021430,
    color 0x3a93227564287aa39468177568904753689687135610451041320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2320] treecertify1042_2320 (by decide +kernel)

private def treecertify1042_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2179048a8b37a2b449780372b3896346a908b67956b1a12023410, (packedPaletteRows 12 0x1a400d020e8095280491034409e090f04456402b100d810ac04)) [(0x4378a46639b102982b7b8079798b50b5716829375621643023140, (packedPaletteRows 15 0x26201301155001a2044c02a2815110a88454412a2043042a640531029810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x40858aa97b976486213656b3950697324876bb8132401213750, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x318a54b870496595660a1b2567147206ba9b952a7621373032410, (packedPaletteRows 12 0x3c205e00a6440b1105882443022120908448124310218110c04)) [(0x8a7b05491394677b81b2892567140286b57647985621353032410, (packedPaletteRows 16 0x8e001e102301155009a4055102a8415408aa025cc01a404114008882421120492c40))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x09b44a3654a1875972839074a7b9427109a827ba5631525023140, (packedPaletteRows 11 0x5e802b010d4801a2034a02e441110268601c241a1083042)) [(0x0464983187a8510626737a49b9347769a80a31795621525023140, (packedPaletteRows 14 0x2f01158029a80251012841740899803480ae210709018424412220847014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x439594138b74aa578035228a7978954ab9a5256021713023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07872a493816530a45b58b6336ba648b170b4a371921125058720, (packedPaletteRows 14 0x2b00978027a803d201a881328089014c302612130846821240c2a0495014)) [(0x0a9478315762890462589b37b9537459680428675631512023410, (packedPaletteRows 13 0x155001a4055101a841540479804c8826404f108488144242e090d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x03974523568b46785601346385637094143b6a9721821085720, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a248b653996b8543971a17b52289a47b5b37955641283023410, (packedPaletteRows 15 0x5680030201804bc0135201e8403408694054808e220910268483421060905024)) [(0x06839564517208ab479a36123b738749620b79355641215023410, (packedPaletteRows 14 0x2f00535006a4055081a811130089104480a6280f11098845c109e0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x0a239715849574a978092631a296a0738734a56241515023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x573a4951483b0794620865b9875045a8937a68246821312032410, (packedPaletteRows 7 0x5e0217004f42099105c422a0853030)) [(0x47ab5a71403b9884320865951b7398054a7b854a6a21312032410, (packedPaletteRows 7 0x2d401e8413408a9404488162805110)), (0x70935a61465948a47208653659a486053978a527b921312832410, (packedPaletteRows 9 0xf8084c02051026501522099013410aa0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x37b628a940768910865862730859463794618b7412321031420, color 0x95369a144a507b492076536a59745368a472675021312632410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x412856a63a4749a572a7589873630857a46796455601312023410,
    color 0x0a58493347a928012476789a8937673168a90a575611242023140,
    color 0x4156308a369829454705865a27608794a52695a79721313a23410,
    color 0x345a2844a80765a9807596796a19230647a6879a5611235032410,
    color 0x927a8145285406635a07987219303a287453895a5641616032410,
    color 0x0563934148782605278378657a169853a60a95745641212023410,
    color 0x077546394366290a24a38759a85a3597460894575611212023410,
    color 0x06a73844a56654795125869376a58903147849a27921302123460,
    color 0x0547748143926826a38075691a78375a0469a53456a1212023410,
    color 0x283746a486057aa3489075957830345687a7a5945611212032410,
    color 0x0a859936114765287785a6a213937208a49694785641326023410,
    color 0x56859042419a786334773186689a4097362546594012201371580,
    color 0x1325948745a826a9a74370686987595846a489675601213023410,
    color 0x5684401689a9526334779a268370a791853a79842012102371460,
    color 0x148a4869365782a42579a8a597639a58046629355601712023410,
    color 0x7aa94361465859824329a628176654082a7932845601513023410,
    color 0x649341827085763957905a25893a075948687a695612321031420,
    color 0x189a863510724829aa50987a6318047a9633296a5641762023410,
    color 0x657399a741095625a83019a216709245a67387a45641623023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2336] treecertify1042_2336 (by decide +kernel)

private def treecertify1042_2368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x673530a87a4a8529536b89379a2870597b2864561021101624530, (packedPaletteRows 14 0x1b10178106c0444a02e220710848814c122a089504228185b080d8108c04)) [(0xb843039735bab825a7668743972835904a7824561021101624530, (packedPaletteRows 14 0x2f040d810bc045e011e901340868484c12160895042680a5308118112c04)), (0x78aa396643712a21b9896784536480872946a456b920131017230, (packedPaletteRows 11 0x2e02168115300a9101c4816090101446402b0829810ac04))] [exclude, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa32904a6983865276748a5b592118594a304b8595613126014320, (packedPaletteRows 12 0xae003e042b0115802ba0424809e2217108684844121e0284c80)) [(0x278ba2939570369a8607a58a941136089744783a5615125014320, (packedPaletteRows 15 0x16200b01098027a203d022a6007280490134442a2091048681823202d8116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x8540836ab15a499b65a26378b304926834756a0121205623410, exclude, color 0x735078a685b4696938bb684228065a7434756ab121203423710, color 0x1768a24b8939b6489757985b346b87a0b59a656230121014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1928237683abb74a8089a549b68a06b593474ba65635121041320, (packedPaletteRows 14 0x2f04158049a404d08224045120088814421a120904838215c0c098404c08)) [(0x249b37aa68a318372678957a2560359876a943655650121014320, (packedPaletteRows 15 0xe0812a0094808a202502128097300b9104c80a20911042080a4308258116c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x1ab7238932478539627084658576b65a287425b65640131014230 (packedPaletteRows 14 0x2f4003820aa804d202a8815420aa044ca02e440f0c098484c211e0841014) [exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x8bb346439825752a4b951a8a639808549745669110232021430, exclude, exclude, color 0x137a427969829637a8465958b706b3877369b56840121014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x1685ab3b946357743985b78645608763429237489720121021350, (packedPaletteRows 14 0x71015500a9805ca02a2415110a88454412a20570c058485c21160601014)) [(0x78a13259ba74651a7b4b5a2629802574198692b75630136012430, (packedPaletteRows 13 0xf8108a804520128811420994054808e240d10298604c24120841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0xa5708995b8271243b81a9356809743b5435a879114202325410, exclude, exclude, color 0x21b32968b57948964501b2aa86569a18946a156430532012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x253516b94374867a3674b98a4750b79534aa3457b9102120a2310, (packedPaletteRows 10 0xb100d8108c044d20265003108986054109a0601014)) [(0x260a1a3a75858695b398b7b837a75093b8a436578b10212723510, (packedPaletteRows 9 0x98026a8035021a809322049010c42122049042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x5aa376829532960781582971347298a64375669110245047310, exclude, exclude, color 0x07989432567632a7091257a69836a07441a78561a3621014320, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x168b24a493a7a9b7305786b75967836a9549a4b85620121014320, (packedPaletteRows 11 0xe081e8091300891014480a21070c0b8241c10aa0601014)) [(0x298a17b7364b36a98a568b586a90b836a4943657b410212092310, (packedPaletteRows 11 0x1d0816810f28049010c4806210910278483c21160901014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x1438657a598a72a7486297a80a8746396483756320121014320, color 0x369a937b58a376158ab427560b936a57a751356210621041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x89564376329147a18467928537698027845964565a20131012430,
    color 0x70369736895284258a547934657501639a8498a58a11202423170,
    color 0x1497a85a732985367029646852a7463859a93a675620181041320,
    color 0x17972425a9a628397045866a84530469857a56975683121014320,
    color 0x13350842a69978a792580a4379563897065648755642161014230,
    color 0x039564886a7753597a3a8096456319a40874a3792712212014360,
    color 0x29530784651a37a647569867a948063a974347569811202425310,
    color 0x17893a26284395378487527a46503547869a43975620161014320,
    color 0x2a5390668a947861485a7949578603897a4347560711202425610,
    color 0x128969657742237a8a42864789a08a539475a4786530151041320,
    color 0x384776aa35624752a83865176a198047185695469510232021430,
    color 0x364875283a612951893076549a78640756865798a924131017230,
    color 0x64a9987239653736752476a95460a135948783a4851021201a360,
    color 0xa79835449821372167a869852766349a057743685602151014320,
    color 0x89942a8321557646506347a36144506a93868a437a10212392510,
    color 0x78a34694663529573968748425702973485354a85a10121021360,
    color 0x8324597281936153a79658a269808a365943598a5640121014320,
    color 0x68072296412a9183572986a5946803679a4379a85643151014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2368 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2368] treecertify1042_2368 (by decide +kernel)

private def treecertify1042_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x437052968a3a38651976880b74279abb720369375612515012340, (packedPaletteRows 10 0x1320098804c2026021a9017084a8224c10ae0491014)) [(0x19b405875420783a68349a4297897a43786502695623151012340, (packedPaletteRows 10 0x70803820ac0835082e600f28069101c211a0615014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x43b85ba2864a740519763032789737026a84b64b5612515012430 (packedPaletteRows 12 0xac2045400e901544089805ca02e441110888814c121a0843024) [reject 0, exclude, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, exclude, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x3b257678348740549a8360ba1a814a6b7994a56121535012430, color 0x089427378478506563216586b1196a2470a8956432735012430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x6950a26b9781843637427b36ab69773082b5a47a8512801312460 (packedPaletteRows 8 0xc805d202688154089a022cc0165003042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x7834259b4620967805b86a167868502b7149156132734014230, exclude, exclude, exclude, exclude, exclude, exclude, color 0x8397672b13549b5854b8795b27207658494567a062101412630, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0xa84285a924b07ab91737093a3176517a0594b64b5635212012430 (packedPaletteRows 10 0x2f04158088a40450822811140499405c481e120d042) [reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, color 0x38054968979a3a637062847a251938a054a7656224516014320, exclude, color 0x0a3845789b3b9574187a33795872409a8b89756214251012430, exclude, exclude, exclude, exclude, color 0x195278530963975880a96a21372a90481567556434216012430, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x86b4a083759264764a523168a5873049358271979712501321460, (packedPaletteRows 8 0xc023d081a8109300b9405c88122055048)) [(0xa7b470837942658645b231676985b059347281985812501321460, (packedPaletteRows 11 0x56402b0815820ac08560203008d40849805ca01220470c0))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x83b69197aa59034368520b67718ab071386299875642545021340, (packedPaletteRows 11 0x461023021544069800ca02e440d10868810c242a0895042)) [(0xb3013517424893a827473a8595a878697a0b24656702161521430, (packedPaletteRows 10 0x2f1017840ac105e042701074203a045488161085048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x745a4723465a2958853673a8790671384994768101202321450, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x32a6954843a4068787a027569583171402a58a255617136012430,
    color 0x1349a788680a37765a4a7058592640281a5362566543127021340,
    color 0x3245a5789810461954378926a6389609247854659a02131612430,
    color 0x1a80467324a709389754a45978a875438956062a5629161012340,
    color 0x0632a9862a449537534a7754914568730519696aa811202712340,
    color 0x3682457a73602784a39680577146a5083964a9a34915212015370,
    color 0x099542a83676894a7837102938a652749a058a746512531012430,
    color 0x275750437398644a563a48678649a60a157839a50811202321540,
    color 0xa536454172873a1235a8376979a81608195744569701202624530,
    color 0x81a329825699436768a7447085794a575381917a5603212012340,
    color 0x7002916a487839053a64748569284654a27805469612313532710,
    color 0xa192836497a146053a984781638a78245697a7985605231012430,
    color 0x6792a5872865630447304956a8967801439573784915212012360,
    color 0x849a5263978594486132706513a76619427a878a5602135012430,
    color 0x089a638477251329734349655367867905a18854451a202126a30,
    color 0x278095843349769a643a589263a580984a2564657012101521430,
    color 0x8203532a603579187a47a685978a165187a39a965641242012340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2562] treecertify1042_2562 (by decide +kernel)

private def treecertify1042_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x478925a28461093a36767059b92470896a2a59685631145012340, (packedPaletteRows 8 0xbc0456009e901740829405c42060903044)) [(0x06a873b3452184599b4290857392649608bb56a75621135012430, (packedPaletteRows 11 0x5e009aa00d4207a0444c02a501110888810c12060897042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x79235738a208ba9b82071197a509478bb5149564143a3013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa873059952b08b2a4962378568519ab6780b78495612613013420, (packedPaletteRows 10 0x2b2015810ac011d4012840f28038814c241a0903024)) [(0xb26a459327a079659b3702658b11560947849b7a5631132012430, (packedPaletteRows 13 0x15900bc405e102f0217804aa802480aa241511088845441220913030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x2938145b89b06a3107586697306a92b47896356415218024310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x49a324b28a91057b80754a8957a607a3b59b53975631124014320, (packedPaletteRows 13 0x98022a404d0822810d404a9011c481a208d08418240c111a048d014)) [(0x167807a354bb599b204627291484793608ba84965623515014320, (packedPaletteRows 15 0xe010700515003a4035081a811130079403c80ae281111038605c122a0853030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0471579348620bb3628a975482797b3645063849a912531081620, (packedPaletteRows 12 0x4a104d011e500d202b8900c44062045090582444112e0613024)) [(0x0a183043725874b9657168692a14b7956a2746599612303523410, (packedPaletteRows 14 0x232001804aa205d081a810940489805c4822211110488811410960609024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0859944780bb5818426743a236b7854053b1a69212731031520, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x81a4996a524317678753143a45807964538594a6b301202829610, (packedPaletteRows 7 0x46200b08118026a100d021e2213090)) [(0x8ab6727840159317270a96429569a605834396475635121014320, (packedPaletteRows 12 0x8c082602230045480aa205508128117300b9401c80a6048f014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x183982526705a3a730648527469349058675a3766549121014320,
    color 0x24746382903986a8250946895a1163075989a8376571124014320,
    color 0x76824a792340a938548409a7a17649076a8389576513212012340,
    color 0x78a032429a7854a649890685a711479506a629575631138012430,
    color 0x8542640618593a74aa0973597127a982046347560712213638410,
    color 0x4a9038a384774979660528157268169a047a96785622313013420,
    color 0x57061849a8059476a930754a3722603879a34756a812215923610,
    color 0x9830625685428774a879a2437566a073194a67290211302543180,
    color 0x794061a238750436354a481798672853297605986712291051340,
    color 0x81a28494236749356a735078195a67598469746a5603212012430,
    color 0x509a3283487684794918761564525706189765920912303153240,
    color 0x6797258384a148052a6a6589237a31476984569a5601325013420,
    color 0x796283a94a346582535067a287113647a984a8975601125013420,
    color 0x07675933756a2835489147932644a805962a498328126014a1570,
    color 0x28449825a17369a626957895a783498607a7a6355603121014320,
    color 0x6a378758242a0925608237972568049671539a485614613013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2592] treecertify1042_2592 (by decide +kernel)

private def treecertify1042_2688 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x967058a35a1764431871437687a292463585b498b602201312570, (packedPaletteRows 10 0x2b08138209c08460212840d408590154302a088b042)) [(0x1b725a99707382682173068a49536a06197826495643158014230, (packedPaletteRows 13 0x3808ba804d202e880d420ba0414c01e4045104984854212a0887030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x186a403b62b573367b859684456083ba427732989725101421350, (packedPaletteRows 13 0x39000c0255402e9015300690154502a2415110a8845440ae120b030)) [(0xb361789a9034a5795a39a07686740a56928257465624121021430, (packedPaletteRows 10 0x72017840bc105e042f00978023a403d08220909024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0b325876747a089a3186a2a49b2864ab570736915912591016720, (packedPaletteRows 8 0xac0415401a901744048a02430120851024)) [(0x08a35b7b76729379a184622346a5690a4b394b814912501615720, (packedPaletteRows 15 0x1d402290114408a0445010e6015202389014420e20570c0b8482c211a084f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x07a6289b61029158328497479a839458760853b65634151014320, (packedPaletteRows 11 0x3d401e900d300a91054809a220d108b8605c240e1085030)) [(0x7508396362b5142574857ab58a4a17248b06b84a9a02313413250, (packedPaletteRows 9 0xf8086c010d082e8115404098044482a1085042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4980bb73786578ba9a031665a89126a9058291745613527021430, (packedPaletteRows 10 0x1304158104c021d102240570c0a8485c210e090f030)) [(0x27486a4043963892790516b56386780924a198a55613271021430, (packedPaletteRows 10 0xb010f4807a0424c0124051110b88454302e0907030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x6a2952045137ab468b36543756584b30378a292101472378160, exclude, color 0x287a940958a8234367a6a81756a9327034756a7105214624510, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0a8a39789473246357208a675923198a075437655615164041320,
    color 0x2a5706935938546743a8637218346516784a46824901102721530,
    color 0x607023825a19783785a481a954684a973659a6545913202462310,
    color 0x09a4708932841524986375756a953a64789347566a11202523410,
    color 0x7a8923628506345a8097a643657607a541856418a811232042130,
    color 0x470916a50a87695828305a2a379a6058237357467812214934610,
    color 0x52783a584307698a530297437650a698145265a99711462042130,
    color 0x089795a492631852a78873a134769a54017696456013202124530,
    color 0x2781a37a93948672a95640789862a86573a43a955601124041320,
    color 0x07535817a9a3782456968a53645492016a786724a012103461250,
    color 0x67931a61823587a82592568497a7540a938497565602141041320,
    color 0x4978069355723678a96475a487908a24193234586512105314270,
    color 0x833029526a356928a70485984674a589036a59785614121014320,
    color 0x9422aa80279387a96680757968530576849437565615141041320,
    color 0xa38966a294037359a807169235707645829457165614251021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2688 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2688]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2688] treecertify1042_2688 (by decide +kernel)

private def treecertify1042_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x03795a48b41ab3179586502429b458a903bb82795623181012340, (packedPaletteRows 9 0x15880bc0125101e500d110288434241a060d014)) [(0x06b358296a8703752a9296a817a829a1630438b55641145041320, (packedPaletteRows 14 0x2b08075008a4035081a811728079103c480a2211084982254109e060f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x2b63897a305791a89211074b4568340627a795635614289024310 (packedPaletteRows 10 0x2b0407500ba405d102e808d22079011c48261211084) [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, exclude, exclude, reject 0, exclude, color 0x2843a79334a753750984679865018943589a691160212462570, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareSome 0x256a7183a068b4893378b4b4a137b4569a0437659510218b27610 (packedPaletteRows 13 0x58402c0416011690014405a043488124055140a88824409e1087014) [exclude, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, reject 0, exclude, reject 0, exclude, exclude, exclude, reject 0, color 0x0727835b1895439a6a075a5b372b90719758b56414238012430, exclude, exclude, exclude, color 0x513a696847196479143879532683795b43765a0012204582610, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08749237bb0964a8239781a268598b3a750179a85615521013420, (packedPaletteRows 12 0xac0425400a900d22048a03448122089102a8245c109a060d024)) [(0x06b8b2756103a1872749b69874645368790394585623151014320, (packedPaletteRows 14 0x2b04154209a0425010a5015220b90154481e220509048424c122a0615024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x45a1885206496b395093647346a9570432ab74953a12271071560, (packedPaletteRows 12 0x6c104d0122500d220a9010c440620450c0884844210a0917042)) [(0x2a51798360a4859637986464598078439a543765b810212452310, (packedPaletteRows 8 0x3a20350226500312018843c241e0601014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x3687a9045386894067a5742675601948987a1b9121323047120, exclude, color 0x078992507384264752919784648a1370a549656231185041320, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x1387a9a8304532687a520954a926850693a3758a5642161041320,
    color 0x2a838935a703614967a0756169558407a39a49786511242042310,
    color 0x0789448692583126aa96756a57976305498347565311202a27410,
    color 0x02793398578651762a60482a4654865a0398397a6514521014320,
    color 0xa52037862489468a7739a1587a190a46728347658911203623410,
    color 0x1492a5770a89a368949087658a20897345a87a535632151041320,
    color 0x53927486aa40893794185a7669831724916a06450610235152430,
    color 0x97a8323a67025938517054864a861604a27647985612135014230,
    color 0x6332742869508a87943789564560916375456743a410212512380,
    color 0x67813219398a06354a7658a42574389756a7a6835602141041320,
    color 0x056412a85a879347583a7634986596714307683597102123625a0,
    color 0x2964582a97a618372978457a695a5473860345695603121014320,
    color 0x375a1578694328637053646489a73a5409849a879a10212425710,
    color 0x68a734817805913a2046a845976a0549367384595629121014320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 2816] treecertify1042_2816 (by decide +kernel)

private def treecertify1042_3076 (α : Type) (reject color : Nat → α)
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
    color 0x0988324725a46a795976a27081a6119608aa17586534632012430,
    color 0x28943a6378470195a18017691832690286aa67546554235012430,
    color 0x2833026567995378a141a923a7381074865945a66541872012430,
    color 0xa3408a63597834569a4819737235a476582298166510501721430,
    color 0x1430932a707938297a578a436537aa256809a8425684151014230,
    color 0x6a406a8578323916927533851a8a39747a8696457510202124630,
    color 0x59306a7387627814423a88451764579a3166a839a910202126340,
    color 0x837295a72386394518a678a9a56374068579456a5601212012430,
    color 0x845062723695a91446362a8779a4898735134897a810502152360,
    color 0xa857234235779847196910a5389a11895a769a545604232012430,
    share 0x39507864724613a27434a956835a9756a8156a47b910202125730 (packedPaletteRows 0 0x0),
    color 0x93762735481792182934286729856678a50a58435604151014320,
    color 0x3049a2a8470a85456739756863721867410a82765612135012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3076 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 3076] treecertify1042_3076 (by decide +kernel)

private def treecertify1042_3080 (α : Type) (reject color : Nat → α)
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
    color 0x839938425a8017647a270a91659a41035981a5785642327013420,
    color 0x0842789327595a1853673a69a38569047a89a7466541212012430,
    color 0x7490653a535648634878196558aa0713924281a79412326021750,
    color 0x0894278456750a431a62a538173a1782450957a85632616012430,
    color 0x7352769894a46807a417890a65639089531676455a12324013820,
    color 0x9418346387214506a9375279587a9829716659785602135012430,
    color 0x9432a4932687856a87a63859a531480795669a745601212012430,
    color 0x5982083734a0614564a8756936945a79380a46986912321017a20,
    color 0x63a935824a714617452710568a945763a98a86755602321013420,
    color 0x0697583752a59392371834653a8589047a147a61a014202124730,
    color 0x87992346847165614a3185a9279a2749086956a85603231012430,
    color 0x3904723767895a81a5309287a811786504a658a45642139012430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 3080] treecertify1042_3080 (by decide +kernel)

private def treecertify1042_3104 (α : Type) (reject color : Nat → α)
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
    color 0x39449258297803687016a5278a670684a39a5639561a421014320,
    color 0x07a6358754570986a984673247659623a4016498a421321013570,
    color 0x049653a97178058639478a527a6a859637073a896521621014320,
    color 0x739236aa69864807459807515a1890845316a6459712327013420,
    color 0x924723a16893750a8366583958419a9785443756a901216042710,
    color 0x6372051439685a61594089a7374964a5013a45377912128083620,
    color 0x54a1683976828a03765a49a43963547a986637458901212024710,
    color 0xa94129336528797a66a875297a457308a94437568501216042310,
    color 0x8285017797569a36449a8797a840a96485264a32a312501421670,
    color 0x582791765264386a83a4979831aa9853026437657401214029510,
    color 0x7239898540584647667039a937130457918843a75612126013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 3104] treecertify1042_3104 (by decide +kernel)

private def treecertify1042_3136 (α : Type) (reject color : Nat → α)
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
    color 0x70446a837875a9835359619273668504a272a5195110421624830,
    color 0x378955a260a7825939074124765a6803975174836541621014320,
    color 0x80293a8563427a6879574691394184590712a546a710236124530,
    color 0x198749682a4407397a52a894674a8835617a17295603612012340,
    color 0x3a882a923164377a651057485466470853a573689610212452310,
    color 0x98a62a3345775a1739898625746438069a7a86735601421014320,
    color 0x353421028798a6673a9745765890589374694a656710212452310,
    share 0x575037b644959b2a489a733246b24953680ba983a810121321570 (packedPaletteRows 0 0x0),
    color 0x4959a6a2770582a3610895285460735489aa94735631621014320,
    color 0x7034937a6a68245a89872665127806a5471497515612353013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3136 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 3136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 3136] treecertify1042_3136 (by decide +kernel)

private def treecertify1042_3200 (α : Type) (reject color : Nat → α)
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
    color 0x78a39960458338a5710a59427566530a948a93175621421041320,
    color 0xa45081338876a956472607182a5939486a0356457312321051420,
    color 0x83462a826a743915694960a8789153948a7437565901212072410,
    color 0x5a820373905691831646714a7644695a870945a77912832082510,
    color 0x6a81293763a20594827825257644735a869835a65601471041320,
    color 0x54904a537903656a8852676a8747613489023897a712412012350,
    color 0x57a1489366356524a960714736828754a9382571a301421027560,
    color 0x68a572698a073579a09286a748240935687745635613141041320,
    color 0x5a465860a874153987095a634253870924646a199721231036850]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3200 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 3200]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 3200] treecertify1042_3200 (by decide +kernel)

private def treecertify1042_3328 (α : Type) (reject color : Nat → α)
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
    color 0xa582382343798a6947143975745a1058794a16459a10202152830,
    color 0x64782329514506a189429587957a829475678a695603131012430,
    color 0x5986545a3327a9268a1897156457348619aa47360710202124350,
    color 0xa34768347178059135a897295464579a38668a395602121014320,
    color 0x78926328448976573531769534a0768154964591a610202152830,
    color 0x89a48324770567932705682459608679354a94685613121014320,
    color 0x8375665692747a94324a71a674105413869428939810502125370,
    color 0x76543a80829532867a90758793690516748259845614132021430]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 3328] treecertify1042_3328 (by decide +kernel)

private def treecertify1042_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x45a8960369a523678327955781a8a319048a7169645701202124630 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6146] treecertify1042_6146 (by decide +kernel)

private def treecertify1042_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x5796243839a708675a3219405867a961806257825a9651134014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6148] treecertify1042_6148 (by decide +kernel)

private def treecertify1042_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x677a038549369241824937589165468506a317369a7a01202125340 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6152] treecertify1042_6152 (by decide +kernel)

private def treecertify1042_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0xa83772492395867545134a3679a163146079854968a650212012430 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6160] treecertify1042_6160 (by decide +kernel)

private def treecertify1042_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x0674a025278348371563629a79576a53a896413a819891402142370 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6176] treecertify1042_6176 (by decide +kernel)

private def treecertify1042_6208 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2837697a834550972693a08754a9280435a7899584a561121014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6208 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6208]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6208] treecertify1042_6208 (by decide +kernel)

private def treecertify1042_6272 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x3896470557a24932378a79364546180a96471865481801202126a30 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6272 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6272]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6272] treecertify1042_6272 (by decide +kernel)

private def treecertify1042_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x833a79a84591503176854086a7524604a6983569437562121014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6400] treecertify1042_6400 (by decide +kernel)

private def treecertify1042_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x49a85392a77069326387046858a7255380619737548651124014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 6656] treecertify1042_6656 (by decide +kernel)

private def treecertify1042_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6925987a541780691253a0498826a504a7836548369563121014320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 1042, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 1042, 7168] treecertify1042_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify1042 : Classical.choose (branch_form_goal 0 4 [524, 592, 1042]) := by
  apply from_cover_form_goal 0 3 [524, 592, 1042] [1092, 1216, 1284, 1312, 1344, 2068, 2084, 2096, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3076, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168] [10, 0, 26, 14, 0, 0, 30, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 1042] [1092, 1216, 1284, 1312, 1344, 2068, 2084, 2096, 2114, 2116, 2120, 2180, 2192, 2240, 2306, 2308, 2312, 2320, 2336, 2368, 2562, 2592, 2688, 2816, 3076, 3080, 3104, 3136, 3200, 3328, 6146, 6148, 6152, 6160, 6176, 6208, 6272, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 1092])).mp certify1042_1092 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 1216])).mp certify1042_1216 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 1284])).mp certify1042_1284 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 1312])).mp certify1042_1312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 1344])).mp certify1042_1344 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2068])).mp certify1042_2068 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2084])).mp certify1042_2084 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2096])).mp certify1042_2096 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2114])).mp certify1042_2114 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2116])).mp certify1042_2116 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2120])).mp certify1042_2120 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2180])).mp certify1042_2180 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2192])).mp certify1042_2192 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2240])).mp certify1042_2240 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2306])).mp certify1042_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2308])).mp certify1042_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2312])).mp certify1042_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2320])).mp certify1042_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2336])).mp certify1042_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2368])).mp certify1042_2368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2562])).mp certify1042_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2592])).mp certify1042_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2688])).mp certify1042_2688 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 2816])).mp certify1042_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 3076])).mp certify1042_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 3080])).mp certify1042_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 3104])).mp certify1042_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 3136])).mp certify1042_3136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 3200])).mp certify1042_3200 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 3328])).mp certify1042_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6146])).mp certify1042_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6148])).mp certify1042_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6152])).mp certify1042_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6160])).mp certify1042_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6176])).mp certify1042_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6208])).mp certify1042_6208 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6272])).mp certify1042_6272 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6400])).mp certify1042_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 6656])).mp certify1042_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 1042, 7168])).mp certify1042_7168 ht

private def treecertify2240_2306 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x085527aba4719648a76581943653604782942863183120193a250, (packedPaletteRows 16 0xac084e022e901140829802ca02e121708478241c1112085501448095b042d8116c04)) [(0x0352a2b8b55109a51743986498ab684a92046a857831261064230, (packedPaletteRows 17 0x178043a401d100e811128029014c482a220309058242c11060617024b80a3b0415810ac04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x510690a54b837a446781984b5a73648034a6208231251271350, color 0x52840869a947a543416297a80a358617769a886132102732540, exclude, exclude, color 0x34972616876872815499ba858654793053987b4051231031620, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0265ab7814475374b6148065b8a49785029952b75631231031240, (packedPaletteRows 11 0x5e020aa013402a98044a01a4055140a89054442a208f084)) [(0x0295642817475b7689148065a8976785029356975631231031240, (packedPaletteRows 14 0x274017820ac045d082a810540299405c882e2415108688224122e0617024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x093627b61a7512828704647b93157039a547356841258034120, color 0xb6807459454a672a13845249ab5967b235ba775106201231640, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0597436215a7b74982164085ba635a7406986a976821321091320, (packedPaletteRows 9 0x13a005a802d1016804930048a02442220847024)) [(0x0587374b167a8946a2164085a9525864079425976831231051230, (packedPaletteRows 12 0x9c105d20268417280891044808e2415108b8485c211e0909042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x01569338a84024571a568737a97265806a87198432121056430, exclude, color 0x813a8b64750775a437618456203458baab84596021321521370, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x03725668a87a9465775a413a856053825496848131204231670, color 0x046892359a85642837065ba42576809456ab878131231041230, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2195324b48057679b87614a675449607835837695b81321091320, (packedPaletteRows 11 0x16080b0109804ba4055020e600d220a8845c242e1095048)) [(0x2194436b95057856a26019a625430796845548677a81321081320, (packedPaletteRows 11 0x4e802e9015408b9404c80922215108b8485c212a0907024)), (0x2134a29946057679847615b675445607839837645981321081320, (packedPaletteRows 11 0x16080b0115500ba041cc02a2815120a88854422a2097048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x9b4a24631805767817694a75934542a7890a79688631231051230, (packedPaletteRows 15 0x5d402e9017440ba085d022e8095402298024881240411402890541096048b014)) [(0x4b5762931a05786518a0699a834206a9875a98677631231081230, (packedPaletteRows 17 0x9a004c084e02130097500ba405d102e8217408ba025d0096500b20268844c122a0845024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x423858aa477561874990a7263965a715938691855602132032140,
    color 0x5479807195638865a47a15434a503867492364a8a021201231650,
    color 0x0a48357179984472a89183659a378394a503647a5621251031420,
    color 0x387790869596743645168256a4320457a93a53490812101235760,
    color 0x3857a265a4794387489562261841764895064983a901213036720,
    color 0x4a38047296376651a8792583978a58061597a5a65612142032140,
    color 0x0a3468719631057989624a472589854a61074a935621253034120,
    color 0x07a58964650593a2246a57a327837156980487a99611234034120,
    color 0x81798a58740359744065189437603a67529625975621231031240,
    color 0x64978055a8784359a7213698a87390a5962476544012301216530,
    color 0x05379a618463448927a410937945838a056869a75621251031240,
    color 0x766304982a37a5981328915a456a5083976938574012102562310,
    color 0x047349a98613065728964a87a2638657a90a59785621254034120,
    color 0x6a9207a268796574418573894235709a86232619a018401512640,
    color 0x03649278510756983894a22786949756810a48365611253034120,
    color 0x06855246a4063a28248951497a59a364850359677811231039620,
    color 0x786541980579472580164aa36844a20786524a6756312310a1230,
    color 0x18742464a8a396592783701439684257689953865601251031240,
    color 0x20374a0845075643a996812758a756319805981aa812342172340,
    color 0x6497258195784382a917a6a3765453069788a4655601231031420,
    color 0x208749158a975a68654723a4536361074987691a0812302362150,
    color 0x13a726a80652547880941637594782059a39867556412a1031240,
    color 0x653289140572967a1a746872a6456397840a83658741321051320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2306 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2306]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2306] treecertify2240_2306 (by decide +kernel)

private def treecertify2240_2308 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x2489631a98b287a164097a32846b73b7a961a7685630142023140, (packedPaletteRows 9 0xf8204a404cc02a500f220b8212b0815820ac08)) [(0x2459731a95b286a1b40ba63884ba6368a9518b525630142023140, (packedPaletteRows 16 0x2c1046021ea009480798054a01a440f14078903c441e210f102b8222b081d820ac08))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x36b278a8759a643a17a23484ba5785247b46505120106462130, color 0x478167254a496ab540b2a687582b871591b6756320136032140, color 0x7a53828ba647a42b54b3671645b5617a2798508110203613240, exclude, color 0x988a3529a75867464725335a94467158527690a110302462130, color 0x944a853276183690a126586a34265948691a4b5520131042930, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x967b28aab97a61454859368697553827134281ba0520104143260, (packedPaletteRows 10 0xf004d480b9801c808e204b08488243c109d820ec02)) [(0x8095b24ab926a1453ba82676894654871453a1b99420103163520, (packedPaletteRows 15 0x1e041f01118027a045cc016501712038883c420e1215084282424049d8206c02))] [exclude, color 0x09638ba6584a751137086b654a3029273a49556245128023410, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x53847a695b8a5a428769361ab53691174635b06220108143520, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x983724a436a677a95806295364ab31578645869ab510212014830, (packedPaletteRows 12 0x3d004e0222900f420398024a00a2405102a8222c109e0603024)) [(0x0737895436540b524323ba5919a73a57810982a76a14212017430, (packedPaletteRows 11 0x5e0822a01722099014448222211108a8422c12160855024)), (0x527404a4368969368560725a37895157043a3748b918212017460, (packedPaletteRows 9 0xba006c08150826440710838245410a60603024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, color 0x7635464378162452a9857a8795956a808924359013212013670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x57b72baa894a59435736512a69784761913984b70820103132450, (packedPaletteRows 11 0x5e80270405300b9405c881a2105102a8424411220491014)) [(0x56378a513945324b69964157a27796b38b3816a20810204241350, (packedPaletteRows 15 0x2e082702178026a203d0122601720288a04448222117102184224108a0493012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, color 0x5946a3749378236747835a2963148284519a608110205251470, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x01b4769a362409578b83b167b1839764049835765628152023410, (packedPaletteRows 11 0x5e802a900f300a9405c809e2209102884854210a0853030)) [(0xab680843a9869945a117582b16549ba2079453b65635123023410, (packedPaletteRows 15 0x16021f0057500ba1015021e804d28069103c80822809084882424111e0853030)), (0x798a04638b46a6b5711758a2795b2789028a93765635123023410, (packedPaletteRows 9 0x134809a205d01226001140482224109a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x435827719978219368b6564505b689658b932a7103212654310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3287435a94b4969b045ab79876576582915862735610213013240, (packedPaletteRows 13 0x13808aa405d102260112808910244812210f084b8245c112e084d030)) [(0x364785a938b46a2704a9767894a27695815862735610213013240, (packedPaletteRows 11 0x5d101a810540449402488222811120b8245c112e0855024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x473a8b948a2327a02a73b5794881a5949b47865130192024130, exclude, color 0x4737486b408b82a0a379567aa576b8189a57b56213251013420, exclude, exclude, color 0x38742676594aa9804359668a9515a6285938a56210213013240, exclude, exclude, exclude, color 0x4580a39618543752986b4a6b89b34a65b692a6a121302421380, exclude, exclude, color 0x34709b849a5892503ba658291a50b8b835a4956214213013420, exclude, exclude, color 0x427b6837b0865103297a528907b698385971656913251013420, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x2417865582a278359a0a72163798693a8456a4586510431031420,
    color 0x8259a9568704774a18a7129536543a8963274a685610132032410,
    color 0x8744259a280671387451792a9153a985297352485660136032410,
    color 0x46a937484675928705189627368a97643392a5475610125023410,
    color 0x1386497a7959362a5a168489a3424678047251697605231041230,
    color 0x47353549a7a68271690826458a9756459a728a795610132024130,
    color 0x95347096954137a88a26733645707a865a5872692011202645130,
    color 0x608927643a181635431957975a8a3652854978627510204234610,
    color 0x237a9486a688319409275a954677a935868572935610142032140,
    color 0x756aa329a8428247913897265286a86495a374650610103453120,
    color 0x48671a5264a49835a60297549a746851a79218365630182032140,
    color 0x527983a67848137a19214695456965748a8932570610302542310,
    color 0x37744369850a72569889a7a29158479a5692a5435610123023410,
    color 0x23569617284a5574897a6367983385964a4537820810102432510,
    color 0x08177693a5aa21842530796478989607a9a231785643162023140,
    color 0x3748546569a768a291584384a73a36897296315a0510201231640,
    color 0xa96754a904775184126a89837159378a5345a9675620132032410,
    color 0x2673435346058591479a725664a97a974388a694871021201a350,
    color 0x235a08434695a79a83806752754a97014641927a4716212016950,
    color 0x796aa392180578523648a95682436987594a51674810321051320,
    color 0x7435a326578a494808279a2315796a573478a9655610218013420,
    color 0x1709a368a54682978936a172a199847a02a438675643126023410,
    color 0x249161370573a65869a48756734726895a5982614780231051230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2308 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2308]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2308] treecertify2240_2308 (by decide +kernel)

private def treecertify2240_2312 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x075181553238494a764720816ba26437059b6a75a8321680b2310, (packedPaletteRows 11 0x4e081ea0134207a044c8822241110248485c10920254c20)) [(0xb977451629048351a619a057ab62039a746867525642135032410, (packedPaletteRows 13 0x7820bc085e012688134209a0445009a501504888094308218206c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x5401b92ab6309418aa6519b89a724960b845208332145652310, color 0x4159678b239b783b97861a7620459763628a956032158032410, exclude, color 0x02561a3486a4b954693b18ab57349a6018b5ab8932121063520, exclude, exclude, color 0x7235a429746b8590896b13154ab89032867b556142136032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x065b81654a7309a7a785911983624895024789534832147032610, (packedPaletteRows 15 0x56041a900d4406a103500ae600b280290144482a221501428095b042d8096c02)) [(0x0b5a62791457a18946387589437405829246953a7831216036210, (packedPaletteRows 16 0xbe0006042ea017480ba205d082e8217408ba025d00aa500520248882c12120614c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x08647b7123b6624210ab7a9797486053b37a6b8132481a31420, color 0x5801949b8b35651461a58a4676489224a689b08332105264310, exclude, exclude, color 0x812b354a7879890472b564375b894a297843564031512092310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x036785a295476a4239164085b6575a340695b4a79812321071320, (packedPaletteRows 15 0x560822a017408898034a01a405114088900c44222091102184824122a060f024)) [(0x078768ba4643054b323627b815b95648710b49852813212016430, (packedPaletteRows 14 0x27008f4807a103d0226809528059102c481a204709098424c11260493014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x95618325b3708327ba5164656034785979a64a5012421461320, exclude, color 0x0874ab926924b38154086a97768340a9396b7b8612321071320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x04247816abb7a18965951087ab889204a3758b425632135032410, (packedPaletteRows 9 0x138104a8025201e600f104684834212e0893012)) [(0x02a4b7295b8463897575108268919704a47b18595631235031420, (packedPaletteRows 13 0x15a002a0454c0265015220a9015c502e2417110b8822440861091044)), (0x0a7418bb599b4379858520a161829804b4872a595632135032410, (packedPaletteRows 8 0xaa2055081a810940219803ca00a108d048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x39419854673647a158a79a65872465657249306202103532410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x048461992ab70a781417863b625a8439078635425632157032410, (packedPaletteRows 10 0x2b041348069805c502a240d10498485c112e0855030)) [(0x673519bb2853029a738a144560a843759931a785a802421451320, (packedPaletteRows 12 0x6d0036081b008d8027a403d02264051110b8485c21260851030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x4628075849b6735643829a470625981493b4680172103932170, exclude, exclude, exclude, exclude, exclude, color 0x96a427b8571067a0314ab457064839849b5a220151262495710, color 0xa1932a9b7574836294a4565b60a497923b4a606601312472310, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x0427ab9785650ba515329689a96a43b70347b69a5813241013720, (packedPaletteRows 10 0x2700894806a2025020a440720268245c0c260483012)) [(0x02679427931b8a45463082b848567409a34586715813251013720, (packedPaletteRows 10 0x1e9005408998034a01a4413140a8904c44262051024)), (0x06971948a25b776345386ab89a650b8922475b693812313052710, (packedPaletteRows 15 0x4e800302158046a8025041a81054028940544112120b048a822240c1e0489014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x08731457aa6765925b084b5465207a742685118432131062730, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x6592807a69938857647416234a630257498385a90712101432560,
    color 0x413a5846a739789516207153965728a46784256a5602183032410,
    color 0x413a5a19287568749596a168920946a3838729455602137032410,
    color 0x95386074653a8894641597a747046895227894530512103236810,
    color 0x3a1748662592638110478545658634a798a7341695027210a4320,
    color 0x31546914670859746a7920a18a7a0742936837455622135032410,
    color 0x06342499873705a8781543a9549576820872569a5611263034210,
    color 0x073a6a549802519746985a86a39526780a8264575711234034210,
    color 0x083762786949845775a091315a429503849528765612136032410,
    color 0x6a45706a7229859483318a9296580593a67374650812401351420,
    color 0x0394a278a14587842925709a697947038378a5915611235031420,
    color 0x038469176a4a0a749829875163a7429609852a765612135032410,
    color 0x508468a426374a8319a7567a52740965893675820612103532410,
    color 0x8642308973a8157421375652307428539639a5787a19406562410,
    color 0x629a230a17715839589a2745637a8954089754367001412452310,
    color 0x70a424563694a89793a65165a059847625937a488611203235410,
    color 0x079486874507a365a8265136723479a80859a4675612135032410,
    color 0x60273507a502aa4387859126481564897107a4639812343165720,
    color 0x936428714a45085729792a86a67a698413a194655601235031420,
    color 0x75879244866403862517592a813987a46a4316585601235031420,
    color 0x30978106a42744a9469a13581a567902874563920812353256710,
    color 0x93a162493706781510a87986a0857a942752a9465642153032410,
    color 0xa82973257358649369a471456136098759573a125701402162340]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2312 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2312]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2312] treecertify2240_2312 (by decide +kernel)

private def treecertify2240_2320 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x536a6b4b46095735ba91242479b8723946b4a1631820171072650, (packedPaletteRows 14 0x1701074803a201d022280952802884444122108104498184409220293012)) [(0xb15473536767b539689241248a90a4958278a15ba820131024530, (packedPaletteRows 15 0x5f002f0417808bc0224c01a280f12078843c40a6120504808223410a20252c20)), (0x412269a7b9064834b7b561978153a754892a32795650136032410, (packedPaletteRows 16 0x8c104e022a8045280891034481a204f090982404112a0851030b80a5404898114c04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x91242a9b67057a346497758143675489a84953625780312082310, (packedPaletteRows 13 0x3c009c040d20068417280b8485c2102088d03088095b022d8096c02)) [(0xa21b1b99640577364715568243795b8468b453696580321081320, (packedPaletteRows 11 0x17002b0115804ac0115200a840310208224404a58082c02)), (0x0768b25a579a8647294115342370184955489a764823106163720, (packedPaletteRows 15 0x5d402e601528098a05c482e2117104b88114240e109304858215b022d8096c02))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, color 0x3584759b6a6869a725186a910916748b5427927140232015430, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x6275063436985a95823974b3a871479506859462871a2120135a0, (packedPaletteRows 12 0x6c0425202e810f30049403c881e405710898240c090e0287012)) [(0x59273b9a368417324a6a71b487906728a944a6791810231046230, (packedPaletteRows 12 0x5d002e0817010b8049a4035040a405114038845c12020891042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x3586a564b082973264b81a8946246857a9456b5120131094230, color 0x5737b9a34463832b425196498b64807396274b8110282061750, exclude, color 0x76a88435749a475018695a782a4067858956756123123023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x4829a27b75064654811b879a18575489232a46755630136032410, (packedPaletteRows 12 0x9a044500aa6005280a8a05448262115104b8424c1202088d030)) [(0x4a961588b7349258375169b7628065748687a3547b30121046320, (packedPaletteRows 16 0x4d001608130115500aa4055100a8415410aa044ca0264043120b8840c40ae0901044))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x70426369545852a5a3b36457a9b047ba397129b110262743160, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x56b71a2874234431ab39a2a9606439a5774536b19820151057420, (packedPaletteRows 9 0x17a006a4035081a821128078811c24221081044)) [(0x52349a667a0841a6b77428456b603875aa8b72568710312512340, (packedPaletteRows 15 0x5e0126a01330039101c80a6281312098844c41262057084b8225410860497014)), (0xb49423876a1708617908b4564a054863731a57866a25321015320, (packedPaletteRows 13 0x13a008c105e012f00494804a014ca00e4045120a88254112a0495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x42a7ba8964187824397a65b390375b498784b9a15610251013420, (packedPaletteRows 12 0xad0015400a820540899405c502e240d10838483412020887012)) [(0xab7829641a05735a68b7956845034786917a43658621321051320, (packedPaletteRows 13 0x13808ac025d40129017440ba045d012e804722008a01442121213048))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x32843a759045b28983aa5b287a895b1893ba556410271013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x4b74853187289a96795286037594687864b9156610251013420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x42138a4547a867a3688712975230365874a69a436510251031420,
    color 0x41267a8752064938a78361a8917948a573a749825620193032410,
    color 0x621a4655a30373897278645464953786a8376a459710212045310,
    color 0x247853a956a684973a76681970987a42573245985610123023410,
    color 0x814a673294572658486a952a45036874937a84656a01321051320,
    color 0x3289137756a4894716619582a9505648927795635640123023410,
    color 0x72534979a5832876687a3645704618a355216893a910142035170,
    color 0x675a864408a312792165a43199307568449a62785810232934710,
    color 0x23596475048781a989a663a7594856a37a7284955610132032410,
    color 0xa35279a4a798427495862a3956a01789563463756510614013720,
    color 0x4539a8193a06482156198a78a3575489363489755620126023410,
    color 0x597a2763590844328186a745668a34795a6459329710212085310,
    color 0x8239a6818a0572a9746565a245039786a97153684671321051320,
    color 0x823929643565447357969a61803876954764853aa510712082310,
    color 0x476389a1280295730468528649065374a78a9465a631521071320,
    color 0x398456a6074418927a539821565094872a6427392a10213536410,
    color 0x82a635790572a9867614678249435687a31a79684910321081320,
    color 0x269885434760953a67a7684a863071358949a2737910212314560,
    color 0x1638a258970572486354a762a84304856957a4684a71321061320,
    color 0x266503934797678a32856985aa9175340579a8434314212015760,
    color 0x4874692973a642853a89235780538a947891a3765610216013420,
    color 0x2814a4a9a79745688671921360936842a6a947835630127023410,
    color 0x4964816a0573697a8a459582450397846a4153697a21321051320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2320 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2320]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2320] treecertify2240_2320 (by decide +kernel)

private def treecertify2240_2336 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0259a875a874947a6710938436a3692708ab64181831251036250, (packedPaletteRows 14 0xa8405402491054409a120f04838223c10920609024b8095b04158112c04)) [(0x015b7458b49a8597372064a4763463950ba682b92831212036510, (packedPaletteRows 16 0xac040d2006810d402b98044a01e281510878823c40a21211084982424110e060cc04))] [exclude, exclude, exclude, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x06584992b3b0731798454167a678345048b2628132152056310, exclude, exclude, exclude, exclude, exclude, color 0x0652a9617a5b924154793749637549b0b741a48331261037260, exclude, color 0x3605499161a065a57a948327a786453079a6180241231734620, exclude, color 0x5a98651470786027489a7136480765b33597660241312324510, exclude, color 0x7545376a865970b482a243b7ba27504686a4168123131042530, exclude, exclude, exclude, exclude],
    shareMany (0x387414696505723b68a017b673450297864a82654715231081230, (packedPaletteRows 12 0xbc044d20228411408994014881e4057108a8814c242e0915042)) [(0x048795bb8a12667936a751a4687250378a952a987812301315260, (packedPaletteRows 15 0x560212a0094804a20250812820940469102c80a62117090284254120e0607012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x0347457a6578b281560848457b68407962b47a8213231016230, exclude, color 0x02875b69a940b3967585468aa589b76075a8448312323075120, color 0x09a7786abbb8515698734567260a78938639a78512301316250, exclude, exclude, exclude, color 0x06742a487058b753964a426b46b81570b634838112323076120, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xa658749897150b7a240618361a808562745862799031234234510, (packedPaletteRows 9 0x15810ac0135201a840b30059103c422e0617024)) [(0xb085984761150a296a12973947845a6805896a742031232734510, (packedPaletteRows 13 0x17a006c085e022f00554208940548826280d1109882242106090d030))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x76085741aa788a62190679a34636829538b9ab6102b31231870, exclude, exclude, exclude, exclude, color 0x49656864778037205a7b6a719bb296518245980131234534270, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x08a757864141b72b15b48a9a836507a49b4a59722831232035710, (packedPaletteRows 12 0xad0006042f004d4808a10450122804d28058843424120907024)) [(0x0b877266855109a22653184a6a568b740347a5891831241043720, (packedPaletteRows 13 0x15804ba805d10268417410ba014c880e405508458245411260495014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x2938146429057a6479688672464a078355987364b715321081320, (packedPaletteRows 8 0x9a204d08268113404a9102c8086204f030)) [(0x4068745a8995056a8652b57a336921a802a139641031214234950, (packedPaletteRows 14 0x2f0115480ba043cc01a500f14078885c421e208f102a8485c120e0491012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x7280a65813728456439a3b584068a13564357b5121407376120, exclude, exclude, exclude, exclude, exclude, color 0x2a831ab057b6786745b7247ab04835348516967415321081320, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x9a356078944286537145693a749048671a3769a22012502137850,
    color 0x6430867892a207a59503a82975848569737568915012143143620,
    color 0x478a5085a62373919315467590a269458896245a6012103438210,
    color 0x6259867a73890784305a4938704a3821737425a85012165143260,
    color 0x52739481875a648691a578a946035978494153674a02321061320,
    color 0x60359a217958029784175aa82463746a950958a67041231634920,
    color 0x73654962598a08940175581a6032569a8a9427566012134734210,
    color 0x418629863a08739704a6a9367035798a27a495636051214234510,
    color 0x8a76338569095803179a7a4522906a84545698a25012143243610,
    color 0x09754028a938925a982167a736456783a94465736a13201471520,
    color 0x3a98745a1759028a893246167a3569a37475396a6001214234510,
    color 0x603a2768919a158971286a546a860374942379850913402452310,
    color 0x7504627a9116027595783a148863945a053a68729041232834610,
    color 0x5097845354a8967631942a6746970a2584398a520412103263510,
    color 0x6748942159079a03a586a5167840765292987a645031213634210,
    color 0x6348a9760a88723740597a564908247a6296a4385411213036210,
    color 0x6287624a057a934a601858724903a684531894677415321081320,
    color 0x70a736548691a84956a471649822530a479539720812301215360,
    color 0x087a6499a1160596a51748273587865204658a728031234234610,
    color 0x60374a581494158176592a98a25709834a4397680812306267310,
    color 0x1809247856960738957665a98530617283675812a041234234190,
    color 0xa497219653075a4a085625168072586938965a726031214834710,
    color 0x89346625057297786014a67244039786554831699715321081320]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2336 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2336]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2336] treecertify2240_2336 (by decide +kernel)

private def treecertify2240_2562 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x0a7153984b4762856434609797b8a673018b1a855623125023140, (packedPaletteRows 12 0x9c0445202a84154109a040cc01e5017102684224122e0857012)) [(0x02ab5987b464a1879447309534a6993a02b852ba5613215013240, (packedPaletteRows 12 0xbc803510228057300794054882e2417108784234111a0851012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x520759697764831b6364059a483289724b83798102185325160, exclude, color 0x0a63b774a460871b48365b28a526b8a0325a956154123023410, exclude, color 0x54379aa67573142967845843676314922a48308101205256170, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x025bb4a8a44758134805aa832b18703b91a5256723175032140, exclude, exclude, exclude, exclude],
    shareMany (0x0276598846a8054627375219ba31674a9309a1684813245031620, (packedPaletteRows 5 0x741079405c42221097048)) [(0x3ba2759687490147680836928a57064a895943675615213013420, (packedPaletteRows 12 0x2a805d202e8817420ba085d012e8045300a91014421e0883024)), (0x026a587795860547869634a24393759841014258b813212013560, (packedPaletteRows 15 0x5640270215500a98034a02a2815120a88454412a204f09038424412260613012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x0176859b6a70645877981ba885a936202619a48323121023670, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb3420b5627756957618a43a294b04a95387547a11763121034520, (packedPaletteRows 14 0x270415808bc021d02264405120888844241a108f04808224c0c020291012)) [(0x01b97b6734864649853081a581b485360b7248965623152023410, (packedPaletteRows 11 0x4e402b010f480aa044cc01e501311098844c412a0905042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x0389864ab74098ba46783a2738249b6a7026a56117321021430, exclude, exclude, exclude, exclude, color 0x8a4325637535761162ab78a620675849518a77a042131042530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x06715a4b568394a23620789478a5746a039a87542813212036510, (packedPaletteRows 12 0x9c045d201a810d402b9403c88062117090b8424411160495012)) [(0x0a9354719473a6b94628b78451bb76039455b24a2813212065310, (packedPaletteRows 11 0x6042f00954807a2045022a808d22038905c411e090f042)), (0x0b5853764a9a0289167285a42b8375a9b40784194813241017320, (packedPaletteRows 12 0xac043520268817410ba012ca00a441110438424c120e0887024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x59683b841722168b3a4659a6395092476584158b7802301514230, (packedPaletteRows 9 0x134809a20550226804d28088845c212a0907030)) [(0x36826a34057987a514807656a3470496825b246a4a17231081230, (packedPaletteRows 12 0x3c102e0226841740229804c882e2043090a8425c10a60603012)), (0x5941982b34523a84b67a917463b67824a93a1b640802101367250, (packedPaletteRows 13 0xb8205c082e022688174109a044d009e211109038215c0c1a0497014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x9a453675261586a61492b94a6a495b288519bb8032131024530, color 0x486bb43960a940715963258aa02465b32b64856135129023410, color 0x574536791856726a149a4862694857209146787032131024530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x06a580385742771392348916967582596a187465a712304145230,
    color 0x045a69382667093174378146546898374501a7397922151058260,
    color 0x97a8463387058523174015a6796234067a9a29376516125024310,
    color 0x5106729a47784936a58931345a92673908a8a1344902151382750,
    color 0x04a9864a8775972a6930548473a3217905a29a675613126023140,
    color 0x5a34a8586753896126174a6423770465829174a89702131024530,
    color 0x842641793576075930a586298a505734829a98475613126023410,
    color 0x785102569a7249634a3657637a856087219a49610832104145230,
    color 0x5308786962943582971346a4865269074a57a4380912103457210,
    color 0x86a20866594253597a9731a879a38540987264650a12301471230,
    color 0x046379aa678564529128759a938479032767a8935612145023140,
    color 0xa08298667a4535639192a7845463460978579a860813102452310,
    color 0x0684587754530a395186a794a37174a3280619a33922196026150,
    color 0x0745842a35387673219684952a682a069576591a7a13401612340,
    color 0xa07083a26929183539a457647954597a628546718712301514230,
    color 0x744095165679837231845a26a818a06495267a39a015203234710,
    color 0x0865346934753741971038745698639702419486a922151086250,
    color 0x41924676351758796a35809178a36297856a58975603241013240,
    color 0x90725a64595876472936218534687106934a68490813205431720,
    color 0x184743536725653a682941679a89640572887196a902131024530,
    color 0x95a60178494a9265073268746a836785094584692813212037510,
    color 0x1349536795858763864a212487679265a406a147a702131042530,
    color 0xa25793a46908a2547036899153a0918547a16a755643216013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2562 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2562]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2562] treecertify2240_2562 (by decide +kernel)

private def treecertify2240_2592 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x032750995a89162a56a874b462317846a93a86794813205735120, (packedPaletteRows 9 0x178080c025d021e240f1081842441206048b012)) [(0x048a5216a4173b64378b5254368765089142784a9813262075130, (packedPaletteRows 10 0x2b2001810ba1054c02a2815120a88454410e120f024)), (0x024754b35a13096a8792b46473856819470b597aa813262065130, (packedPaletteRows 10 0xa840f30049402480a22207090b821440c160291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x759098a3534746526a37863748850a46716540412a102162530, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x072456bb39a4818969208a37b2593a05b8b5a7635614216013420, (packedPaletteRows 14 0xf01118027a403d101e840f410890154501220891026848541226088d030)) [(0x09a73413b88796a5458097283ba18709ab719a635624126023140, (packedPaletteRows 14 0x2f004d4209a043cc00e501720268903c421212070848821340c060497012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa9330983a2545818159172680a967249a857365742105723410, exclude, exclude, exclude, exclude, exclude, color 0x5a08494526278357286ab297b83ab165673549a101304614320, exclude, exclude, exclude, exclude, exclude, color 0x0159953a682976a3071398157340a983a764556424126023410, exclude, exclude, exclude, exclude],
    shareMany (0x0496417b58a3087a17859679535a8672028953645623124024310, (packedPaletteRows 10 0x1aa00948069805ca01a2117090384254122a0843030)) [(0x0a6b58943a5b095116947886a274398a03467a957823125024310, (packedPaletteRows 11 0x5e4006821730049405c482e2217108b8825c408e0845024)), (0x012950739863ab788653794b8a781642b54b16727823105625130, (packedPaletteRows 14 0x2720018041a10550126601314048844c41262055084682454092a0291012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, color 0x308536b8452446a7a423827a647058918ab75a7112603513620, exclude, exclude, color 0x49760a6a42788495861933560983745232497a0127501521460, exclude, exclude, exclude, color 0x083b97469a9861452a7a89693075a8784351956212364014320, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x136076b758278b819ab7481958045ab36a4b73685625312024310, (packedPaletteRows 13 0x15802aa0134a02a40411400888244226120f08428214c0c260293012)) [(0x829b542a7b1306874a627ab8609634758345a68b5613251014320, (packedPaletteRows 14 0x2f200f8080c0255200a811330099404c80ae2817120b8825421060841014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, color 0x049b2a2b67a0a7938a56287b8a3476b07643b56113421031420, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x18746619057b932560479a714503a7869374596ba624312052310, (packedPaletteRows 13 0x138088a4045082282114088a011c80ae240910428484c12160485012)) [(0x3281ab34ab0476071968958b660a874b2786b5935642153023410, (packedPaletteRows 13 0x138082a2015020a804330089403c8086240310878815c242a090f042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x493964b057a76ab942b6a450347896b91736576125321051320, exclude, color 0x42381b7576986915bb98246035978a58193679b075321061320, exclude, exclude, exclude, exclude, color 0x098a3547b9ba14397a828754507a92a78132b56142153023140, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0285647a7989035a79a2689a65243195a7073a546512138034120,
    color 0x30a908787572a6412635491962459a681a4583975842103193a20,
    color 0x2344097a689a5758081a56978678390248a26437561312a024310,
    color 0x90a438537662784a75467864520965418563a289a512103193270,
    color 0x0473a89a38964568107923a787293408a89276a35614126023410,
    color 0x621a7831a8576a5872648a91440365789324596a9509312042310,
    color 0x0139541a9548676a69a7818273528504793728955634126023410,
    color 0x62503144a3749857a96398762890a546274895611032101625430,
    color 0x60a0957aa2594874329523678478139a61956a788532105163a20,
    color 0x604085993587278a3a948627a69a9416537473655312108674120,
    color 0xa44503987a25491618973a37a183896426923a757502105823410,
    color 0x293860a9a74756397162545460a478159572138aa018302512360,
    color 0x076938a8597401958176a21654527698029674855634123023410,
    color 0x8630a3575a9724249786a92854701985363879455012106463120,
    color 0x5396027495485a3478622683708a97561a7485697911204613520,
    color 0x304675a65798a12138479684178905426a4682390a19203236510,
    color 0x7aa06967254815187936462185407869263958740932103423510,
    color 0x9552084a1903576a3741896473886295a40a26954813261071230,
    color 0x25a30796a5746968038a92873259470a549175865614216013420,
    color 0x758a0363a7097428564987843276198a0641925a9813215056230,
    color 0x426743aa57819268916718a679570463837895245601352024310,
    color 0x1789a4860573a89624a77a61454367890a8493656925312052310,
    color 0xa1367379290854071869952a860895a7278a65435642153023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2592 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2592]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2592] treecertify2240_2592 (by decide +kernel)

private def treecertify2240_2816 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  branch [
    shareMany (0x5b842354a7363a25160987749a8274890b3976b40810251371250, (packedPaletteRows 15 0x2e022ea0174806a105d042e810d220890124501224031101848541126084d024)) [(0x52ba51849088341b67945234726763194a0496780810235635120, (packedPaletteRows 14 0x2aa01728089105c80a62815110a8843c412a204d09078424c121a060f024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, color 0x5945a6104113846369842847b37386907698568210275375140, exclude, exclude, exclude, color 0x5b129513a379447953224b797639b41063b7a38010265465120, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x03821962780b54764397b8a8b54695b1017568325624153032140, (packedPaletteRows 14 0x2f04158087a201d082a8111280b9100c80ae240510848483c121a088d014)) [(0x091287a2450857a1a8175b673a9398740b3475825624135032410, (packedPaletteRows 16 0xac085e00a690134209a083502268051220b90114422e204d048b8211c092a0295012))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x3657b437098985b6167052b35a0496b1887215492514232017430, (packedPaletteRows 13 0x7820ac0235102a808d402991044809e210f104a84254112a0495014)) [(0x569257a11878342aa629b7b83470b8593347a6980810246346520, (packedPaletteRows 13 0xb820ac082e009a900f28089100c500a2107102b8240c11060855014))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0xa1b943705a97841046b5b4296058a76b7859178826121026940, color 0x7837b49a2059a0819a22a840a589b3925834756134157023410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0xb97142ab057a2b4348656972435604879543a9678716321051320, (packedPaletteRows 13 0x15820bc045e012f00454809a204d081e500b202a8900c40aa0615024)) [(0x23a057291a767832b8a94879b9043b8a785b7a945614321014320, (packedPaletteRows 13 0x58089c0235082680874026910448082280d12008880c109a060d024))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, color 0x01987586403765b8961a9317374980489265756224136032410, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude],
    shareMany (0x079b839545028aa7328b65b7818456970836a9755614213013420, (packedPaletteRows 12 0xac083d202a8205220b8a034422e2097102a8483412120855014)) [(0x09b366baa50792283975852a61745986043a58765614213013420, (packedPaletteRows 9 0x134408a044d009a500f220b9013c482a0889042))] [reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, reject 0, exclude, exclude, exclude, color 0x09a8376750486839765a79176548a0834796556214213013420, exclude, exclude, exclude, exclude, exclude, exclude, color 0x0737a93b4a4b2176049935678560736532b1a56214251013240, exclude, exclude, exclude, exclude, color 0x096a5450278a762398596718457960738a96556314213013420, exclude, exclude, exclude, exclude],
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    reject 0,
    color 0x0a794827280359177956a26439a431a976086a945612138034120,
    color 0x0126675a47835a79a8952187319946a8093827565624135032410,
    color 0x74a27a58068351a662807989590324785832754a5614136032410,
    color 0x0a2372487909561898a3871a6683574a0435a6825614152032410,
    color 0x724893564a0a7405189662875a06478539835a675613129023410,
    color 0x291a77a4536471546289178946035978a8925a674508312062310,
    color 0x013654799487521a3890a4a289629a13086763a55684125023140,
    color 0x013384796905699857a127a1579256a808246a7356a4123023410,
    color 0x19423a0575913862704a75814306a9875a7259684886312052310,
    color 0x794a7983803312a625697868a2756384a70375640a10219519320,
    color 0x0338295846075861289564a746597a83062759a35614172032140,
    color 0x6578992507249381a26487456570348693a896452810312475310,
    color 0x02a8978936045a169a23275186845a79093762a85614153032410,
    color 0x578263249484750297534853a71049368638a974a910612312650,
    color 0x26a199a407825a074816697248054673a41875695433521071320,
    color 0x355726694417280839469685784a650972967a85a710213435210,
    color 0x398a87067971a6102a6878a15253098476a758495642136032410,
    color 0x2a50534798445738673952a913584976a10642787316212016450,
    color 0x326182a874a83957457096a85961659a897615825604132032140,
    color 0x56603347489279369a276874a7918534083a4275a815212015360,
    color 0x126357382408571aa862986154387a695a7956835604172023410,
    color 0xa327839a4702866012879563808457a938753a195614251013420,
    color 0xa983597206214780316917a560896a457256749a5643152023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_2816 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 2816]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 2816] treecertify2240_2816 (by decide +kernel)

private def treecertify2240_3074 (α : Type) (reject color : Nat → α)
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
    color 0x0a974066737433694a2357985a3984865a9715648912102125630,
    color 0x05386756478a49362a153097a493778354a749384921261081260,
    color 0x03586a2149a71632799758614654590368a263948971231054270,
    color 0x05876a3491a89632a18479946751570a4837953a3921262087160,
    color 0x469305883aa742840517967a23627a6409336a585619125023410,
    color 0x0278645593a13569457862a4675673084a99426a8931212017350,
    color 0x57810349854588361206297434976a746109859a29612320a7130,
    color 0x068854747539a42317308673568268930a553279a991241015240,
    color 0x5781094a486a3695864a173458927039a45952730961201371260,
    color 0x04853193850a37525681499467337246980249637961271081250,
    color 0x578605243526a1376406417994a787390253a948a982131085260,
    color 0x0a8853956437a238146741a9465465098a3967457912127026810,
    color 0x084328aa279a7187967965296587590463a634585641321014320,
    color 0x89451a86952505390986424a6787043896a36475a612312024310,
    color 0x795036a87483952761a4584835a208965a7a82695614231014230,
    color 0x439986a67405634702954a67a4910835697872a6a521312012340,
    color 0x0686937a96a1395485412a74a2527809463a47894952171082650,
    color 0x3572543956178a32977690a184a69694a5362a384801241016270,
    color 0x5a780a921549634781064285657758340a9964a76812312072310,
    color 0x76527984a7185826a35481942a638409756a36975601321014320,
    color 0x787901228a6a535a056347a49784658902a564793812313064210,
    color 0x6a78985474553a629671a8349a615349a70457922801232031560,
    color 0x835949a717a73298574061a43652607895a682494801231516230]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3074 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 3074]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 3074] treecertify2240_3074 (by decide +kernel)

private def treecertify2240_3076 (α : Type) (reject color : Nat → α)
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
    color 0x258303aa87027376584a953298a43765810674586514162024130,
    color 0x0249863a76749641859a503785946509832817565613127023140,
    color 0x468979a7a632823576a6824954654378198743a50210102154360,
    color 0x0297841834a9714a599158728a5409827637854a5635123023410,
    color 0x0393958a7484748748a0956794a7a8093251a3975612125023140,
    color 0x57103874a54645a1a83679261579a658037984658902123623410,
    color 0x93a48798947a5275830542165361960584768a49a411232061830,
    color 0x459078579a83137a96a25835647a6849368239a42011202436170,
    color 0x855429a49a67639514805a6a785316287a3267890720134134250,
    color 0x2470a673724a86150483928957a18507a359a1875693152023140,
    color 0x839078446754674289219586a63296a9853563749a10201513720,
    color 0x74834979a3a70194568015673150a4923623a8495625126023410,
    color 0x0754a5993a86069418876523715a38470349867a5612126023410,
    color 0x43672a0698586573a1783429354894a65986a4120310791412670,
    color 0x0173478a9662814985603a698579a8067735a1895642123023140,
    color 0xa9825045376649a7815a4347a9808695256831a97913201231640,
    color 0x08389387657a471579a0522793a1a9083953a1285642145023140,
    color 0x5790a64346a372781586195a649219374627586448102082197a0,
    color 0x5480573346a686437a73195282386741a29a14789610205215430,
    color 0x298461779a05337852a941826a46057481946587a453121086320,
    color 0xa65807496345927a0832762315773a05937896a55614218013420,
    color 0x9a6a92873401a23740516989625065847641537a7853121046320,
    color 0x109563a9a48659a7803a71726199450262a783655648123023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3076 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 3076]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 3076] treecertify2240_3076 (by decide +kernel)

private def treecertify2240_3080 (α : Type) (reject color : Nat → α)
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
    color 0x089396429167aa84573a10567584158a03953a985612426031420,
    color 0x0a1861948637063947954a3154a75a620246a3587982123028610,
    color 0x705863996a248849276382755457086193956471a012103153420,
    color 0x03176125948597489587a163a2540376993a5742a942138082510,
    color 0x8439054736986478051796637a798402323679485612125023410,
    color 0x238a4a9764495873672894456197635a0a3962755601812012340,
    color 0x32550a4a67649487630a975298a79564018482768711232015430,
    color 0x678a20726953174895861a3568094576343269870911402532410,
    color 0x5a87034449834761965a32896670293a423675a80911205265710,
    color 0x098538437504365157849239aa618537014a76936922164078120,
    color 0x875035a943486263943061a7583a4725019749a56912126075430,
    color 0x37a68319850648419717a036a950567282976a855642123023410,
    color 0x0682531a7996084a37793638a564a239043956727912147042510,
    color 0x7a8204368705a3678569329635638a740347516a4912141058720,
    color 0x5286095167a8341796a832428078395a1a4591373971246046520,
    color 0x80590636a57693743741584a82678495071845695412321921630,
    color 0x0a8624632735416937a45295465309a787394a611982191078620,
    color 0x35760818642979472a051293a457649105a593a44812363051720,
    color 0x8a7453695374a53a811690a469878652324657383802124026710,
    color 0x2a88a4779546065a9253673971735a849947365a5601216013420,
    color 0x6a750184897a93470643598642594708a9475a623812313025710,
    color 0x16539267a909174280a5965640957a834374a8617a42321015320,
    color 0x10341359a86687a9879a617599a67452029a68435642123023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3080 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 3080]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 3080] treecertify2240_3080 (by decide +kernel)

private def treecertify2240_3088 (α : Type) (reject color : Nat → α)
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
    color 0x037847645a649972488593a26372a9085679a5865611321021430,
    color 0x41270a6769675985140152a589224a079392574a5683183023410,
    color 0x4793695a180372184a526754668507934392784a8710212645310,
    color 0x482709a956a6879a1472651720276845a38245765613193023410,
    color 0x97a80433a64864970976831a9653790a82a598735612152023410,
    color 0x12649477a854a9329165826a45036978a3519867a608321051320,
    color 0xa257034367846439626957578a10958471a475a29811232015430,
    color 0x074831a6a72409563798a76989534867048935765612152023410,
    color 0x73a21a6601794538402168795804379a5a2895675619382042310,
    color 0x48705a6809a397467891651989347568028354765612132032410,
    color 0xa83295062703772941468a587a43748a965453679510121648320,
    color 0x0953471a47460195868a976215778594078a49565623123023410,
    color 0x8734089a549671496a619756809437a5827a85435632152023410,
    color 0x7036248467837463a927567a93190865429845a69810512512370,
    color 0xa877294246061253068994786306597844839a515615321014320,
    color 0x8a71049605792736659876824396a785045983675a21321081320,
    color 0x4870a6540a9397157896a59789346a58028394655612132032410,
    color 0x284a67035746973462586a6593a09154387a54739810212315460,
    color 0x39423a6a68140685748792752987856a349835765601251013420,
    color 0xa03849a34678358697267335a461059289a582646510217214930,
    color 0x694708285a07428a2976a59683845967047a63185613251013420,
    color 0x637961840579845340677528450347869a4791658621321051320,
    color 0x6104a357789972688561a2176089645a725783495643123023410]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3088 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 3088]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 3088] treecertify2240_3088 (by decide +kernel)

private def treecertify2240_3104 (α : Type) (reject color : Nat → α)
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
    color 0x047a452a9687a39827894698a62631789a09386a5612134034120,
    color 0x07648a54838409273756a4a364593765015273a85621218013240,
    color 0x57a968536803763980927a4569340587648273952711212045310,
    color 0x4a6878a96387072903a63526a039586a719573485621251013420,
    color 0x7a4a05787368962136943498a9603a1585369a270812502123540,
    color 0x479038a3a5482526597a152676a9485705934768a801213613420,
    color 0x328043245a769698807a9295a71a7958041946a35611253013420,
    color 0x750356aa368074082946967241a40865764a78534921213813520,
    color 0x47883a2814067920976a9526a0754a983a9345615631251013420,
    color 0x37879436046a48108572652379460857389534165621291013420,
    color 0x62550937568a63744971869a682078a39523875aa812401421560,
    color 0x34884966a798071a075348a9754078a59253917a5612123023140,
    color 0x3986471836240a7970a8915a70785a943495a3825612152023410,
    color 0x185906325aa17678957a7492807a495383874a915642321014320,
    color 0x06724a997588354150a97846a359740a8a9843575612321014320,
    color 0x54004a36a0665837514989354264958a0916a7587a12321921630,
    color 0x32846a341408729028766589a075a894349a35715671251013420,
    color 0x03770869a18194a5257368643a7a6918574684a95812302426130,
    color 0x297743269a048869107a32a5867507a4848635195631251013420,
    color 0x96720a4865719a1745369858406457891547836a3812323015720,
    color 0x764325a268180a374658972858534a76948a59615601321014320,
    color 0x434a628a05787375601a9a72450397864a7154686912321051320,
    color 0x208a5367897784603952a97261546809797563485641213013420]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3104 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 3104]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 3104] treecertify2240_3104 (by decide +kernel)

private def treecertify2240_3328 (α : Type) (reject color : Nat → α)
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
    color 0x09287781650a5768871592396284136a7903a9465614235031420,
    color 0x09a2848987065371381a69172599a568073569425624153032410,
    color 0x29a787a4345468938a2457456536798a168352790510102162340,
    color 0xa276941a05762753569897a245036789a3194a678914321051320,
    color 0x9727464a490a58051896a387580a6573238659a75612139032410,
    color 0x4a96527453827a5a48168769460348759158a3677901321061320,
    color 0x02856a847a98293139406a94683461a9057a54626513152024130,
    color 0x912066798275613789a27a936235a4970a8375465644158023410,
    color 0x9146740388679553809135647405982377893154a722161034260,
    color 0x0236593807594a98a7218719a4935a780a2786435614152032410,
    color 0x684a2359948492a62197857a89507354a86574635810201617420,
    color 0x07336a78289652a198a0674798a9750838231a755614142023140,
    color 0x0a2769a7430657183861297292985674083249675614153032410,
    color 0x0738a4a926095841936237568689537a0a2367485614152023410,
    color 0x856492647814756592133978507435968a2586479a10302372410,
    color 0x08469a46a2897371609547a8995347068398a7645612321014320,
    color 0x57a6968474138a93715227a8106524978398456aa810203235610,
    color 0x504233476a9a3915871462456a79a3651707a8397910258218340,
    color 0x649a25370573a9681045879683420485625784698471231061230,
    color 0x9798646527aa628362a9855465437a891384a1970710302124360,
    color 0x28554a76057423764098789243069485717893659461321081320,
    color 0x32375a9467056a0826798512940a96583976a3455614217013420,
    color 0x371a5397083195208a971746508637a4565978345642162042310]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_3328 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 3328]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 3328] treecertify2240_3328 (by decide +kernel)

private def treecertify2240_4354 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0489a3a6318729a93242175685697a8260a5797546a651431021430, (packedPaletteRows 3 0x604128093280)) [(0x0327497aa568a02369558947a964854a16978078592651132024130, (packedPaletteRows 3 0x1d200e810f220))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4354 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4354]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4354] treecertify2240_4354 (by decide +kernel)

private def treecertify2240_4356 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x289943156a30677841615708a3a285057823a738946564126023410 (packedPaletteRows 4 0x2c014ca01e4415202)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4356 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4356]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4356] treecertify2240_4356 (by decide +kernel)

private def treecertify2240_4360 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x32865a39a9704787a149016852654970582a745a863561123023410, (packedPaletteRows 3 0x15009a500d220)) [(0x23875a29a9804747a658016793656970483a945a862561132032410, (packedPaletteRows 3 0x1d0092440f202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4360 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4360]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4360] treecertify2240_4360 (by decide +kernel)

private def treecertify2240_4368 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x0637581a9544a084719a87612975294587a0a728495563123023410, (packedPaletteRows 6 0x1a900d4406a0435011a8053280)) [(0x718a90434970679a548538182a15342958702378549566126023410, (packedPaletteRows 3 0x3e022a5015202))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4368 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4368]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4368] treecertify2240_4368 (by decide +kernel)

private def treecertify2240_4384 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x2467403985a5a87260317959a867a89570463975a68651123023410, (packedPaletteRows 7 0x16020b00858024a402510128051280)) [(0xa528304936747879406179578a35298540a394356a8651126023410, (packedPaletteRows 4 0xad005604169011280))] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4384 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4384]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4384] treecertify2240_4384 (by decide +kernel)

private def treecertify2240_4416 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  shareMany (0x3175a98179446428a803561a25672604859a48a7369950123623410, (packedPaletteRows 4 0x1a042ca016440b202)) [] [exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude, exclude]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4416 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4416]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4416] treecertify2240_4416 (by decide +kernel)

private def treecertify2240_4610 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x34289035874a686419775946a2a86407a1592895a73561123023140 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4610 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4610]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4610] treecertify2240_4610 (by decide +kernel)

private def treecertify2240_4640 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x823a3564a98740718098175127a54059682a94a5763566123023410 (packedPaletteRows 3 0x4602230045402)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4640 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4640]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4640] treecertify2240_4640 (by decide +kernel)

private def treecertify2240_4736 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x792aa058448634a715372698569269045a811634798082103135420 (packedPaletteRows 2 0x1f010f804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4736 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4736]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4736] treecertify2240_4736 (by decide +kernel)

private def treecertify2240_4864 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x31495aa85067789a6605371823152a703849972384a564126023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_4864 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 4864]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 4864] treecertify2240_4864 (by decide +kernel)

private def treecertify2240_5122 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x203a0182967a5445786762a196897257a9863446375891301451320 (packedPaletteRows 1 0x5820)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5122 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5122]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5122] treecertify2240_5122 (by decide +kernel)

private def treecertify2240_5124 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x35144089a470679a786683a517291595384087a5349562126023410 (packedPaletteRows 2 0xf4007808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5124 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5124]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5124] treecertify2240_5124 (by decide +kernel)

private def treecertify2240_5128 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x956a076859127478a53462a794563109a548a237185801302421360 (packedPaletteRows 2 0x274013802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5128 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5128]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5128] treecertify2240_5128 (by decide +kernel)

private def treecertify2240_5136 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x83743058486679a5614a73992a15094678252795a46561123023410 (packedPaletteRows 3 0x4608230111802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5136 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5136]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5136] treecertify2240_5136 (by decide +kernel)

private def treecertify2240_5152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x044592012388a3374682a95769855a874963a953647371102652410 (packedPaletteRows 1 0x1804)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5152 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5152] treecertify2240_5152 (by decide +kernel)

private def treecertify2240_5184 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x79840835679a1582930615aa21652a548079932a768564173023410 (packedPaletteRows 1 0xf808)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5184 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5184]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5184] treecertify2240_5184 (by decide +kernel)

private def treecertify2240_5248 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x98455609636a8a571213749a47816094572873a8256071203234510 (packedPaletteRows 2 0x270113802)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5248 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5248]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5248] treecertify2240_5248 (by decide +kernel)

private def treecertify2240_5376 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x02a4894578903541a19a286931757a85649027384a5566132032410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_5376 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 5376]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 5376] treecertify2240_5376 (by decide +kernel)

private def treecertify2240_6146 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x452830a773496853862071689a4795862590749a475691231014230 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6146 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6146]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6146] treecertify2240_6146 (by decide +kernel)

private def treecertify2240_6148 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2a473861876740941a5193a5862975594876a389467560123023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6148 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6148]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6148] treecertify2240_6148 (by decide +kernel)

private def treecertify2240_6152 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x4558306a9a70872413576293892387341a906374195a91216086420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6152 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6152]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6152] treecertify2240_6152 (by decide +kernel)

private def treecertify2240_6160 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x6a5932149487508627a867425984043768594873965a71321051320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6160 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6160]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6160] treecertify2240_6160 (by decide +kernel)

private def treecertify2240_6176 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x2463403989a01772a39a2769586a78653490a754861561251013420 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6176 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6176]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6176] treecertify2240_6176 (by decide +kernel)

private def treecertify2240_6400 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x177843a8546784296695a3125318329570a893a4857560126023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6400 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6400]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6400] treecertify2240_6400 (by decide +kernel)

private def treecertify2240_6656 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x733067a450899218a1895768751629a48750652a843564123023410 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_6656 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 6656]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 6656] treecertify2240_6656 (by decide +kernel)

private def treecertify2240_7168 (α : Type) (reject color : Nat → α)
    (share : Nat → List (Nat × Nat) → α) (exclude : α) (shareSome : Nat → List (Nat × Nat) → List α → α) (shareMany : (Nat × List (Nat × Nat)) → List (Nat × List (Nat × Nat)) → List α → α) (branch : List α → α) : α :=
  share 0x69a825278750324764061585a894043768598594367971321041320 (packedPaletteRows 0 0x0)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240_7168 : Classical.choose (branch_form_goal 0 3 [524, 592, 2240, 7168]) :=
  from_hybrid_multiple_tree 0 3 [524, 592, 2240, 7168] treecertify2240_7168 (by decide +kernel)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify2240 : Classical.choose (branch_form_goal 0 4 [524, 592, 2240]) := by
  apply from_cover_form_goal 0 3 [524, 592, 2240] [2306, 2308, 2312, 2320, 2336, 2562, 2592, 2816, 3074, 3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6160, 6176, 6400, 6656, 7168] [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  · decide +kernel
  · apply (Classical.choose_spec (cover_form_goal 0 3 [524, 592, 2240] [2306, 2308, 2312, 2320, 2336, 2562, 2592, 2816, 3074, 3076, 3080, 3088, 3104, 3328, 4354, 4356, 4360, 4368, 4384, 4416, 4610, 4640, 4736, 4864, 5122, 5124, 5128, 5136, 5152, 5184, 5248, 5376, 6146, 6148, 6152, 6160, 6176, 6400, 6656, 7168])).mpr
    intro m hm ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2306])).mp certify2240_2306 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2308])).mp certify2240_2308 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2312])).mp certify2240_2312 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2320])).mp certify2240_2320 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2336])).mp certify2240_2336 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2562])).mp certify2240_2562 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2592])).mp certify2240_2592 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 2816])).mp certify2240_2816 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 3074])).mp certify2240_3074 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 3076])).mp certify2240_3076 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 3080])).mp certify2240_3080 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 3088])).mp certify2240_3088 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 3104])).mp certify2240_3104 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 3328])).mp certify2240_3328 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4354])).mp certify2240_4354 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4356])).mp certify2240_4356 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4360])).mp certify2240_4360 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4368])).mp certify2240_4368 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4384])).mp certify2240_4384 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4416])).mp certify2240_4416 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4610])).mp certify2240_4610 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4640])).mp certify2240_4640 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4736])).mp certify2240_4736 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 4864])).mp certify2240_4864 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5122])).mp certify2240_5122 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5124])).mp certify2240_5124 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5128])).mp certify2240_5128 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5136])).mp certify2240_5136 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5152])).mp certify2240_5152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5184])).mp certify2240_5184 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5248])).mp certify2240_5248 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 5376])).mp certify2240_5376 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6146])).mp certify2240_6146 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6148])).mp certify2240_6148 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6152])).mp certify2240_6152 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6160])).mp certify2240_6160 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6176])).mp certify2240_6176 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6400])).mp certify2240_6400 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 6656])).mp certify2240_6656 ht
    · exact (Classical.choose_spec (branch_form_goal 0 3 [524, 592, 2240, 7168])).mp certify2240_7168 ht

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
    share 0x8637092376912748293a5942851568a9a6438747356a50101416320 (packedPaletteRows 1 0x11a00),
    share 0x90452838376174097568a4896a1a98a637459037465602121513720 (packedPaletteRows 1 0x13a00),
    share 0x7185260348580a49a67485a13235966941a358463579a0127371420 (packedPaletteRows 1 0xf840),
    share 0x742603818a3347a5374a691458945605897263597829a2101621740 (packedPaletteRows 0 0x0),
    share 0x210a5785896934862394a607173a289436a17837465670125415920 (packedPaletteRows 1 0x5880),
    share 0xa6502a937309454638589574a5746814836790738a2982112012350 (packedPaletteRows 3 0x56802b0115804),
    share 0x268a2946583a72a5739192638763454053a96737564570101481a20 (packedPaletteRows 2 0xb0405808),
    share 0x484760a27951a258597289382a1a86935367a437465650101314720 (packedPaletteRows 0 0x0),
    share 0x91006857329a9478586428403695a16a39407137465452128a13720 (packedPaletteRows 0 0x0),
    share 0x545278a94261a90782736a159a93567649a85337456680121034720 (packedPaletteRows 0 0x0),
    share 0x5087916a3752a038945876092658a99048653a37465461212a27310 (packedPaletteRows 0 0x0),
    share 0x64a2653859689a92a57173048a4285584a376937465790121014620 (packedPaletteRows 0 0x0),
    share 0x528801aa99583263754a769587495a064287a337641491201371250 (packedPaletteRows 0 0x0),
    share 0x68476159298523274987921a343a965a03876437546a60101341520 (packedPaletteRows 0 0x0),
    share 0x624983729968a4a254713705889a537541803a47356580126361420 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3074 : Classical.choose (branch_form_goal 0 4 [524, 592, 3074]) :=
  from_hybrid_multiple_tree 0 4 [524, 592, 3074] tree3074 (by decide +kernel)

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
    share 0x53024987a34869473876a25a6874134057699276534690112512380 (packedPaletteRows 1 0xb808),
    share 0x04921035684a693745378469a457786a32596732951a61201571240 (packedPaletteRows 1 0x1804),
    share 0x4526a8a3915974374984265a925623a9586767583a1700101612340 (packedPaletteRows 2 0x134009808),
    share 0x4260a69651887354374598176987367408925a947a2a01201521460 (packedPaletteRows 0 0x0),
    share 0x6967208a3521a86737487a395297a4498562482a531540101312670 (packedPaletteRows 0 0x0),
    share 0x8460a61593868a973742573a6475a09843519713528731202521960 (packedPaletteRows 0 0x0),
    share 0x2431785825a5a0943646a9796a37649073587549263a90112762410 (packedPaletteRows 0 0x0),
    share 0x5491298748a6733742870569635a6743985a8326a49a50112062410 (packedPaletteRows 0 0x0),
    share 0x0452a1342687933748697a579a82948075635738641a01201651420 (packedPaletteRows 0 0x0),
    share 0x4892454931738a376956a246275423076958a682351780101512340 (packedPaletteRows 0 0x0),
    share 0x7a72559646589a374230685865371890346a42a68399a0112312450 (packedPaletteRows 0 0x0)]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 10000000 in
private theorem certify3104 : Classical.choose (branch_form_goal 0 4 [524, 592, 3104]) :=
  from_hybrid_multiple_tree 0 4 [524, 592, 3104] tree3104 (by decide +kernel)

theorem OMA.solution : OMA.R_Erdos19_erdos_19_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R2_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
  apply (Classical.choose_spec (cover_form_goal 0 4 [524, 592] [1042, 2240, 3074, 3104])).mpr
  intro m hm ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 1042])).mp certify1042 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 2240])).mp certify2240 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 3074])).mp certify3074 ht
  · exact (Classical.choose_spec (branch_form_goal 0 4 [524, 592, 3104])).mp certify3104 ht
